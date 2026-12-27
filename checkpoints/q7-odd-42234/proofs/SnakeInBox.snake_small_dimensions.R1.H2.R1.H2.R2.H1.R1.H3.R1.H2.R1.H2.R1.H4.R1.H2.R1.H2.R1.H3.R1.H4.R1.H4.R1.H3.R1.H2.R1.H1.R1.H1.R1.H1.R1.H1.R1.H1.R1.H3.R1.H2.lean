import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309923) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 8560262142083443769480) (lf 136904835916005)) (node (node (lf 47830433718291) (lf 1376296) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608667668) (lf 15101206735) (lf 69826438324327)) (node (node (lf 6241361941) (lf 128656283091016) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 1558297154224209946) (lf 17114718399)) (node (lf 10773132750418941878306) (lf 1630403) (lf 123710025162959) (lf 3162411))) (node (node (node (lf 630813) (lf 3309935) (lf 630813) (lf 630813)) (lf 11879686309) (lf 129207314768067) (lf 16712016041)) (node (node (lf 963870386419851410) (lf 119858847760436) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835947558) (lf 51132995510293) (lf 17114718415)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 51133398294557) (lf 3195139)) (node (lf 56627600613411) (lf 117111747322053) (lf 1585320401323032608) (lf 3227961))) (node (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 14832738507) (lf 130857723322570)) (node (node (lf 7969822190145161576596) (lf 128655075131446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 1540282755446259734) (lf 1908945)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 121510733455517) (lf 3195149)) (node (lf 1035927981531660455) (lf 56630687948871) (lf 1876069) (lf 3408201))) (node (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 7449862223) (lf 15906726093)) (node (node (lf 120407194820755) (lf 1736788) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 136903762026697) (lf 2072701)) (node (lf 3422855203) (lf 860289795624386718) (lf 53332690001999) (lf 3408153)) (node (lf 6789194545579406164104) (lf 1477224663142154308) (lf 61029808365639) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 50033081278531) (lf 15638257865)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 1008921229322191048) (lf 69826438324271)) (node (node (lf 12684861595) (lf 117661971955796) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 14832853147) (lf 2089213)) (node (lf 99517413499043) (lf 55530236715075) (lf 140202699612367) (lf 3211569))) (node (node (node (lf 1679533) (lf 3391859) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 5436448843) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 128654940913716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579116744491030) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 68725987057749) (lf 3293443)) (node (lf 10846928735012546469922) (lf 954875284611965122) (lf 15101272225) (lf 3277117))) (node (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 14832738501) (lf 1941613)) (node (node (lf 1269787) (lf 1523770) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 122609976533143) (lf 24831082546)) (node (node (lf 1297054836638056472) (lf 139653278580836) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 69823216705583) (lf 123709890928797) (lf 3326221)) (node (lf 31338833174537) (lf 118211393167559) (lf 1603340847750594628) (lf 3195211))) (node (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 14966972619) (lf 130307900350637)) (node (node (lf 981871590655615122) (lf 1867876) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424628740264) (lf 136904298930329) (lf 208915598639164)) (node (lf 6644129827) (lf 1144019320927797406) (lf 69825498701855) (lf 3244315)) (node (lf 8560118009301034107016) (lf 114912455614661) (lf 1612349146650951718) (lf 3391835)))) (node (node (node (node (lf 40134926082057) (lf 3424615) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 12175328519692063703115) (lf 128108608430249)) (node (node (lf 100615985504407) (lf 138549740404776) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 1745043) (lf 13503584176538449985582)) (node (node (lf 14832345237) (lf 126458065109076) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 999920078253801626) (lf 2089185)) (node (lf 125905692598437) (lf 55530505183301) (lf 8265145767599913156766) (lf 3473717))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 5436448837) (lf 59930565173291)) (node (node (lf 84122774184073) (lf 102266795671606) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 14832803989) (lf 140203773452463)) (node (node (lf 12819112095) (lf 138553095848026) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 68725718556749) (lf 3449251)) (node (lf 127005875314855) (lf 1026937276964864197) (lf 6778806339) (lf 3490115))) (node (node (node (lf 1269907) (lf 3359103) (lf 1269907) (lf 1269907)) (lf 16040583343) (lf 5436465223) (lf 68726792478797)) (node (node (lf 10404368998033204142098) (lf 123157785346106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 123709622509769) (lf 25233924152)) (node (node (lf 123705863954585) (lf 139653412798566) (lf 123705863954585) (lf 123705863954585)) (lf 11732412989545260630046) (lf 9298167940976811344028) (lf 3260687)) (node (lf 10920724719606218145800) (lf 127008023044291) (lf 130307766132933) (lf 3342673))) (node (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 16040845519) (lf 15906676941)) (node (node (lf 2214830107) (lf 2064508) (lf 2214830107) (lf 2214830107)) (lf 34638710399027) (lf 9150593986187843240088) (lf 139104060407996)) (node (lf 93469629776035) (lf 5033746499) (lf 69825364451407) (lf 3277089)) (node (lf 10994736874783114616866) (lf 119311039013061) (lf 131407143297191) (lf 3318163)))) (node (node (node (node (lf 11275534473) (lf 3309933) (lf 11275534473) (lf 11275534473)) (lf 11879686315) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 118209782145171) (lf 1474612) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680295) (lf 1794243) (lf 16040943791)) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 68725987057755) (lf 2040033)) (node (lf 1026915284316102818) (lf 117111478853827) (lf 1585320401457348688) (lf 3408183))) (node (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 101715094446217) (lf 117659958689846) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 188022797295686) (lf 1958065)) (node (node (lf 14966579355) (lf 128657893703776) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 123709890977997) (lf 3383707)) (node (lf 127005875364007) (lf 47834058006599) (lf 6913024035) (lf 3342661))) (node (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 6375989323) (lf 13429720636300764741676)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 136903762043033) (lf 16712016057)) (node (node (lf 123156108132504) (lf 138555109113976) (lf 123156108132504) (lf 123156108132504)) (lf 140200551866543) (lf 53332690034775) (lf 3277077)) (node (lf 101716705222823) (lf 1035945575462789314) (lf 127558718357668) (lf 3473749))) (node (node (node (lf 954848893111279762) (lf 139648178307096) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363464596172608782372) (lf 53331750395977) (lf 139104127590605)) (node (node (lf 2214830101) (lf 119860189937736) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 1558297154291458122) (lf 210015244632126)) (node (lf 29140078338083) (lf 13356277955) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 129205167038635) (lf 8560262142083443769540) (lf 127558852591782) (lf 3440993))))) (node (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 8560262142083443753096) (lf 128108608659657)) (node (node (lf 47830836387863) (lf 109962437656616) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 14027432137) (lf 61030076833871)) (node (node (lf 6241624093) (lf 136352864600136) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 122610379350219) (lf 17114587327)) (node (lf 10773348923201055662114) (lf 1663171) (lf 123710025162911) (lf 3195179))) (node (node (node (lf 147339658756124) (lf 3342703) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 981897982156300482) (lf 15638012073)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 186923151433796) (lf 17114718383)) (node (node (lf 4228112411) (lf 128657222615126) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 68725718605901) (lf 3219847)) (node (lf 56628003282983) (lf 125907840344261) (lf 15101321437) (lf 3359035))) (node (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 15906480331) (lf 130857723322538)) (node (node (lf 7969822186296669536392) (lf 136351656640566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 14564384967) (lf 1908913)) (node (node (lf 1318945) (lf 128658162139236) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 139103053766861) (lf 3244301)) (node (lf 1035927981531652258) (lf 12027664488512367419458) (lf 59930162520133) (lf 3424585))) (node (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 14027448519) (lf 15906726061)) (node (node (lf 120409073901723) (lf 1753174) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 119311307448473) (lf 68726792364093)) (node (lf 6644080675) (lf 1144019321196298414) (lf 69825498701911) (lf 3490073)) (node (lf 8560118009301034123428) (lf 1477220814650114056) (lf 1612349146651181126) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 58829979607107) (lf 15638257833)) (node (node (lf 10256632915856673923090) (lf 126455112319016) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103366442524836) (lf 1761493) (lf 69826438291535)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 121510733373595) (lf 17114833121)) (node (lf 125905692565667) (lf 46734412128323) (lf 140202699612319) (lf 3375413))) (node (node (node (lf 13691617436) (lf 3424627) (lf 13691617436) (lf 13691617436)) (lf 8707709976289488486564) (lf 5167996997) (lf 61030211084387)) (node (node (lf 10330428900450345598984) (lf 136351522422836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015777091751) (lf 1531274456545656852) (lf 140203773485263)) (node (node (lf 6375858207) (lf 123159932829786) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 53332555767837) (lf 3326211)) (node (lf 100616656707747) (lf 1026932878649893058) (lf 8302034753247350751392) (lf 3277119))) (node (node (node (lf 1220755) (lf 3441021) (lf 1220755) (lf 1220755)) (lf 16040452267) (lf 15906480325) (lf 68726792478821)) (node (node (lf 50031738724379) (lf 109963645616186) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 999917878962077846) (lf 2039929)) (node (node (lf 1297089471455674396) (lf 128658296356966) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 69823216705567) (lf 139103053717709) (lf 3162383)) (node (lf 89462576903014139050622984) (lf 127007486189767) (lf 1603340847750594596) (lf 3342667))) (node (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 16040714443) (lf 139104127639757)) (node (node (lf 981886983818403986) (lf 1884262) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116994424628641944) (lf 136903761928345) (lf 1711436585126035516)) (node (lf 11208532131) (lf 4765294659) (lf 52232909938767) (lf 3277083)) (node (lf 1400875) (lf 119310502125765) (lf 13208364209366475784230) (lf 3440987)))) (node (node (node (node (lf 145138219417609) (lf 3457383) (lf 145138219417609) (lf 145138219417609)) (lf 4094009381) (lf 120410416455883) (lf 16712016101)) (node (node (lf 118208171548823) (lf 139649252048936) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 1794263) (lf 16040943847)) (node (node (lf 14832607389) (lf 128657088397396) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 1810525) (lf 2072825)) (node (lf 125906229469349) (lf 55531042054213) (lf 9371954918370892693662) (lf 3506485))) (node (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 6241787981) (lf 61030076801099)) (node (node (lf 119307280507029) (lf 1490998) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168998) (lf 14295802005) (lf 1958125)) (node (node (lf 14966595743) (lf 139652607492186) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 68725718556701) (lf 3482023)) (node (lf 100617059360931) (lf 1630279) (lf 6778806307) (lf 3178821))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 6376005711) (lf 68726792478765)) (node (node (lf 87421711769747) (lf 125356808634426) (lf 87421711769747) (lf 87421711769747)) (lf 11511308765289750265880) (lf 123709622509721) (lf 25233924152)) (node (node (lf 123705863938201) (lf 136355146301546) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 9298154428528259072156) (lf 3293455)) (node (lf 10920724719606218129416) (lf 127008023109831) (lf 128108474179749) (lf 3375445))) (node (node (node (lf 117108525703317) (lf 128653061865496) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 8781650092566125297862) (lf 15906676909)) (node (node (lf 1946378261) (lf 2080894) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 9150562459341049888920) (lf 2089087)) (node (lf 1351717) (lf 6644359235) (lf 69825364451359) (lf 3227941)) (node (lf 129204361732267) (lf 128107132035269) (lf 130857454854342) (lf 3342687)))) (node (node (node (node (lf 13423018121) (lf 3342701) (lf 13423018121) (lf 13423018121)) (lf 11611234469) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 1794195) (lf 17114718439)) (node (node (lf 2214846487) (lf 119861129461846) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 53332555816989) (lf 139654890193120)) (node (lf 1026919682631049378) (lf 125907571876035) (lf 1585320401457348640) (lf 3424567))) (node (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 119309428007061) (lf 123157516910646) (lf 119309428007061) (lf 119309428007061)) (lf 104465886920854) (lf 188022797295638) (lf 1941737)) (node (node (lf 12819095703) (lf 136354475212896) (lf 12819095703) (lf 12819095703)) (lf 851282596235411612) (lf 123709890977949) (lf 3178761)) (node (lf 819750800968704162) (lf 56630151028807) (lf 7181459523) (lf 3162439))) (node (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (lf 97318457409704) (lf 7449731147) (lf 13429788191944845393964)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 123709622493385) (lf 16711884985)) (node (node (lf 123156108116120) (lf 139654620758136) (lf 123156108116120) (lf 123156108116120)) (lf 140200551866527) (lf 53332690034767) (lf 3227927)) (node (lf 128105521160359) (lf 1035945575865442498) (lf 129757741613220) (lf 3490133))) (node (node (node (lf 954862087250813074) (lf 98967321215016) (lf 954862087250813074) (lf 954862087250813074)) (lf 11363464596172608782356) (lf 1513254010252525640) (lf 139104127590573)) (node (node (lf 4093911069) (lf 123158724870216) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 1558297154291458074) (lf 210015244501054)) (node (lf 29140078370853) (lf 13624713411) (lf 123710025195727) (lf 3408169)) (node (lf 102816082649251) (lf 7969930299079227113608) (lf 1071984270166769830) (lf 3490145))))) (node (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (lf 1053937981860438178) (lf 1663051) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 116559507521576) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 15101206733) (lf 61030076833839)) (node (node (lf 10805813403) (lf 138551887888456) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 122610379350171) (lf 140203706269886)) (node (lf 99517145063587) (lf 1613893) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 18143619768341) (lf 125356405981236) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 186923151433748) (lf 140203773485287)) (node (node (lf 6375596059) (lf 136353804124246) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 68725718605853) (lf 3227907)) (node (lf 56628540153895) (lf 125908377215173) (lf 15101321433) (lf 3391803))) (node (node (node (lf 3422773267) (lf 3375485) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 14027432133) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 138550679928886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 14564384919) (lf 1071986469257216176)) (node (node (lf 53328528793625) (lf 136354743648356) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 139103053766813) (lf 3260685)) (node (lf 1384489) (lf 12027736546106405347394) (lf 59930162520101) (lf 3457353))) (node (node (node (lf 10182836931263069331474) (lf 1245208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959873587) (lf 14966989007) (lf 139104127639781)) (node (node (lf 120409073868947) (lf 1785946) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 136903762026649) (lf 208915598770268)) (node (lf 2886000675) (lf 1144019321196298398) (lf 53332690001951) (lf 3162395)) (node (lf 8560118005452542083208) (lf 1477224663142154248) (lf 1612349146651181094) (lf 3473751)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 4094009387) (lf 12175256455500821782594) (lf 136904835915977)) (node (node (lf 87421443301523) (lf 128654135607336) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 1794261) (lf 69826438291503)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 14967070875) (lf 2089209)) (node (lf 125906229436579) (lf 55531042021443) (lf 140202699579599) (lf 3391797))) (node (node (node (lf 385055) (lf 3473779) (lf 385055) (lf 385055)) (lf 1433647) (lf 6241755211) (lf 61030211084363)) (node (node (lf 10330428900450345582600) (lf 138550545711156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015777091735) (lf 14564368533) (lf 140203773485231)) (node (node (lf 10805829787) (lf 125358956118106) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 68725987057741) (lf 3350935)) (node (lf 127004935774371) (lf 1026937276696404162) (lf 6913040483) (lf 3309887))) (node (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 15906611405) (lf 59930565189709)) (node (node (lf 50031738707987) (lf 116560715481146) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119913) (lf 123709622509781) (lf 3080313)) (node (node (lf 88521357631641) (lf 136354877866086) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672815) (lf 139103053717661) (lf 3211535)) (node (lf 10920724719606218145828) (lf 127008023060679) (lf 1603336999258325028) (lf 3178833))) (node (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 14966972615) (lf 139104127639725)) (node (node (lf 981886983952621714) (lf 1917034) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116994424494424216) (lf 9150593986187843240136) (lf 1711436585126035516)) (node (lf 11476967587) (lf 5033730115) (lf 69825364451415) (lf 3178785)) (node (lf 58827831894059) (lf 128106595147973) (lf 131407277777063) (lf 3277149)))) (node (node (node (node (lf 145140366901257) (lf 3359083) (lf 145140366901257) (lf 145140366901257)) (lf 7315234853) (lf 129206509478091) (lf 15638241481)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1761475) (lf 17114718443)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 53332555817045) (lf 16980582625)) (node (lf 125906229502117) (lf 55531042086981) (lf 9371950412022486253726) (lf 3522869))) (node (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 7315529805) (lf 61030076801067)) (node (node (lf 101715631349911) (lf 109963377180726) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168982) (lf 990910679573102740) (lf 1958121)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 127005338427555) (lf 47833655337027) (lf 7181492323) (lf 3195205))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 167129056133164) (lf 7449747535) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 136903762043081) (lf 25233924152)) (node (node (lf 88521290514584) (lf 138554169589866) (lf 88521290514584) (lf 88521290514584)) (lf 105015911309471) (lf 9298167940976408625308) (lf 3326223)) (node (lf 101716168335525) (lf 963883583378350274) (lf 129757943210180) (lf 3391829))) (node (node (node (lf 117110136316053) (lf 136349643374616) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 1712209) (lf 16980484301)) (node (node (lf 4093878299) (lf 116561655005256) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 1794139) (lf 69826438225983)) (node (lf 29139809902627) (lf 6644392003) (lf 69825364418639) (lf 3309861)) (node (lf 102815948431523) (lf 128107668906181) (lf 130857454854310) (lf 3375457)))) (node (node (node (node (lf 13423149193) (lf 3162479) (lf 13423149193) (lf 13423149193)) (lf 12684992683) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 963857191877664914) (lf 116560312827956) (lf 963857191877664914) (lf 963857191877664914)) (lf 30239992635415) (lf 981902380739608722) (lf 16040911055)) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 51133398294605) (lf 3162371)) (node (lf 1026919682631073957) (lf 125907840311491) (lf 12986944728738600452128) (lf 3506487))) (node (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 14027432139) (lf 13355929156955920744490)) (node (node (lf 6789122479188201341064) (lf 125356540198966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 188022327394326) (lf 1941713)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 1135011022429913260) (lf 121510733455565) (lf 3211529)) (node (lf 1035923583082487970) (lf 56630687899719) (lf 7181459491) (lf 3227975))) (node (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 6375989319) (lf 15906726117)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 136904298930389) (lf 136904835801273)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 69825498701915) (lf 3277079)) (node (lf 128104447385737) (lf 1646665) (lf 1062977070777794724) (lf 3539285))) (node (node (node (lf 954862087519248530) (lf 100066832859176) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363446580124630417428) (lf 1513262256791076940) (lf 9298226494919463764140)) (node (node (lf 6241394717) (lf 125357748158536) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 1720444884026638398)) (node (lf 55528357437477) (lf 1614019) (lf 140202833862875) (lf 3424553)) (node (lf 129204361715875) (lf 8560226109437932765320) (lf 130857387475110) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3424613) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064430763) (lf 58829979623499) (lf 16712016103)) (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 101716973625493) (lf 15101206729) (lf 69826438324303)) (node (node (lf 10537361557) (lf 139651399532616) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 14832853195) (lf 17114833145)) (node (lf 125905424130211) (lf 46734143692867) (lf 122610245099679) (lf 3178801))) (node (node (node (lf 1679517) (lf 3359091) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 31338296188951) (lf 126455917625396) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835849238) (lf 186922681532436) (lf 131407411994831)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 53332555767885) (lf 3260675)) (node (lf 56628540203047) (lf 125908377247941) (lf 15101304993) (lf 3440955))) (node (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 15906513101) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 139650191573046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 14967038103) (lf 811059)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 123709890928845) (lf 3293453)) (node (lf 31338833174565) (lf 127007083520195) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 10182981046451145187346) (lf 109961363914776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3691405347) (lf 13893198023) (lf 130307900350669)) (node (node (lf 837756402579759250) (lf 1835104) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 123709622395033) (lf 208915598770236)) (node (lf 3422871587) (lf 1144019321196232862) (lf 69825498701903) (lf 3195163)) (node (lf 8560118009301034123400) (lf 1477224663142137864) (lf 1612345298024710182) (lf 3359067)))) (node (node (node (node (lf 13020446866) (lf 3408231) (lf 13020446866) (lf 13020446866)) (lf 7315234859) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 100615582834835) (lf 136350717116456) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 1745091) (lf 13503516619794991923246)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 14698504347) (lf 17114800353)) (node (lf 99517413531813) (lf 46734412161093) (lf 140202699579551) (lf 3424565))) (node (node (node (lf 148439304618014) (lf 3506547) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 7315497035) (lf 59930565173323)) (node (node (lf 88520954929301) (lf 139650057355316) (lf 88520954929301) (lf 88520954929301)) (lf 101717107859607) (lf 14832804037) (lf 140203773452495)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 68725987057693) (lf 3416479)) (node (lf 100617059377319) (lf 1026937276964839618) (lf 7181475939) (lf 3350935))) (node (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (lf 16040452263) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 10404224882845128286226) (lf 117660227125306) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 136903762043093) (lf 25233924152)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672799) (lf 9298167940976811344076) (lf 3244303)) (node (lf 10920724715757726105608) (lf 127007486173379) (lf 1603340847750348836) (lf 3211601))) (node (node (node (lf 117110136283283) (lf 125354526933016) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 16040714439) (lf 16980484325)) (node (node (lf 1286173) (lf 2031736) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 8265118743802991411352) (lf 16980353213)) (node (lf 11476983971) (lf 6644342851) (lf 52232909938719) (lf 3211553)) (node (lf 10994520702001000833058) (lf 114912455614601) (lf 128108608413863) (lf 3342685)))) (node (node (node (node (lf 110512261243017) (lf 3391851) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 120410282221763) (lf 15638241449)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (lf 31339772796951) (lf 1761427) (lf 16040943823)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 53332555817037) (lf 2072801)) (node (lf 810742502202319010) (lf 11953940561512800755778) (lf 1843297) (lf 3359031))) (node (node (node (lf 13825851550) (lf 3424633) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 119309428007063) (lf 116560447045686) (lf 119309428007063) (lf 119309428007063)) (lf 101167352037526) (lf 1761367) (lf 1958097)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 123709890978005) (lf 3547567)) (node (lf 127005875298467) (lf 56629748359235) (lf 6913024067) (lf 3227973))) (node (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (lf 11879702697) (lf 5302214727) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 119311441666201) (lf 16712016089)) (node (node (lf 123156108132508) (lf 139653681234026) (lf 123156108132508) (lf 123156108132508)) (lf 140200551866551) (lf 1826911) (lf 3195157)) (node (lf 128104447402149) (lf 1035941177416278210) (lf 129757943210148) (lf 3424597))) (node (node (node (lf 117110136348821) (lf 138548666662936) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 53331750412361) (lf 16980484269)) (node (node (lf 6241361947) (lf 117661166649416) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 52233044189259) (lf 210015244632158)) (node (lf 55528088969251) (lf 11880144576919061954627) (lf 69825364418591) (lf 3227943)) (node (lf 129204227498147) (lf 128106595131529) (lf 1071984270166769830) (lf 3408225)))) (node (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (lf 15906218155) (lf 129207314800843) (lf 16712016073)) (node (node (lf 963870386017198226) (lf 117659824472116) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638307581975) (lf 1744981) (lf 16040911023)) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 68725718605909) (lf 3187075)) (node (lf 1368103) (lf 125908377182403) (lf 1585320401457250336) (lf 3211577))) (node (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 7969714099905612644488) (lf 126456051843126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 1540282755446259734) (lf 1941681)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913244) (lf 139103053766869) (lf 3178765)) (node (lf 1035927981128999074) (lf 56630687883331) (lf 106993846205060452603936802) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 7449731143) (lf 16980484331)) (node (node (lf 102815008776339) (lf 1638472) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 123709622493337) (lf 136904768684216)) (node (lf 2885984291) (lf 140200551833759) (lf 53332690034719) (lf 3326231)) (node (lf 128105521225897) (lf 44535120453701) (lf 1892455) (lf 3359063))) (node (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 14027448521) (lf 1957999)) (node (node (lf 4093878293) (lf 126457259802696) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 1558296054712582170) (lf 17114718431)) (node (lf 55528894308389) (lf 13624729795) (lf 123710025195679) (lf 3457321)) (node (lf 129205167055019) (lf 8560262138234951729288) (lf 15638257893) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f041f14b0784be09744584b058d9217244ca882c960714441c18424956316b42d7894a95132a245588aa68e9721043a54b0186f6109257fc5e31472172257ec6c9156212e240ec84110392bee28386408ebb00bc0458751103e1d7257cc25f04f1264e12e899295ef192c3724af58c921b924b7c5c9100f25bc4034af39432128a3ebc8390fad2bc6251896f0fad2bbe41c880695d72bac42c47c390721f0a576c0fb0b352aee2da868115752bae40985e295d30ef425c85e310261f92572c9d50ded20963728ae510951f1641d8011104a1f141f14ae7868a0aca572c8390fc612e2571caa90da929363668a4d09452b8630186768fb7064c30285d88f271f6c3c9827a893b0024006849c853f0a7c2f4474f8e9e00ba41bc8370d992b7e1de84bc95bb27d43664adb8bfe175256cc02f0ea2207c3b881488ff71ff43fd4815902a18e256bc513106d2b5603f84be959f2b3c2cd4ad386421ba2568c31b0dd12b3e51d87f4959b01d40634acb948e1ba2564ca470ded2b1e41b86ce958b214437b4ac385d201d4175473190221cc4560c8570ded2afe26a86de957b018413e4abb834a179255cc8570f3720e43cd4ab790ae2ad641c8810956701845364ab18fc221244144aaf877a2ab61c984b9131a128a536ca6d0da12aae16886d2955328ec4194aa7810a12ea552c7d3010a1ce639c87df0975298653089b4954705142cf473f804610343e3873e954329842e54a9f8daa267c2e54a9d836e17f254dc1b70bf12a6634085e2952f158c37b46ed8a52129450c86ec92db25b44034a95877a179a549c6810bc90e461c885c887130e241da83e2952314a43724a8f8c961b9a546c1a50bcd2a2e2d7864d072a1722544c2650d911c8642187208e831d040174a87876612f2542c08509792a0e31f8639085e1032540c05d04f529fe03084a694fb067c2f24a7b8e7e008a53cc7e1097929de3748a7593ea1b4241bc96f106d29ce03084a494e30e4c2e44809859e1b4238fc8090b911c7638f871c94df0ef425c4a6d907a1cd42524a6b80c209ea410c02f0d1e1d4c3f8882094d3102c20389808f8f21043e3433f86f610fc1d7433d867e009419e42af82d60abc1474a67888e11142ea45538926122c2a94a658d3e06d42fa4a6388920eba4c5c5451315290e1e585f28f1b290c3c64a61933e1b3252fc1ab056d1f56253872f8faa1cbc52ec8350d99296e42886fa94b3280c3664a57904a1f1252ac5810792132a529c6490ba929461d284b4949f0d1c5074a4d93ba20d2525c7390fbe12e2524c6e5148f274c4224a4589b21b7a521c8490ef529061de8563141e28fe4de84b8947b20e43f14a3b90a61f7a51cc80d100528de01783510ea2207c3d54a358326185c2eb4a338b6a28c61de85e29413064c30b865d0bad114e2298a088eab1fcc396c02f0e5a1d52517c32105fd28b62ac84fa94571f5442487f694531a2c37b4a2785b21b7a512c0e50631288e338802a8efb20e43be4a2193a6200a50fc6490dcd28760cf81ce8cef0e942ea46758cea19da50dc96d0f1d28664b687d6942f16b42f14a158b5a179a509c1b10be928461ab8312941f158c37d4977879a17ca428c97710a11d865038760941b093401b4a0b8ace167c504c4550ded281e424878c900b212440246778cee00aa3b1c7fd0ec517ae34085ea940b1b3c501c731106d1d964208764940318944ed49ff8df6118437c474d805e03443a6876790861d9a4fec9d50df527ee25c845f0ded27e639c88510df51dfe16c82b48e671ccc3bf49f78cf600aa4fac83513e7212442349f18e5e211c37449ef8f1a1cbc3bd81ce93db06c415b49eb8c021b7a4f4c55d0df5270e4e181ce93cf26ec13c479585ba0ada39bc7370f29278e4f187d493cb215c415c6c90e6220aa4f1c72f13c320d436849df93aa1b4239ac7350fb5209e39c88269013129c3ecc809104a1f623c9c7fd0f251f063e089dd90921f524edc2e30dbd27660c981e293af1be44eac83313a7214c42849d18daa273e2f189cd901a20ca4e5c5190dd127261dd85e2938f271c2da8827904e1b223bbc8310eed1e8e39c87a2938f1ce441986d49387270c3bf49c58c2a0e9420149c38e66270641d86d4937f0f0425c84610bc526f63f1883910ad1ef641887bc8ad715ac1e084b893771b4c4cec99d0f1926e616c82b6936f097c1908278901b214c40649b5872617324d9c5ad0b9526c62ec85d7089619cc01549af8bb2175c22583a8935b11bc4d249ab8402191a4d4c6930c8d269e2d7864b0c6d20564228853102926961288036934707ec18c49a1897621b404288ba933f20144cec8491069266e43680611145204e41288129333014c252499782e6176a4cac7331011264e04282a293230e4c251498f834a0a824c6c7df0e721f4a4c5c5430055262619a866a930f190c3238229088600aa3a0c74d0e47008c39187408e3b1c740034985884219124c1c05b00c6260600380230e3a210439f497f8da60a844bec83312f7214c3cb466d8cda1d2a4bcc7df12ef1ce441986cc8cdb21043e6466b8cda19ac0154975868e1be24b9c007005e1c84421874c92e31d34017496f8dca25b6398884a92d70dec320496985b603124b3c1ad0bf125960d885f892c70614147496192be22cc4b082c7032622024b0c2bd0516257e45982c31131) (q (ReplayFast.packedGroup 6 0x158c5ffc49312492fae2b38bea80b31d2c4b88bd114da128c1ca838d14f601643904bfd8c1225da1c5c74b12e22f44536805f00ae29ec1c5872097f716cc2d8872097f3158c25d4bf78d0224e25fac5bf07a226ba5f9c16f04052fc63688835140e0c745ef883d0ff620cc4e9817517da2fc41a583490dea0522505c1a1002a073a3c9c79309491dbe249888684630e4c25341498ede052450541cb84be1b4441a8a0704fa018402d831d17be20f43fd883313a620ec39987a50df21bec2b4856704622fbc3a589710e761db43c38a7b0ece2f440a480d10b420c1423c8165002a09540e54231846208ec0e647498fce129c1b7874897df1b4441a89dd17dd2fb6368883313a61bec2b385690df220d45038bdf0f4a27740ba825f17da1e944ee817b02ea05fc12f852717a21d1c4b887e70d121a3411b874906de0bf413b84a697db2fb45f984a306de1f9a5f9c7270e4a1dac3a780d1046e0c125f8c6d1106a281c5ef883313a6277437b86f90ad2159c1a48bef8e961d3c4b88a7b17a20e2c3928bed80b629b21c5c38b09451dbe3b6876f0e962f445f5c4530b312fa61c985ce97cf184c4744be58b5e248a5f1c1f70c852f86042885c97bf097c18f806304f52f7631c842f0c7d2f6e33485da97b300441f34bd78bfe175a5eac17f13762be23a6c2370e992f4e34985f297a314ac29387228fbb0b3418ec25f06390bd628a825f0596018453987d30fba1d4c39b84fb05ea09ea32dc65b0046206a5e7c5b50fcd2f360d181a112e52f2e3408ae595ca1b3a5e4c4790b312f1e0b985d6978b0b343684a678bb2175411381968913299c24447bb812a0ad218ec31d02f609e23d9c7bb0f652f0e3e38a7a945728ac2514a4b949620ca5e0c1bb001a05ac4d74bbf937a1bda5dec5b515d12eee30985d697730d1c1514bb78b6a1a043f388550ded2ec623783d48b7f18042f94373859a1bec1a4834b0dee1b44419883d14761fec25c84bb06e6178422f85170e9e05d42df87250c662ec25dac34b06921d025d9c07f05691dc606689808a2f049c1a486f708be1d143a587590ee2145c27d859b01962eca28bc25f0a36145c53d831d04fe2be401d82cb00cd2ece17a814905962be25d8c0410a01001e1cb80070f712ebe12f87e6973f2e7c0674bad8b5a16cc5d34bab93ca21225d4c1490e561dc25d3c457078a001c3df4ba58a4e2e8e1ca84a292172434485855912112e863b68148973f1d9c4b84a0b8b36282c2938740973b2204166889897372e6c16382cd11292e6e43d82c310f92e665cc8b9b125615b448e4b9b8aba158c48d4b99927e24a42ac8932972f09941504b95927614644974b938b1a163e2c78036972311942368400971f080458f4b8d87e20fd43624b8b810a12fa5c4c8c10c9622f25c3c3a70bb52e16125824f02e12e0e0da85fc970308045ac864296ff2d643204b7d8c1217ca5bdc46d07b52a4e2da8a9296f32dd44644b77868e22ca5bac84911652dc65b88b7392ae192c4a44b7192ae214c4a44b0195622bfe32585c890a716bc2e44849868e1bea421c0310b25210635a86bb0c8120c609e809c905f16b43f3482d8c86176c3f4c16d0fd120a60bf89b6903f0a3c14682250331200627087ff8c1a1b7a3fec4e10fe3186436f421f8c82087c32347e98436065a3d7c17d1365008e3d78022800f1ebc003475f8f5e1d7a017c7f1005d1ca63f887288e8b207c3a2472b903e1caa393c81f0e4d16fe41885be8e4b20c439247a190621e823b9c8310ee51d6e418875a8f93210c3e4478390861e0a3abc8430ead1e0642087808fcf212441447b190921fa23d2c8490f491d4e42987e686ef1ff41bb46c9905e1b223a8c82d0d9116fe3ff85be8e9320042df43778f620dda017c753005d1d163a8802e80471d2401147438e86008a395c7450045001e39580068e531ca400347278e4e001a392c725000d17ee16485fa957f16b457f4a87859e2aca2f5c5b50bd51f7e30c8abe8f2f10fc58045fb810a1b4441988530f2e1f7c153819f150e17ea5b7c1130aaa2db6014834287a70f4c2fe4b6b883e19025b4c19f12fd2d9e1508ab90df12d9600b840096c7107c2394b61869a1be241cc017018d1e3e41c878e96bf06442eb48179092205a5aec6670c8210fc2ea48478da2211c41a4b5b82720c4a5acc6610cc600aa3a5c74b005d2d5e10f820496ab14bc5a9c3290dd12d4611e823b05412d3e1a78b4d8ad21bea5a5c05d065209ea5a4c10104f51d1e01187f10e8d2d1e2b684b8968b14644854b4393e61f825a0c5ad121d1c8639080068f6f20c43db47b590861ed259fc01701792cf623a83b308012cee0b78310967319fc1d985f2966f14643724b35948e1b9a423c849108e1b9a599c4eb0dbd2cc63528704965f1574596c6810ded2cae23d866d8cda00ba562c55d15892ca61008310964f16143824b258ac61f8e41c87e309752c8e3128abe96430e8c2ea4b1f86320c440848986944719cc51147bb90821eea58ec1b10565204641c88110bc92c6e4ba88b2963306dc15d4365879617e21b1c36500620d8a58bc3bd0d9a2aa425f4aed90961fe42978aed0dd12c561a785770df52c4e1ea846308de1b12588c35513592c3e2a6854b00550cee013802906752c3609f836696170a3c145810f00f120a641486c89613061c2eb47c18946) (ReplayFast.packedGroup 6 0x1fbc63686490ad605cc6378aeb18f102c630a89c5074a02c4289854915a6288c42585dd0f1e05cc4db40b1874a12d405c80b10569074e1908bd511d223842cb80a30032271446f80110da620d441d8833137631f20e7c2cb0642097c3c8878b0e6e1ccc3d1884f107e2b4c373843b0da6240c4a2801102fe2a3c32b81cf03a608443c387890f021c8c07b8c510605206648a8bd5121d15ae21d874718e2206437b862b0cb10ed663f82cb0642122c1da884510662b4c37386cf0876240c4a68925176a0ef451f43b58596097c51d89d3104e15ac0088c2d076a23e2616c92512421b3c2db8c6f0e4228a460f43b58ada12e41da83b9185923e6165892f14ea02b22b5c8f911fe23dc2db856b185931fe165891511ea00443688835107620cc63ecc6f13e6295c4e986f715a602b428b8c6c98f70e9c56d4c7997ae23aa63bc2370e2e23c24e2c487138926760308809133a09ea63ac15f041607c20c1cadd0dcd058e0b1818298e72b8c25d4c718a6a15c45da4c6f906a27cc56983210dce10ec50382cd063e0d2c1a48bb50ae2300c3f747e38fc6215a636c5230a4a2ed2615c6cf0a3e30aa635c8450ea613e2634ca4b0d9d208e16686cf106a20cc4f98a3b13a62b4c25c86f70202148c1de83b910451b2639a86c898cf16dc3f34c6598ca25c23aac7550af131965fd882698c70dfc23383d493ef19e44fb4c61871e0f8262fcbfb0fcd005639d801498bb008c3e84c5b8926239262cc497001d315e16688ee98ab2394629c48d11c131460b281f0989f2e743674c4d8c0e1b7a625c52f18930c9437447b78f6e1d0a623ca3d0fae12ec05284a4987b0854373421184aa084419186e68cef185433b482386920d2c3968bb510460c8c3478c338ca61b9a609c1a5172d1e362dc81a10bc910a61bd843f075508de44c801f11e508be1da84b883a308bc0e8401f803e239a0b4c169182505261dc84b8824b13ac3f8401f910230cc190825f029210a43c688e10a522b4c42287a313a60bfc37d89ff0df2049412f88450f460bf411b802f0e8a1e143b5801e8fdb175c2ed8619075110a6190825f06960d24470852915a6212c422884d0fae1e3c4e987fb085212943f6855d0ac629ae60588e488530b2c5354149986605245f68429188e097c1a5834916ee219427282df0dbe184c303861f11d223ac46f85ad187a2bae34583bb15d628a2214c429188f1e3450dc48d11c910a612f82cb14360d2c1a4848d11ca14642148ad2988b274c621c8eb18832cb4476442990962114426878f0ea6274c3fd831d085130f63a58c3d187f20ac4254c3d86422b4c5aa86e70a5a195c53d4c3b81860314085815698731c4c47849778c1a25da3ffc4eb0ffd30de5cb88b2986b126c0074c3391e21c4c0a44c31891e12440074c2f8cba1752616c721183d03f629480fc985727d45694c2990a223ba031c52b00c505260a488ee984f17fc33785d682932144473814911dd30960db800e983b1ec42804c1180220f8a0a4c149110130062cd8beb15b12fc62cf84330b35145e0088c1c86e706e42fe4149859a2fc437d8149093e097c246874d11ca1b4441a8833107a1f9c50387b114761fec1b984b9097605fc28b4bff834a25324bec1a50d9e25f45cb4bf197da052218fc25f063d2fb6246848b17311d3624588e28293052447347498c0625da1c5c25f04f60bfc17e805b024a1d3217ac493123905260a481cb11022fc447086fb05ea309c497852b0a4e0e2a0e5c55d11c9052660081cb110205243a488e09693199437847498a56149c477838b80c20b2c37d834906961bdc12f8809137620d44ee8a0704fa05fc0ba838b0e8e28a4343874882930524470431f863e2d220a4c52b11de1bec1a4834b137605220e5c5630ede158c5f685631822158c5ff856709ea26ec5e88c1f039530066128c0111022384613c6fb06920d2c4778809071620f43fd8bea980322042b18bed97da3042540c25f063e2a025f6cc2709ea300403082cb04be202441a8a0717da09f2613c5690ace0d24600838b80c20b2c12f8809137620d44ee8a0704fa05d41c54c259102308c5f8c8e111de1bec1a4834b137630940a4cbc5107a1fec0a441cb859a2fc40e54c25859a1b444ce8bde93770b344dd4c238ac6302a610c3230dce083c17e4c1f86960d244b84c1d88a6117c1f24c1b8cae1eba5dcc26517712e8637d834906961ba4372859917d60c8c21a8740969702942cd4b458a522d123f6cbeb0b3603e63a580f9174110a62ae8beb0b3225c4391842909f11e3628c855d15a6291c37d47618242010406840fd94ea2b4a056c25f06422b4c373843b0f1a14d407e810116961d8405645358a6a1cac3f6478d82f60c74108878d03a51fbe21d85350fde26ec0114c198ac6304250dcb5514362d2a5e4c52d179130563918c1512e1305e340894c982b159c5f584530a5a2ea42cf4c138c6207c2608c4931211303e2468914981b010425d49bb93761f7231ac11d0b35007e12f884b108a1e3c41587a305fe0bf40b4863503e2007c0bd80d100b609fa605c49311c5018e03184a49813016c2524c0790261d424fdc57513f5301622f84b8947f15d451f8a2898070b3412f8321106a20cc4f98a070f4a2b4c37387dd15f22f7c13d843b02ea016c53d87430e4a209c3b287810b7603440f883029803))) (q (q (ReplayFast.packedGroup 6 0x365e44b8265112936562ac85989b2730fc3724d9182760d826c7c0250aa9363602680e69b1716b42e44b45968a243428f892a9b1306bc1594d8785ba0c640b781bc87ff0ffc2008445075d361609d89ac9b07005c0f34d81849e00da056c26f01592676167899c97eb18045fa4b018c522c024c9c2c113251546083802a8a9f153c0138550815b071405644cd84be133200fc6f3003d2a7e1668a9e97eb1d245fa4c7b8ce231ea5d3c371174d2eb61ba8bac953316d454c4d7f8d4a17f20b4c20f02d12fce1238bf2937f05b44df4a43948600da66fc04d19bd35f60cb85da9af70b7c0924d1980fe34624f1c9e3094535e61328bce9aef00240c68b0a9aeb06ec2fc4d7398962ed26b8c357056535be36a8d17106512fe25f89bd141d35b604a82d7056d27be00889ef157935ae0b585d89ad3159c5144d6780ea3596170828e9ac70c843734d6189ca357e17386de92df16b44b74d5d82da06626adc3310de1356610086429aaf01d41484d5583560aca6a9c25d0549354634686f9047235223c5c3230f15353e56e86e89a9b2b2c37c4d4b89ca3132412c5630a5220925a1cb430dc935262d685e49a8f192c2d78a8f0b96351618d81730515350e1598d4182d6066269fc56d14dd34f637d8127097534ee29986e8871f14c41c784a29a7305bc18c4c0588c230124fdca3b13a627ea69bc18d052134d634686f89a67215c42a87d713e6294c2514a19943232c2698c51f0945348e691883492cb18144b24d2f828a166a0edc2bb03b60ad2696c6cd133e1732695c0e5062d34a632585ca9a4f19543724d258a461b9262ecc5d08f5348e4f98d218a3e1b9268fc5630e6125be294839312dd27964f28cc29a3b0e142ea4d1b818e031402380a094a70e1452986e49a331b3439cc7391065345e51d8a6e9a2b1a342f482390df123e620088f908051de601787790351344e15b8cb90569344610086449a130a3c145810f1a11343e1458d0d865a0cbc0154d0b851e0a2c2eb85d9021e112c684c2290055341e0ff831104a2190a682c60f13b5340e17182e50031340624d8cff8932003a226c44d022600aa67ec7b109f213ec37d845b024600f4079823d0e8a1d3c4b8876b0e4a2fec067826b0fcd2b162ae86cd106a20cc41e8ac5149a1ec44e987fb072a0e4c27d86fb17d61664091823d16552e7e28084f9024603dc5cf4cfb95de1e3c41185cc872319541c84477979216642cd847701f61d02612c5f50be60f1c6124cf98046206c32c4cf7809e20c267ac2b3056e04ec04e4a8188062a041ff407b809601ea679cc1305420a8c0d2808510e1304e4908c13119d33c6147804b161533be1b584b899db112c1d54ceb8ada1bda644cc890d9933a621f842299cf042407349bf8436080a4d9c2c304ba279a3d7c28d05220b8c0cc44118ac616621bbc9bf077e10441bb417793661ebc0bb4ce582fa05de0bb8980815302140544ce381360ad2670c6a919012f660088bd9196a0f8a66fc135013933763058a1299b70ef466cc5590971335e03f82ba8adf020c2b784ba99ab14943744cd38ae61bea668c09b05750a060d18a3680bb0ca402e8280999f15d45144ca9837a093c6544ccd8a3e2932665c6810df1332623a83fc998f15b425d4cc58cfe190a39dc73b0025330e2b686fa9983156425d4cbf8b721c9265ec6ab0b121c120a5c14b023f047408f86fa99771ad43824cb9849a06f265bc2d5051d32d6228847c9967147c3744cb18a3e1292657c52915a532b60ff8318995711742f14ca9848e190a653c25106d132960ff8359063105262ba81489947183c36f4ca1871a1c9264fc559154d2a96539856d1549327629484a299371a1c3a54c99869e0a8c09486fa992f10dc3724aa9955212f264ac0c90625317e62f897099270e2c29a4c9188b6323e1b6840c8c6b159431a4c8d8e561ea419549c190262702645c6cf1913209c4194c878636211a5a6c34b169910ce21884330945321608180ff0949320e1a68b510df132060ff86428b8727cc2e186e498ff1a4c5fe45c393ba1f9c2e184a2953f05fc54f4c7d8be631e62fc869f037531de2d885b30e3931c606380c3025e055a637c65f0c8131b61ca838d13012636553898d14e531460998156985b19a4333802a985706942db82a5010e1c92601c2e517ab01d41464bc5804e009433e4a818702118c1ed49c5877e0f044b949bb866e0ce401548f986f20f6a119c313043a0c620f7c23302ca07ba427c313062e09245ab483f8326175a411c6c704f120661ab83108fdf16cc3c9c26110551e46193878b8cae1b9a3c4c5b304c21f9a39bc4370206084c2b5457185b20aca2b5c72303a51336190851f0f250ed62c686af0e09074e22e812b12e1073e30e801707fd02c62b88a28815b02b447782cd18ee0d241a58c2b059a300c36840ad98ee0c8411b80b103a602b40e784df122a0b3440c41cf90ea21bc1668bd4815b0c841a4825f0b2e0b2c40c84db099a073c414831d04f6251447e891f178a004441a8c6f13e6208c05641d38b2e23bc47084df09b6074c43242118d2617d20e9c2cb0642097c5e289bb106a27cc50386e7150226dc13d864902e605d402a8bd7091a0ed2058cc7706420d1411b859718ae2ddc47788e117aa23a40e988650162237c3698835106627cc50389d315a61b9c4db831d063e) (ReplayFast.packedGroup 6 0xdc1ac81fb141a28846ad81710c46067271bc3050d9d28866888557068a288452d88f2985307ec2ab860d02e205cc71b8c290df539de36688ee9c6f25244ab8e3912b5305e68883451c6e1444071830d006e2834128835902e22e0c0b9861f182d39ce2f78e770c2a39ca73dc2510492190a73cc89312b622bc166889312a2256c4bf88c69ce717bc73b83ed001a0e141d7833f1cea009c7398173001200dc07382510a2219042ab8e7917062ac41a28e7a982f2ac45108d2d182d2886510895a9cf739ec2e688e89cf7200c4e986fb11e5305e60b89489cf3002407387030a2139de00683ad0752174c21f8e739ce639d609f81370a2139ce01b8a0d049205c2730c10701cd2a564948951152a241a2f7c48d0bdd28be12f8a2e8bdf003473085ef08263992738c0c3018a042c03e4e6f8b6a17924cdc99b094d399e48985b5122117be2f780350066399c1b34e6d9226379c4884e6b920239a653789229ccf39842f78033001a002472f80e7004e399630a83a89cc716d44764e618bde00d4019800d00120ebc19f802701ce397c1b34e3b9c76243a72fc5890a2117be24685ee9caf2ac472b4e5d9286247c4a088fd077a2a6272bc5cd160222a472ac17f11192e6e5cd86ce9443254c4a2894d12b2332c5108b009c5b256c4ae86cd133e2dc260bcab11cae27f46968c1712a527f64a18681128117be00685ef0c3e184c1d645ef801a0d1471686150ba6185c2ff83a9087e344472a85ef0aae15ec38d8d5b0de20c1c0b8819f11e627f472c8c4f1bce254a721c95b12ba2464721893e8bdf38b430a84930d6a17ba72cc6cd1299395630a85890d42124c2f74e2d801a0e141d7833f075a00a468886090c463954716857b1cb2067472dcd5b0e35396672c86f10e3539662ab8ab1068a0c1c0b8819f0e36356c72989fd0d9a254c6f3894c9ca7394c4574e2d801a0cfc35a8e2c9caf1be442b8aef1406173436689449b7f36fc4a74e558b121a847164e51929a222c72889409ca7256c44989491ca305fc6964dbf926e253448888a71b7e2482727c95d124e158c49e4e3d9c7a247a726c9370ac62482725c5e912020ef44914e49897223ac723c3bd11bd2ac655889430b6a2502722c93f193a2462721c52914993906492856312752a7e2d78a9e9c7f06ac0b84e3d8ac624d271dc529126938e62d78d2c9c6f144418486f09c6b097415045ef8ba600341d4843f088a1444239830d07b217bc0b84e338dca38c64708e2f8a52239a716c48d075e0eb422283ed08e50fc61f88e2b888a0ea2714c0dd021e0c5a713c02b08362dfa712c6430cc22d646d3cd0d1b4d388e09d8135063127064e08d48815705142cd8129015538860d186850bc936860c28da099a3185c6e34771830e26ba37fc6050be9032e06587708b1f04e418c8b5b043a0812264c58d0e061bfc2c781b9057633442648b828ecb1d940674e1f8a2a29ca70ec35d1c370d7c01b42b9835e0ae22a0c6af0a81386638489269bef024415c44cd80c2232426688f09b6b0f440074cd199a236d46fb8e13001d33461af8cd09c2f0b6c00e80be9c2b0d4c1aa80369c270f442fe49a588e204fc4d24e118ee61d0a707c09b06be2c64706c49518b1382e21082029c130b5458e4e0785aa27b265ac709129d0f9e1f18cb507cd381635587049c0723f44828a8f120138065858079004a06626ffc9f3166d270e1688011138537f62fa81b9148537ee12d8b129bf306341474df78d5e1ac401b45a9803a030c05e85a909d937d61ab87049937095c3624c618d12326a219c43318c12ef63408bbc95532aa43664df380e20a326f8c51f09fd37be323821f17e537b616f82dd003137ae16a8d08860b2194164c2c911650c06182830104d609b41928323130137a60c385d89bcf1a043988a92976317d45d885f89bcb06342ed41fd83fa00da6f1c189066e0a425c3c5fd0bea180c1ea49f793ee0cdc19c8b8693ef0a446ef84b113ee1bc26f0c55708da1bdc2fe86811241377e03b82909bbb180c5214333866a0ccc0154b87805627dc5c34ddb836e0da2418c3571ae21c1415d82db10612b0e1458ac3052120562d78a8f0c9620526ecc6f913fe20826ebc0e9005604dc19981f50621375615e828f1735374e320864504961a5c01b4dd1842e32324bfc1a512fd0d9630483648a830f2c2fb453d8a8214f40154dcf821a2f52694c5af1a51373618c810901d1372e11382909b9316242c580369b8f064c41f85d908963422406c80d12f62a3436382a49b8b277c6614dc3844a370608983409b7f1b3441e87fb1066274c41a89f30ac614a454b8b550b362a1c5f586fb023e08f456c4dbd8a522bda6c2c2b70bf236142fa4b5b827e2d6a6ddc5470a9200aa101c6450c82092c1014db98492080a6dbc00d083a08126dac099057536ce005809c9b631ac43824ac58a2a2b126c6c1351b1936be35e85aa9b5b16b45384dab8bfe17d21f0c39307c136a630185f49b4f037418b4da58d0222a26c1c6231b0531762948563155e215c42a885b0fae28f44f987fb0946129425c86e50dd210441ca80ff0782195c62e42a9868e0994154408d811a003a564cac90dc9368e10c825a9b4306b40f24d9f837217d26cecac915ed366e2bb86fb024e13026ccc9d30ea61bec37b84f9047a116c4104aff8b5e2bfa55fc3bd157d)) (q (ReplayFast.packedGroup 6 0x9940d285b50f2e1d42073c493091a039a4e8c8ef13a223ca742c56317792746366883313a623b47428d96939b0b341de89d0938f1a044e68a3081cf03f415785ff0c2a038477c83851d3a0ea401389c71c8639b42ab85110936039a736ce6d1cb21b344a98e8792062ef44924e6d906a20cc4ee89d30dee345c340894f1222327449b4d1792aa24e464e8912938f0abc30a83a91d3a03f42ff861701c23be42e983851a2e271c74e88ef173a0fcc2ab8e619d0e2b924e3c8dd12b6255c4a88893115e097c16689c69a2f39b40298e610a22155c68b8557144223bc14586cd057a0b5c41d8ae514ae3a146084d1792a224644838929094e345c3e943f38a22126c1f949d58aae1b344ea8b7885ff126c17f404d809a003a070cef901fa0abc2e986150bfe12340704e7392a2224c46381a5152b256c4ab89510d9a16d441d879790262a52070c0330f2e03841d4420791b6234429488cc81c300c401482070e3615fc28880e1001e05c4479819f11da23ac7398a929df704f477d4e419c82256a77dc1350a213be624682af0c2a3a744204ef785aa0a2a77ac8e111e232744734ef3926e28c447d40fd8e1203f2438c921154e21c24cdc4bb11c50bfe01b89a1001d08d64cd890c81fb3bbc07e41f186060bfc11a81f09de3227464e88a29ddf162c2f78cba81fb123407e4eed9d522322775c2e901793ba61de8a8c970b22d453788be81fb0abc2e985ef01fa15f424d8705170a0fcc288846b006d0fce0738027020a0ea41fa83f30b5503f615785ef01fa32f401b86ad03fa340207ec493093603f465d49a183660aea07ec5d3070a18542ff86170752009c00e84ed0b12155c0078a2102ae03f405088f1134223644a98903129a249446183bd0b6a099457e49a18d9a20cc51d8a9f0faa29340298ee50a5202fc4d04ebb810a21b254fc911121229bc47a40fd806e3af454f81b305760af403f80fd12b2253c4938b17120903f607e893b122a14a475d40fd989e20cc51d84bb123a233c48480fd113d2e165c28d009dcf01843ea4ee5923a14a44844ee39c220602770c7d50202293274ace9511613b7e023800e9dbb09944594ed785d6207a765c529126d39de320824b0c8939ce4098e769cdb28841484e2d937639ca157c2af1bcf123419f884083fb07f43214bff81ae03845ff802a9b2f23cc4718a9711cd2ffe5f1800e960f39841484b05924e26564a78a6f12090cee5838d96855f17bc1c28995091a124c24d8a63075e0eb41d8833f004e00a41fa86090c460abc378871706762ffc288855711e62c140cf8d8d16f2215c5018e590d9a223c0d288c29b1b0aec15982d719ed2ffe0738d8d0062003c1038de711e60704582817102e638b44478bff118538b65588eca9bcf0aec0cf88f3160b2c144a9893b129a24942b18de6960b1b3441d881311da28e654988ea855f009c58285571472155c71682af0afe15ec76b8a9f8566003c38fc1b3006d0abe2ab8ab1001e2a7c76b82b50566067c1578e6d00a61f544a2895312b2192c38f4b058a22039c09685ab0e352bfe1df84b894732c1457f894512a6223c4ac88c3129a28e45804aff95fe2c16558894911ba25745b98b05118d3b6e0dc82ba9daf23bc15e86cf106a20cc40289d30dee23b447486811602253a57fc6cd106a20cc40289d31dae1bec5c4834715fd39964a4895712ba39944b68af69db309943f34ed791b6253c4aa88c50d0225d257fcaff11a52e265c488bc95ff2bfc46b4b8991822e2442949958bde0e142468cbb075a15f43848609132a23c276ac17f1159265647689951da725144878e3b14993b464748af711d93b3e2bd84729d9b22f416188a49d9734b44744a3994722aea764c9230ac624e25f2cbe5123d39e646388af04ba39e25b1c5890d562d8a763c6950c853b16688800e9d8704ec01b4ec191b22b4c4554ebf8a7600aa2f7c4990bdd3ade4898eb712313af6148828b05ae01e275dc91511b2254c4a688ab094616d412f86c89d73293448b4eb799962442758c11102260a422f7c48d0bdd3a86467808510c517be75085d31d6217ba75aca4d11993ace0b8800e9d6311243f68eaf8a260e144778ead949a2382755c2d7051d3aa619088989d4312347504ea78bfa2ac24cace77132a2c02752c6cd106a27cc37488f09d433a842f74ea39016265439a883b0d9a128c48a4b0584ca2c12750c49914c5202668682908f8b256c4838893115e25444948879077a1f144044c11920222344a58923182221ca74fc955118a253c55d88909d3b10fc1bd83a8982722e4609888698230ef46084e9b92b6254c4818925129a332c1de8e99956e2a6274bc83313a63a3c4794e95919e2a9c4314e938d9e3a4641989d31d1f23b4746cccb11d50d8601a83609d170dec0074e8995de2ad42e48e5c9b4b36944534e8791da3a1634088ea9d070de41ea4e77907639da54fc23711ae234c46d88d910fe225c3258a9e9d030b841464e7f90aa1bea73ec95f11dd17be2f78d009cc301247304e73846e2322732cb7112b90ec61f9844507612886013802906810fb61f68379075917be24685ef001a39cc51085d31cfa00dc071813f0a221e5c20d8e649cfb0934614c1fb02e1305e1ac835b006d288673985ef001a0d141c283af067e0eb40148d1107da305c09f8037141a0d64614861f027e) (ReplayFast.packedGroup 6 0x28e62d68a30938f27cc76849a38ac62f2a442cadd13a9217641a89f31da223c2057c499015d202e5588e888f8b27342948ef28f2f22ec29488b68ea3396c49c4735910e248455d88b88dbb339c58345ef920222344e188728b4b1b042d5457d92a63a1c4a644e991d202cc75c43f187e22402239caa710c9109e0d7825287eb24044bc83f19cd2252a1f6c6e309550ec645983ad858e220219fc4e911e108d63668c4510650676071831881c30bfc0da8036815f03842468e2d015d038630980af8936124c24680e1015e17bc1c28235075e0eb41d8833f07da009c014842707ea0fdc1f8857d0de20c6c3848de70c461c5c35a8ab1033a003c0ae85a50d9a20d44198805147611cc07185110aae23a447088eb11c634b42e48ee10faa12e425d821500760efc4c04473891a124c2d2849b00fa055c23945a59562394c4478945115625344a98e4102fe315c3408cfb158111ce55884931ca61b3441989d308e6228c44f8da5152d11ce24684930d9a20ec409883513ba20cc5588e510e6a11cc286831902de169403f82bb017e23a447086dd14fe05fc42e473595620bfc74f819f11d21b745498e548dbb34b44d988bc8afb123411a833f108217bc070823507e212341d78029015e0eb4311819d004e0fb419f83b1070a30d42be8ab11712374c36e8e571006202c41387351a2e3bc41388ea28dbb3b5444843f1891a08d430483ac846b268c24d800f01c202bc2e9823507ea12341f88e9d092613b438b83d9075200a401385ef092612342be84ec8a6f28cc46f42359346174c24d8615046a14dc00780e1091a3a741d484450052009c24983d9015e17bc2bec3431d662cec17f86b51d9d14de24d800f0926123405782350c2a3a7407083851a22185c7778e431b7e39b472086cd106a20cc4ee89d31a2e1a0429b8a971212273452642358e2e126c0078493091a038437880af093618541d4802700fa111474e85d30bde0e1468887090c2e1ad400e857d0aae1434628831903f605bc11a80bf00fe3bec01b85a51066313c72c8903124a256c5de89528b4b155c4e98a3b0976248c6f08928846b1f144778235189d15f600e8493091a126c03e83d90a2211cc071830b1d3e055c05080bf0926126c51c87c4846b20d441d89dd14ae08d43a88c108aa3080418c40af891a02ba274c847017723a4059c64b11d902be07085ef015e11245318d0d0ba60c44189829101ca1542057c0af07ea0eb42ff80af07ea0eb424980b30c2613b2059c0af07ea0eb42e9849b01661b742748b0a816717bc0708e8b093602bc1fa83ad0752174c21383850c2e30a42be800f092613cc05d8d5b0e3e169405940bb852202ec145471f92b225744a7892712aa241436685b5138d02ce18d849309e63acc288830b02e21c7c01a81c11d560b5c05982b48e3f05c40cf8a95006e3a7c11688ef0d9a1e5c41a883b106627cc40989d314761b9c47688851526194c08088ff124222fc3918149162a25c22bec57d197502be05783ad0c3e1c7a72dc52912251c7e05783ad0c12038438f8eef1cb53a8e580896d151d3a7e01b81b305fd374e5c485cd1a5a3a8c48a89590a5224ea5c4ced3128d1c7e05783af084e00a40708d5b075a17bc745838509263acc31187111ba61c7c0cc8d4102da0c4414188e911e60acc5c4471f870a03842f78e8b1ab602bc1d784271d660eb431183b11ba6009c1f6871111e6126c24988e917123af438f800e97132ac447788e111c61b3441a883b10663b84402881313a627ec74f8b010b922e244a58657162a3b166a887408e3f124c38f850d1a72363238fceb30a220c2c35a81711d9e1c7a759c0e30afe1442057c613015d30a624d8ec4815f174c5eb80ae9347174c5eb42ff985200da0aac0e3006d02be0708d5b1dde1c6c07085ef1d16126c2e986150752009c77784450c2e0e1442080af0af615fc4d1800e815f124c1ec849b0a2216ac07181550d6a3b3c7598053015e3b9417f8e7311de221636687d51076244444288b71dfb204c55d4eb385223aac1858e73147323bc4768a39033e3aca51cc6cd1076204c51c4eef9dde03842f78d01197616244d1c50d134600da77cc6951c4d3b964a987d5122515462a881f5001d3a2e21f833f1a1a174c1888313101203942a881f51d153b2e75a88e69d73214c4764eb58ac6238a421c0351085038624680e09d0b06e41594af390ae2de2070c0e115e638b630f83ac963706944404af38c2603824f8caf313a9274629488f0939b3b9449349519d96253a157c29105160b9403c40e181c20abc1c288ef0a7e254229bc8fb123a24dc49c8889114616d44e642af81c20abc29b848d13a1275677686e893a3112428985d3070a15544e88959122a128c3eb884b1d623b024e8c5131d6a1b3475c883513ba27cc5698eb11de114de07088ef070a14dc4a8c5131d591e5e3668a4d106a27c448b40e1855e17fc07040fd95ca158c073c493119d038607e80e7055e038430a88f3092623b4473875191c623ac74288de81c31c5c07043f396362322073c2af01fa038430b86f10e2e210421f8e2c81c3123424982af01fa17fc77c89d11df20abc2ff861701fa039c30a875101c223644a9888f129a230c1328abb0b6a301a070c0fd1df20abc30a85ff0c2e039c3a880e11d3a27541f9475191ba255c4a88893118e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac3d486f70df61a1c5da832a91b31bdc42a881713e6215c5778d9d1a522c0454789a7086e084c08184571786323a39bc835107620cc40289f31026274c6948b0115ee2a3c54c8d510e6e332a445c80513e6351a441c0b511d121ee38b8e4c8fe707bc31f47a7951e09c43f345d39bd6288477b40b5816a23ca23ec47d032a262c5a4447d844a19940c689bb0836080a07ec2390ea9039e4ef83f2816b039c2e8866f016a03f423e85db032a06344c582031692106c4dd447d91de039c38b86cd1066274c62182539846239a07ec0e70e2e19bc05a86170ba2094c11b88d911aa235c4688b9d0d0203f2129c66f04a6176a047c08f001d0fd60c68c3487cb16dc2f140f7940e27cc07b43e38a262bd2140c83513e6280c1908d630c920a0214fc3bd053e2b7a07bcd63136e19244cb40e787ea1744073865d01ee0f8c4ae861712b619742e88893115e2374190825f0bb60b340b989e687c7176c0ca83e281ef174407b80e70cba176c0ca83f507c7063410181c7884230d207bc3f501ce197430a86170ba203dc4ac81c712050c7639687d107c5071e45588d904be0c84447894d0c52170405682810f1e2ad42498925077a0c741f288ab11b2097c19086f90bd221540e389f30f4a09fc7608c210dce040421d8cf8863b1e3c4cb89b685031e9c42b82fd0df207ac66240f787ea039c32e86150c2e174427a8493050208dc2cb847d0d9a20d441989f3140e1e944e980f7129e222c453832115a6358c05682cd063a10ec2e989d681ef1b3441989d3106a1e944f9829509ea1fcc448888310f6221c1908ad304be333c3bc867f0c8607ac41683030dea307c07b8b170ece1d823bcc3bd1076204c4eb8a310bd20d241a585b90ef11fce36683e50fe522c60b78ca8905b0c8412f82fc8fe7275c056889888fb2e6c41989d308f91dbe45c834718250a0646588d510fe225c46782cd0d9e20ec419881313a625ec3b7829507ca0b34367883313a6333c51d883b10260ef456f86f915ca17a409482808edf333c1de8897059a0cec458897f19322a341a6874f0af316e461541d18346074223ec3e50df225d443e80ad11290f9633f882c87c70f8c1f2843108f9039e479861501ce124c38f40e787ea1854073894d12a6240c46c86810b6a124c74d89251466203c40989f3102e216466782f311b21ba4373843b0ca62ed42998c0e85e70c8c19282f317ba2ed2073c6cd0c2a185c41d881301ce222c44688830d0228cc3b740e78c2a23ac073883313a620ec409883511da27cc27a86810b6a2a645498ccb1c421bdc22e834b179a1ba4373843b0ca615e41df89f88af30d2c3968bb50fe614bc2bc4bcd85e22f3a4fccbcd04da2f3a2e8c5d1015d1b0e6308a7a8ba71bec4ff831f1925039e41d88131196235446b86811466039a2d4c9f30dce23c21fac6bb0169065e482815591ea14a447d40b7815e176c5e580af0bb605cc0aa86150c2e02d43f485d3032e00243618b0701ba38a418c835706b612341748493014216a41fa80b70d9a238c41a883b102623ac2da8bcf1166097444d8ee910f51b0e05783170d820374015850f089d174e0c58d008a7b305c1884155816a02bc2ed8bcb02a9142648283bd124d02de05b894a82ab1c4430b87e902aa14f45b78509062d0556388848d0bdd02d605780b502aa176c60882538c2e1ad43f4864282ab23cc4778617015e02d42ed8c110fd21c5c2e9818b02d6262c37886c10d6a1b0c19a802b089e104c0aa83450926313c41989d313f239346658ec882ab0c6412981548ba702d405785db0ba630466ad81951315174e05785db0c2e174c5dec197044a1fa41884a4994921be2560c0af1821174e1a285d2816b02bc30b80b5158230445258b89006e038c6148551177930a61a283551cf12ef62ed83158fd20c540cb4ac1816a185430b80af177a30445258b89006e176c07181730fd21914614841b032e00ac2a88e29091a388c1aa813115820fd2614c225062d2ef60578bbd1823176c5e5c18d1a012ef605a8b891496185c05786cd0bb61fa4321867f13ae0d140cec19d006d2e2634c8c80957714e475f4a4b883e1a5c32040b5816a23ca2bec3bd14961b3205ac0b50aae1854249857d0aae23ac366883313a628ec37b86811cd52a561938c3294c7374437449ef864e1ba23c3c68d0e9509563a5878704a917be0148d8e816b02d438d45d39d22313a29bc313062e092410243f5929a245444789031156230c43a82bf04ba06944f740b7911a23040d285ee816b174c24d86150c2e124c05a80af0bb612640c6800e816b2e241a280b5016e23ba05ace73152a067c05a40b7989e20cc4e9883b10263a3c29b80b5033e23ac549892307ea1bd453140b585660aec17680b7016a169229bcc4f1066274c5ce8e8f1076204c73088eb0dea2aec29b88ec960f08941a145d3815e185c30a85390a7600ac24985d3032a176a2e9c8e3177a215c47685d3160d2ef65018bbd189e25341de89028ba70d142e94bbd956a280c627844912b50c56112831497133a6c74b8c4e8ba73a344794449929a2a644a943af91da16bc47440af815e112424685d309320eba58acb7711e52b0600e8eea9577221c49089231172069473745d38ba61234057844915762b02583c50904652b062468eaf015d2aee24c87ec94c739bc2f483bd1201) (ReplayFast.packedGroup 6 0x2a4c54c8a33199608e422e83b70256074c3aa87830f9214a454886e90ca61944179840d0fe5004e05a814f00b2188c27a82770d9a20d441d883305022ac40e2883510760f9c40289dd13e6295c0098ab1106a20141f387a91066274c41d881313e609bc0c0896f0cb6159c2b48c4b1b7a2a444a586571d890606137883513e620141f38ab1038a165c1f68d29151e2bdc109818087db165c41a880507ce2ac44808a6114e208542554277829e02d455880590c4607143668835107620cc13b8281900a204c4e9894f12aa241448b8c3315262a6466583931516193c1404277906a20ec40289dd13e6295c1f383ed002709dc2d28529120222a4538879100250fb641a880507ce1ea44f989dd05de09bc2ba865b1b7a14a454889010dd20e4c64b83ec8cb724dc39b89388aeb20d440285750b4b192c538873711fd15d641a88050f52165c41989d31076204c4f989dd09ea252c4808d5114c229c410a89e712fd12ae1378ab1038a20d44e3818107cf244439b8912830320d4402818114e223fc39b8900830314cc41a88050f5220cc4e9883b10261e9432586e31296240446b8a7b0e86279c6a889b50f021dcc63a818104d60bf2140c2391dc215aa009c64b0caa240448983930a6629fc391873d0f9e004c1f34277900a27744f98af70dd2240448988a9136a0e4c13b84aa829f1aec2468c13016a196c469894700b2188c47e8941189202bc2ab81c5121e1b3441a89f3029e229412f832115a626742898e3b10de2bd401581530b4a134c48f857505021bd41a38778829f196c6098c4919ce155c02c80b5184602bc57a8abb005630d4311818518a2053c2d28493191d196e62480af00b2188c24687750cb5225e12f88268cb7245c482894f0b5a29843668835100a30cc10a89dd072618a444b893d174a3b8432d4897922e24144a785ad14c208543148af5188a00ac21d80ef0cb51dd63668c131892339c02c8623038a20d441d883313e6204c4e98c93112e2354103849b1066274c41d8813106a27cc0078c51022e1dd42b38c4b0a5214b4488889d1aa21d2c60cc79114f51dd641a89f309ea24dc486877504be1e444f3828091ab1ba437282171831225e67380af15ea00ac24d80ef0b2e20cc4e9883b102620d444b849311aa097c41389758b5a23aa46ac9f313ba2014453889b113a25d444f48979066274c41d8813106a27cc27a88cd112e2354007879113f235446288a7b13ce045c4ff874a9927312460980591926126c311826f106a339c0e287750ac6331424989cc998b188c6404c519496314401b4775900a24dc47d890d001e16b44fc839302ba29c44da865703021dd4770874692df20d44f988cb119a234410388d512de33143744ce7801a382a662c655106a277446588cd072612ac64bc0ff1ba1324e24d8557157612640578af50056124c00786b51496061431181fd029e1694647c4f300e23592640cead11be0e4c4704975872616b44fc8d510aea34b46c5821512e9314634c81fc98331ba4372865518a2159c2b48c1915a60c9476288a698a3234456988a29833225c60c88d49893126424d800f0d6a2f8a622c905122e0e4c5264c138d76304a619c94f120a36b448b4c2988363442611c4931c7930665aa8ec498271b3441989d30932304c32186450cfe143c37c83450631304e1008c34981f009c7134c0b9b4e00aa57ac48515e92ade1968259156d2f7624c849b0c862f36100800e956f07e40c7822a889325344a9868111b21bdc55b84489547008c39187d115452f0e34583c10bc52a8e4b8847b1545016602c88ee92db306c32b896c969319543d4896d92da2a4202cc48d00b223aa3e6c59b0b32047c3a587cd08f60e5421a85c89107106c241844e8f5b26ec3784059816a23a402c88808eb723442d0cbb50a5f14cc624405980b214bc16382d10b5a1b3441a883b1066204c4e98a3b034628a437d849311c612ec09387e70e9e010c3ad808a8a5f0164367883b1026068c2d688331476274c51486fb09261eb447142f59a1a094e189831101ba2c5a02cc0590e2e094a02cc05911d5068633080af15e9016644086cd1692220c05a862700b20b4417a81a10926393a0d0c83b1026068c41a88051836068217acc191219068641a89f9107a1fec41989d313e627741ee84f50342159c2b485290e96305437487cd01f611ec2d0405991e220d44028c1b13f220ec40981a3107a1fec4f983dd00b224342b3856912e21d2c39187cd0a5e11ec37480fb0b41016641a8805183627e441d8813034620cc4e989f313ba0f7427a80590343279c4ff897505e9016641d8813034616b441a89dd0ac6159c2b4805903421d3a5a4c6cd11062d2447841a383461a346a44b9b887617225a4c8e1106a27e441989d31076204c6a88805183627cc4ee859709ea279c4ff897518152c5e0fc802a95eb198420d8539089d27e64f988050caa325c6c549e78b5a20d440287a91066274c41d88131aa227cc4ee86f50256178c22e89750ea9275e20d844e936f10e43724329865234ea0d0c7bd0341269e2968d26932f086c6ae47ad8976322c093804309720a6c01789c50f5a09ac1a8498b952214a45768ba114c525fe4ff89750926248a4bac577120725c41e1872280b315a402c43c38a66321437441a1800a06841e185e68f530e5432a85c88657)) (q (ReplayFast.packedGroup 6 0xe4c2e8865b124624e413d868f8ac62aba32dc64b0d02202c55f884b139a1b922e8ce450fb22dc2104cab1121a242446688f5121e24642e88563152e2bac42a8209156228c44078813100a216437c8eb707262dc2313c9010d02241a2f7c9fd1291174648986811231173638680128b4b09946038a8c8b4309942bac5291b25159e44b88988957064c65b406b80d6003a1b0c03306c112161ae870488bf10dc5cd44558d562daa10fc41f043d1126098813b0189053e1098c8c81ef236c4628265104d02de48b8a731159004e47780130e12004c0a780f708921aec05b44498d2a19745ee43fb877a0694163883b10662aa4409897b147629bc0948a8d0bd21b1c2dc8c2b16a211843a741b38366340207bc0130e1223c424680f7029e1aec56040f7829e004c38886cd106a185c2e88b9d110a081c07b889d0a52228a195c80513e6205c19543ed96b2292a1f0c5290dd2212c3eb8990829f053c47743b7859a20a21bbc909123a36f44934335906a20144f9881711da23c4474832b95ee2c04547864b1a5210dc18d810304260c4453d81eb0f8e18e4648863c838f071c47e427b8ea225520e3c94114de247a0a7c14f00261c24388848d0d9a20d44f988f103533b4471d875111c236f4473414f8d76053a0b2c359171e003a0a7c48d038e053c31181a9002613d438487110d9a20d441d8833107a27cc4098a3b11be09ec65d85570b0a238c19589d5040e38ec75486e70cae0594470432b94de253a13dc1a9029e188c00987110d9a20d450389dd038e1c2419e86c1015e1a5419a89d7093234046288be317fe04c41af8ef9022a39f419d80530656245c44e88cd1d5209ea19ac69515f5071e0098695066a190c0ff8dc91975053e0098709002606a40a78c4f106a27cc0e38ce70f4a1a54388849b001e31442c58643197607ac1a2835f11e20cec4ea82071d520bf2129c83513e62754478414f80261c240d481c704a6053c06e80131a0231441ad855084a72aec5b7801304a6009c77c42538026094c65d83359a020d6c62842538e06094a0d4c48d0d760cd400987090352188c680818511c21b3441a89dd0656014c148831b1d4a128477a432b894a129c0cb83931c76251a0d4c0130d2a190c52581a90656009467380af066a35741db8377001231442c58b0b1976387417543778032189c0128db906ed0ede195802500261a543218d5d035201c46808c510b163aac6ea83b71975071e0e3801286ef004c65d8b2716f61b041f0432b80263be40e3c69517c6071c32041659c7625440b282068353004c34a81a9004e009460586410402071a0d4c377029e06a4195414f815e053c015432b86ee02bc31388830056004c34a8be303f20cb41958985001d0dde009870911c2144c1bb8a4d07cf237c1c988e887c313c41fd43778c460cd41bb8012876f0d1447588b3119225f444043778bde1a541bb81110226190c6ae829086ef17bc77c43358e22004a195c1f91a550bd62d68aa085e7139c170807102a620e213ac2750b990876100817083df042c086828c82cb16b43f3826b04da20143d4853314f61f1c0b2871d16020dda0d0c661185105961c687e704da09ac38e4013802623ca05ac19f138101661248312802723bc05a88e911d6004c05a80591562071427a81ef03421a04366883313a6059459641a191da004e47781a10026016405a88e911d6188c24686cd106628ec4e988350b5a087432f86f70cfe124c32086f1153e1f9c20d88df137629bc1c98a61113e0a0613a87d4843b144c64041a191de02d400988e9092621ec2d687170d9a20d432f81a10de21f9c35a88410c86106c10e87ad00560cd413b8563119e097c44f427791a2097c451420b91ee158c47d41a18a0e2102009c0b509ea004c0d0820b128a11244ac420b89ea02d402c862300260684249871f041627f43988e5c84172ac413b88ff1296192c3668aa1106a20cc40289f313a60e441058af7151e040c1958271104d09de1408277077a1b3441d8813153223b213bc27712450a0648082778d021bdc46c8e988417195c55082130dcd068624681a0841320144f983910415053e20d814e83a70ef45c541a191de18a400980b500b2188c0d081d311fe2504488894f114e1b3441a883b106627744f98a5713a61e4419486f70df608f41c78a7b103a1a3c22f845507c1074e31181d311fa1b344198a3b14de124c48f41d38c461b3441a883311be23844ee85ad0726298444c882704ea129a0d0c8f1016a23a447581d304de004c2d681ef15d606843668835106620f450189f313f2274c3fd86fb04122434466820b8f1635ca104c6fb13f227cc40285ad14e2195c4c5875a834307bc0e980130342082401580ef10a216b457586fb11c216b43668835100a27e45388657176a2322104c851041216b457586fb11922384366883513e627e42d041ef80b2188c46f41a1890a06820e9c0590352004c366883313a61bdc37d867f068a303c17a4013802623ba0d4c663156d06062b38569189635cc53d87870df1059641a883b1066201440b881313a62a4c54c8ccb047211740e983b702561d3c3c187c90eee2a0c0b281a9068e07bc327820b0b95004e2468012829f1b042274013829e02d455880590c4613d4009894113fa23f44a18947121e1b3441a883b106627cc40b881313a6) (ReplayFast.packedGroup 6 0x1c9417288e90a5202cc2ba86e51096211457787d713a632745d284a5071a00fc4e3889310f2017c0bb49c78eea23b24e0c70d11c2001c38981a105c61f34473872595621c944e088f10a521b944258aef0fae1294029828f02e6172a4e0c725130b02cc4784725926a25244a385ef0a52261454b46ed926a1bb44a346cb84d21c920d0c6cb0302001c68082011382389434b803701c60c5c0d08d0c812f0d5404b877e93831a640ff8e248f9b1c343e6497f8ce22c82443c18d04391f363658181000e221c309897f136a1f34006818d1362009c758832f01ba302c18981fb06d200cc2128e748f9b26d43e6899c936b00940ca89b0933b343401580dd0a6d1f3633887cc930b1a3c42a47cd8f9a17524bfc61305b208246804887800e184c32e8bcb0bad1f361ce8c348ee70b9408b42038c36080a08bcd0d1a1e0a340ca8071005502be3328c110bb602bc2eb400791c623ac47386cb03021f34003871311c223c444c870d0cfe170447985630d1a1a045f388ed0cba1dcc4c58b890c82190c4428037070a1f8408b8887193a12e401c87d30bc227141308826800f001c42b88e7152e22924bec165197a25f401b479584660812003c8e10f9a1f5c3cd8a3d156a001a0e7c97f1165001e47388990b820f9438688f30ac62fe453784b911be0ecc00388810f1a073c4328d7b1166097415f8089034a021c150834d1389073e5398a7f01022612003c8df11ce1704003886509d61c4c0e783851de9001e03f83e514e629fc04280810a4e22cc00387950b7229f21f2c3bf07c9262e3098c2e930b149c003497f84ba20aa295c52b028f051c2cd416582ca0394652497d81c61544680496f89d618946af41658d5a07fc0b284210c8d236620f86ab135634023e6c713113223c4471870d11e6238447486cb03020bbc47388eb0a521f3462e8a0f0c6a049c59287f891ab0ad46c382ba8f9b14a44068c5d141e2a5c11e87cd146d200e37d86f7068a19fc5c747cd941e158c557880d0b5a09744158827069a1fe440187cc917f187c59948b1923224fc4ae88c716e614a412e8d92914b1c34479488788422f32442c52913ba27cc5298c9c910718746e341c3832608240f481e50482070a43dc26517551a3e4ee89f30d1d1c0e3818d89006d21c671786e490b30b6c15c4839937e190a414c65d1cf51f16273848716c91b8e37087c481d70024075458f89261b8a230c13f0b1d0e2e230838a8f8b127c3e240eb9bae03aa056c6f3015920361e08a3e8b1f00c42c7480b834a20323f9c5b51c411f6670b80c08f9f14546ca41658d5a05923cec4b70e991e5e1378e7c8f0f00d46db4783898e33da1bdc37b19d11136114844c8f0329ec5f7871d0aca2bfa3bcc6650bad06060c088ee8eef16b464441a78d0a069c73747758ac62cb23b9c65d14951dbe01e81f08eb7322c477471f8cca175438f85d68eab0ecc664475190e222fa39bc1950bad0606389849303011b6622185d48d1f2b4436c43f583263bda104c18d1a15080e1718dc683031c6447888eb02aa06041fa868f04061c3447088e702aa14a46998208840719742ea85d71d3a06540c682028e6306344d7471f9d3a1bd673b89bf0c890fd646481550d1e0fd427582e50dbd0fd634783f505b21b8a1fac15503021c3434788e70dea19742ea85d707360fd237ac86511c623b445988f30b6a158c544468f919206040aa88e111ce14a4347865d0baa0e144f8468f8a52398c347412585ca0492360ce2f13a9196e53988648ba30b9c0924391876611d41fc41818e320602160c2c110c9060638688eb11ce23c41c8818111c214a432d4181857a0b6417188e1119223cc5bb852911d222cc44085ad12da06945a48b970f321e743cd89f30ff6215c62581808723239c47588f10722238429486c0872323ac24988f102aa1b7c1c886e30ba1082610488f28dc7126c24c8cf503fa2c2a1c8c4eb072223ca083c52911c101e6024810700f11b664cc828c8d831b0446445d19192174447046c191d216b4347c89904be189c478465b919208dc16e88e90b5a23c419d8627987e27522e8c8f311e223a445988e318ba293a1c8c8df072223a22e6c6c909450556009871302a9169615a8091006d02de05b887687c306f42b843bb8726241a105c22104460a42103ce7b06cd055647580130e1a23cc478848d00261c640aa41fd82d6003a0aac0130c26055438686d90d761ad424988e90c3e188410382370416126c24c8a4b0c86003c0fe88b11372024467a439191c2238c294868e840f233c46688cb11a2081c347420b8c3e0e4447d88f511ee082c45a8c5d10910e462d6862107c20e442d283bb10961e6c51e8627110e22e4162876e877718842d683e10b9a1f841dd45a58b5a174440743e19112247445d83bd0b490e462d686210cb6212c422884d15de28f455a89d30ff60e445a68627110e24240d18c1b182a0c941f0465b8c4217343f0880f077721541dd89cd0c4f158c53743bb98961e2c3728655077517362d685d087772d341dd887d149e221a1ddc5ad034617341dd87408ba327743f38265116e1e5c4c845cd8bc61a2c3a0418183022e820aac8eb11e2004c38c848d02a9082647686811b2d055600986130b9a187c24982090ba2240448388fd02aa189c1058d9c8ba32ac42e88949123e17bc71e8ae88ba3))) (q (q (ReplayFast.packedGroup 6 0xb5c43b4197891a1c241dc8105030223840e38835106627cc47581971272235c4548caf12a9065e2da88ad032e14a44ea423f8ace23220cbc8a3112e2342082c8ef0b0a238c38481050772004c27a8197047e1b341ac8ab10669094e4898e67122e243c366832b106908fe2c5858912fe26d421b899c832f065c0e3cc4f0da20af4381895e832f12342ab88e1020a0f741168835106620f44ee8a3b0ff612e425d88e715d614a464e85990b3610c4228847b023619b2082c58511c612342ab83b9020a0604366883314763922082c8ef18a6065c1ac82ef091a1c2413785850772004c2c585890aae071c12986d1057a08240828a2506220c640078d0d0a0a1224338839d082d04161ac8247047e35c471b89d90209094e41a8833107a280c4ee89f314761fec5858b050a52327457686e90dca10c46e841c78d9a20d441989f314760fc45858b051b7a071a0cbc585077212342ab83770302238438488f104a6238c0cb827b12a214a41de85b504ee2bf21bbc8ef093616143518377189e1b44418895e86ef0ddc24687090aae16141dc88e1002620d44198a3b161616142ab888516090dde477848d0e120ee455885570b0a0d6447086a309ea217424d8831189e20d441989f314760fc40e3832b132a0dda418c1af1061217642e895f032e27346b78950938320cc51d8a5e8a1b1b344fa81a8821b1c244a34105803a13b468d8157020a043418943b991de23b42c288e30a1a155c3668833147620d4116858b0b1212e425d83b300fe270445988c904ca022404387e70b5e16ec2de8abb11d21c8430189710772237a52fc4b911c514361ac850d14bd2c2e49b88fb14de2472581c6bf047e190a2a0c1b10a812c06511867693430d744d0442785b6005c4f3425784ae109a57fc01711f12bee2268dca8a7b18746f444379a1a14f2218c43708621662456c8db112e22b257ac9550b5e251a575c70911e12ba60ca8bda9473247451c8934942b067c50a4ad385ae0ad2568c94111fa28c448f41e984b2063c0f4485d92be21743684a33929e249c4828a3312a92b2e00e80bc8317062c2eb453d806e07ec29e4abf85c2371a129c2530d9926164c288e894f3254c4a2864b12b128060bf88aa938f0f1c1fc49c186ba3b6a381c5890b161c0a4d6c4e11401264e1ea8aba92af06c416e89079b0a2c7247bce01103d1aa635486468fff038c331c35b0cc51fb6386819c8f2b003401b83d50d622e0a376c2e50ffd1b660f781568d1f0d646d846638062120a2c3ca65006d08ce56586f6833b027c2ab8a8b0c0e1c4c2aa8d01001a299401b857f0b0e038c09f813d16b60c642a8819d16320c6c0f5816d02de19fc2fc83b307aa08cc686897f0cc623a44ab881512b908ce3318919125224fc4ae8233110a1f8425c46638dee21544f988f113821b9c3248bd68aab11b423885f289071e5418c4241848a09042fa4309848e092c2fa409f8e32027a157c929115e231c4c98878836b07e4331864282e334a40da409f9516181c04f8d0114ca05c40198ddb155d05c63768a8b0c0e3404532800d0e26027c1a281131c2a038c24987ed120e0ecc1ea89ad0aaa0abc1838d0d065a0c24241825b02e217c43624171863617d433f8171050623dc3ff8919125224fc463895d10f214a4042868f14f10abe004831702da0abc0138eb1160515564bf86d9031a15540888808935b0024171818515a1241e30385f30bf219fc0b5816f062e0c6c19789b111e623de37c885513e6270447847ed9a02027c70a87131516181c089849301c61bb4006834511620c5c0b6816f0bf217d41ea867f0fda08cc47386f910aa27cc4e388f08fdb0034303897f0d661fb2458cb6f160621b60138b6c8ddb34043898a8b013e0d1434982011702190c06e8649062e0c6c249834391e623c47658a66846722bc4ab89490b5e22c210cc46b08ce2a720fac1f5062d044e55d8a0d135a17d204fc4930e26126c5458607013e00cc01a869d155e290c2f983cf001e07f45c781ad036e05bc59d831901ba0c6c1d9860704322c4c3248a230aea044c48c893f120e25744a4852907263992089c8f11382212c3eb8a3d157e23840898053051e0b94119891d11762a1443642338a522094251839311ed044e37684a5094e0e4c0cb409f8e26126c54586071a020034532819d006e1a4c071823306260c640b6816f0bf20f5404f802702262c0a04fc3430ae22b44172809f02b60502568c8bf16152b061bf800e836b2fa4480419d8bea06d40b7819c957f247c4a48e3d09712aee2fc8d810be52ade23584670be52abe2fa846f0bf11b662888b03087e1b62545c719000d2a0e2ba8310889f16d431c4417882e113a53ec857147a11ce471847311650c266868309089a110c2884a67966a1bea10cc25b0432088c1884a5f94be0c62530c00d14cd297e24d81fb19fd291672388e2947f018413f49f193a62de447949e784ae06bc0f349d795722de24e8c6210e49271e44988e080b3016418b49c18dd21b9c13d864b1c75224e4768dbd11d11f8e4e888e08d731ae40f347cd85ca2912392c2e714891b264e98b788387186c17181c28aeb08a41a14269812a297a003c493000d06863648a7282ef1f8c5964007800e238a059c7d71056128c13482671941001e470870d13821f340038713034223ac4788ab111ce) (ReplayFast.packedGroup 6 0x16f462c870d17320144027804b040600cc01883d50e0606ec51382d90efe0fac14683450a0a0c6c32488f30df6215c42a8a3d13e612e437589268e7b233c466882511b51c0e38c87130b7a153c3868b990c0e17d43598bd70baa0e141f586bf189a0a0c08a814311c228ac2cd46ef8bea2abc34f8036861f0cbc18746e38c0e175434f869d107e26d41bc839b073a00dc2fc801d005606ec51382d903de1bbc24a86e28ddf024437746ff81220534377c07101791b8e247839b09dd1b76359883e8d7f1c6447346bd8bea1b1412081ba8d6318844ed46a390961fac424851909f613e4339c6e50dd210bc07a8dd08cdb02547384627832a00aa28dc16b1761051e28d81468bf712540fe828a8b7b2d14498893d0a2a245a2c9cc770b7619620eec78904c219640ebc5bd0fcd031e16f807509ca359c36f81d703ba0acc2c980c68b9b300c03a86ef13760e8425a45a18c1e255a2c9c4490db1164655b84248b1704f42c24589878e0e6c1fe45858b22004c2c945678d9a2562278c5150ab213c22b2c04f001d15860c281ab03c914364028d2913e616bc3d345058c061752278c835106620f44ee8a3b0ff6128c66c8599070a1d52242c03f01fe260222ac07705ca13946e780c687ff0a346878077044e00aa1f6cb79148e27521ecc11d02360a8a1ddc2e111050dfe48c83bb1291004e388801286ef181441f436191020b4443243598e1623c210fcaf111c106ce1bf83d480271c34249801282cb19cc36241558bfe17ca031c9cf0d99004e4778359002612340b2870900c61aac20f849902aa06cc24d8def08aa087c32486bf0d7a2d8c1ec83610da220d44f98e3311e10d8615e8b9d1b0633d210fc41f0d5600cc32383ed137e126c75883768367107c4d4821f10822fcc2fa415580260d6403183611979018e031848d0e120d6447083ff02aa23c40d988e687ff004c1ac806302ca1a942ff865d1072175a031c06302ca004c1ff8e1b0d2a1c121ffc35907fe11ee47588b3086f23a4464841784ca1dda1ffc48d0e120d64009816500c62cc43528037068a12646c8813111c2238c1ff8bd30bea0f540cf841711ce23c445988e9119214a413285fb0b8621943cc82a1057a0eb40d6806b167d105e19d895f0da220cc4bd82a111650ffe35286090c161aec1ea86431afe0fc60b781ba86ef1b7472f43598026236460b897d0025094e56b86d0832f0b0c0c841818c0a371a0bcc0d10605004e47780130d9903de47685b5047d004e6298aeb01ee004c0aa8835091a27cc1bb81a88027004c575869b02f236ac0db8d0082f3123428640f780261234384816500c613d46fa83570cfe1ad434d86a1006e1ffc0718359001a0c6418d88b1065e0f6c0b6816f057226c46b884f11562094c15e82d50da2006441a883b07fe27744f9881314661b8c70184a307262b42009c48d0e1203dc009817911da23840cb88eb11e216d447388b3119214a40c082650c921d6c2e68627075a0e141dcc1930bb90d66071835b062505e6459870901ee004c629835905de23ac47388f111da16d4294817912be0c1455f83ac82f31b443ad883504ba27744f986e90dca32140bc435991ce23c447688e915ba36f207bc48d0e120d6447088f10d9a20d407b85ff06ef221447343598e1223b462986cd106a2774419897b13e6018c34d8705068a0bbc47388f1116614a46de86e9094a1b9447480ff0ca236ac6e8819f0f2e38d219ac21b040909de49b85b504ed0cae0d886fe85730244569427791a23b6445d41c787261f520c8c25d191505962498063091a05945458db1049a123454586b1006200d468085f50c1a1e520c0c8f10b4222ca0b2c49311c623bc0b2848d0e12018c0c0815503222384351848511d623c447388c90d9a20d44ee81c7193a08b632e8d1c838f23b46bc88b28367221452e419182ca018c0c0870918a61a8c24288eb11e21b3441a81910a5223a446488b304ca170a0cbc0f70d9906464688935117616b476c418180c60d64351870482f319446e841759362064401540f7906a20cc4f981a915ea03da0b2c4b7045a00d40318db10d1e1ac41ae824d09322e1c47488e7119223bc45982650d9a20d44198a3b02ca0ecc25c8aa90aca15840438c5e82cb35fc75387e680c737243868062820b14a441a8833107a280c4ee8a3b0ff62bb425284b9097616642cd845104ed018e629810502ca16142468197030208b42ab86cd106a20cc5038a3b038e0a541ae81b30656239c47188eb113212e425d83c104be01fc4d082b9066a018c4b8875d138a2a1c55e817917a1018e3668833147612ec03f883513ba018c25c83c114de20f43fd883b0e66281c116811b01062fc4432885911021f7439187810e7a05d450542b9857a0ae45ce4335807233fa195c10502ca23220e3c48d0aae04140b2858503021b344198a3b045a23240e388e3116623ac25d8265010e02244e285b9104d071e24685570b0a04140b281c7030106ce1ae8585036636320e3c9c10d99065e47786cd0b0a238c082883314761ab42ab84b907662e0c68041058e1a161447183b90b0a123408281810aae1c240cb88e10d9a20d4419883d1406270451d87fb11d612ec47683c113ba08b42da87e711ce071c294859b15da129413bc11b014a2b620e3c04300fe08b446d80f704d60d744e282b50106)) (q (ReplayFast.packedGroup 6 0x277425184391812077438e40a79a3e28c2027c8a50dc2011c17182d9009e1bcc0d486bf020e029c47441078ac61d32053c04705b222cc379804705b2080c35f82e30dc206a405384e11a060b9415e81070c0e08cc3748af70636104442b879b11da1a4c2fa819f054e027c04b42a789c2011c6818607092217d42f883c703fa0a4403b82a711d9104637d86f716f223b41a2867f07cf2e3c61842339096213451e87fb10ca238c2088b3d1715080e02382e305b21b84379848b0351029e3038107008e0b6417186e10de606a4053848d0e3212441018a65001a1bcc2458bed176205bc1f3803307aa17cc33f821f063608ca1f3c16f06d22cec18c832f01d1080e303826f0e32011c17182d90dc21bcc0d482e5091a31f46da849881f3327c43740a7808e0b8c16c86e10de606a4246804705b2181c15e81070e32013c47381cb014e1b2442240a78de63b4445986930bea2de40cf88570f36080c46440478e321c3402388e7014e072c47940a789261c3438c8047088a239a023c0a711c203e40278107189a1c4c02388f10fae212c4718ed10c0e130c5e940f9808e238c0278107189a13541f384a2808f1c4c478870d11e61c6408380a7008e239c05185051096211442687d713a61fec5f58a97141e08f447086350b3603e425245058c0e013c08380a7008e1bb47688bd30766237c4748aad11c10a9e5e9869317022b045bf40478e32239c0278719020e1c3438980a7054e23c4137886511d222cc47988e1008e166c2958c471096215c37286e9174211ce32a8dd087130d9401b40478fea274c3fb89f30dd2283c18d834505162c742b8877f02d6011a153c295096e09bc47388f308e60a9c4728a3d0fda2bca053c71911ce3134267870d088a1c344798713189a352c26780a711c609bc1538a1a814f168438c88e7189a133c471826f009e1c640838c4d0e1a1c4c6a58801099e123424c8b9911e22194474888111e6237c47280110a0a2f242cd81470b1e1df43e18a3d0712331c03f8081014e0adc6728a1c8b1f1fac425885709f213ec5d086728a0b1fe43fa8a3d13a61bec1a2877f00fe331c472449991e6239c47288e317320a9e478886511660a9c5534107820e1234389871911ca239c1f5c51911e10aa648e89270a32246a083c1070e26181c51387190b7a0aa426c86ed093234040db8bb085531c6408382d90e26163c2de4047903e011c47b41078e32181c1f589db020e133c7188c38820f1c4c478871911ce0fac30389db0552139408342a991661c6438988e7055214143f685bc8a0b141447842a98e320fac38988e70fc6181c171870d135a006c43288f311c623242b18085149e215c3cd8a3d05522e2c0cf83b30d7217da2f8c5f30d6e10021f5c71907d61c4c2d4c8f111ce141628c8a1a89df00345d844459d6a23ca1f5c70d061f1c4c0d4c1a90d7e0c3c47888f30e3216f402786070f9a219447488b311022384472855d07d62f4c47685af1b7a3674344884b108a1a1c05989d3169e1d3a1f5c3b3079a237c00883930f810c3e24981a98e32239c18781a90fda013c3898719173209bc478886511d222cc47988e111ca1bb446f8393193a1f4c3eb89d30d450c3e0d487ed0e261c645cc826f01461afc47888b311e6239423982a7947a215c35141a98e32013c303871311e6238c473809f0ac6283c42b8855147a27cc25c83b317a622cc0d48af510f6236a10fc317062204dc653419d868a0c4404fcb151191025e5cb8ea1054d013e027818d17ae025c3598154812f0ecc38c804f031a2f5c338866f0c92181c10482e505b20af44d88a65001a1c343598dab033e05bc04b848b17e9025e04b807711e60a444048bed06362de42d48854812f17644d78ddd012e239c04f819d01aa2e64187834514fa1bea04fc8e10e7a2c5461b87990f3627cc42b8a911c9e2de204bc38512ba24fc48c8529043d013e303804f00161c642f88097144e0b644ab809f0b7e36ac61283d106f20f3c0dc84ef003a175401b86ff1445027e38c804f0d661b8a04bc04f012e0f44027809706f21f6c30385d50d6636ac0dd8031033e288c32485d90e261c341d985f10e321af462682bd05ca0a0c143884302b2111404f86bf11e2238454888b307d6212a222c54f088a0454064850511c5025e30381550dba025a35ec7190c0e013c35e85f109de1b6c386871300161f6c2ea801d0c92288c33886b300e21dcc6d581bb0062028405e8143093216f45cc88e70b361fdc3fa89f313a62de44ae887112311af61cd83c70fb6025a2f8c48f009d1416472856d09721f843d884fb093723c428f88e0888b257449988c7123224a443c851f16862a121f5c79b147a080c4318a85119d080e58a8b96812f31e40aa404f98b2181c0078203136a1c4c38c84910096013c1f58a23005617541d18445012e1af434e869f07aa35d204bca2705b213bc14686d9012e0d021f5c7190e26181c0078491093616f462c870d1732013c10183eb02aa17e433f869f03761dfc1a288f30dfa23c469988e087d71c643898607001e124424d85bd0a9e31643868b9900a2013c025820307d61bbc2f886d902b2045419786eb051e0b6428246d985ca1bb436c8aca8dd716f42a78b9902b2045414189eb09de290c0dc850591c223cc4788d3316f10fae1d987190e26181c00784910936) (ReplayFast.packedGroup 6 0x3ec2cd87e709f6046c0218a7b05f21d922b5c653165a332c2b58a9890df14945a94859863632523efc69f17f91dc61c98ccc8db31a7436c47518d3e28342fb472f8c122162385c51f007d075e13381d68d5b0b6c35646bb92ce3832356c09513d91a966b681b71c191a2e2bb8d3c8c3b029c48f404d809a04d4004404d809a04d400545fb94521a2c65545699b0a0aca26bc6cd13ea0ca2266c593146d131616c82b3137204ec6d9409d8276027224bc519092b15645678cda87bf0b7415343c993ee09ce0c68c308127160c0498272875314cc02f8a6c87171b4441a89f30a6226dc4f1435f93f23b1219ec569023e166a122c5691a5d07f661686e283bb0f7c25141cb97be0e2a0abc4b70ea104be006877081d309145814047808e0772037c6a50c81003e037800e81b3036400740d381a6003a06fc0df001d026604c800e80d301a400740e581ca003a028c051001d012e025800e8093012400740398072003a005c00b01d1002600480e8813b002404e40f79122270c48240ed8936239203dc48b092e383424a84c5056e0ad44d081fd06ae38745c9807b19e217ec03e833d0e12288203ec3c909ae132a03dce0d098a0adc0b782b51c3a01ec076835f092e0d5c0d581b70916072c03e871102ae03dc05e80c109ae007207bc8ed11de1ab447586d10b6a08fc41940ed985a1df203dc4c5056a0d7c24b801306ae0adc70689a11726387424a81fd0916009c07b828b067a04bc1e484cb09ae01ec07687090a9d0cf64d783a90d76176a07bc4c5056e383415a8e1d06ae125c24a81fd02de06ac0db810f051e0cf437084cd01ee23bc0e5c7df039503de4758b9d0d9e03dc41944cd90de1df2262ce0d092e004c04d84c506ae35c40b78dcd167513162628e0d091602546bb809509162194470889900260b3c30e870b0999187600988e511ce1cbc70f44c5898a383424580951aee23bc3f881ca83c7061c0f081e30c3a006a437c66511e1219e039854914a1203e00b8968901724c449e8559124d1dee0298cb08ee7147c55247518ea22e1425d8a6f010a219a381c86511020b14459457989462382268c56d11c5124669088e0846708cc49f40db81b6003a036c20900da0a32163c39b138d04be2688a54820b20cc08289d30b250056163883b10660054409897b1476202c54680890d8e15e46028b510e9d03ee07d81030b3500fe4ee803f0949028600e877305ca1394566812f0922122c050425580ea3aaa0e8c4e50dbd073628c8702834b06943bd8799101e21540e68c990346074412a485d9572263a19cc3390519044e09f811290b30f3454d8e0c90871234545483f80ea31c23c6c4e10f1920e649b8bf7127d1ac626786b08eab1a7c2fb46a98d5222ca173c4e505ce328a360c2e312c50f461e885f28cdb09340e041cb8396383416f866d04d20072336c4d90916125c16f866c83971c64386848b00f6383424988e711c21c4c47988f103961c4c44c85bd11ca196c389854f0b7a1f4c4ee87d70ea61fdc42584f909f6166c4ea8e330dd2101406481430c920c6c6888115062e224c0b6861313611ab643288990596220232dc65b11c1133647088651132133447246ab8d561ab401b46a98582226230dc61b0e4a070c171875486e723c436088e0849309241b981b30d5120c64668909116e399c544481b8c2a25fa400c5b90fce059c2f34731801a1cc23ffc25b0d891f8e03882d7051901b6036800e8cf719ec39b47dd87d238aa208c07f082111c62388584897f158c03f84be8fb719745dd47c388da04f401b47c18362182c48347b985aa1e9e6c28e088f2b0b6c6fb478d8c3e1b7a34ccaaf0bf22ec47418a608bdb003400481fd0bda175a34bc6970d3200da3c0c131025e0aea32cc0850cb1163e019858e8efb190c235864487a71a9c1e944438c86191c22184228eef0d4c656477389ca0b9403a80c28eb700cc01a83668eab2c8c00d4369862e0c4409b83688e7b238c44c88b3131a2192399c25d03411c0e2ae8ac88dfb286469043e185b2344c018813b07c11bbe10083168d1b1a341a486f88ddb14646358b368a7b1244247800f074a14f21ccc3c707320fe2375c12f0b551b8e2eb85d5032a0e9c015450580de061428246dd8362182c108469f8d3e1a7401b46d987962df2364c8cf04ca22e235ec2d70f751ae62c984768d6f277c5bc444589ce005c22246a382d606ea32cccc3137a331a31ac053196223822f8c8f30a83004c472436b8e420dac253435d86ba0d7c2a080368bd318bc27c45938dee08f437d44b1961e12c46f140ed81da056408a458f806a0da2295c2d905191416247800e88bb2ec41c085f8886314c432886e4854b10c4251429f80220c720e8ca290d1611742f44015906625ec0d282c71076204c2f286c7054a0a8409385b70bd21e3451d8733053e021404389c50e3a00540e8449989fe10bc3724445890e188c2004411998e15b45df430f80e6054c05f404785c6011a153c6210dbd09ce26883cd099508ce48c852912b9080e67e86f683bb011c16c830e835331e42df41078032100a032c6d3133e34a201fc9f313ba32cc37284a3042e03fc21c8a7b0e56008c3ac87b9103606a401f806504e6041c2c987e6807f000c01f85c3072d06a64ee84a308721ec41c983870cb2041c032803f007a1f9c3178df0820f))))) (q (q (q (ReplayFast.packedGroup 6 0x162c2c281330189220e28989e28187188c06143918fae28f41c8482d8d8230c23e4c20918611ee624586188f6b00d401885848f67015c67247599cde392a05fc151011a02fa28dc51b0bad0b16162898e8c330e9454045cd840230c2207c759081d040608084e10b9902e61d287fd0c322a0425a853d017112c62588c308f4300d435087fe8f3f01d416b8df91861191e35386468ed300d4018899281f324b407c88bc8eb31f244b847579862122c0db845c8e8f01d41708193051d1cae2778c308d970e9c36540b9817200620e1c727038513be0d684ee8bdb1acc2f64165804a059411089b08e530ecc0aa47278c2e0b546e346f59bca30c2039c07302291b8e27184b48d9719c42ee417b82f60c9c4d946bb92b22a3c4a2467b8ca6194453d4673927624947208559002624ba1c8c7fb07210d3e4728aa7147a23ac473834f0c61115e28c88eb069e2262042c085198228f4318434f84ba2edc64f834f0fc216b44f987b105f90d3e4f287e710560d3c3f087f710aa327c22b466596822442318c7eb1096215c27d84f9109219ca2ecc89f114234fc44d45c5844e34222dbc8e70be2238a2c0c61314461b8a220c9451a52254a1d6cd110882201a04ec2b7013a0aca00ac3bd075a0054369447d9be600aa22bc59315da300221dc6c919310ede2c08583006d0d1e05d8b3686431a7c6fe431f8c220f3435d426985b609a217ec519166e1ba427c84fb042e10bc07a8cf884cf099c365429b86da1ed43e483970c96103a128ca3b0976021c4e989fb0df6164c14d8c6484931d6c1b3825104910b4e0d887b8859b16b40cb42cb945a238a06ac20103f2037c06a8419005509fe0188033115a0da210ac5d906f226ba107c9f30f6213e42028b370c9201ba0f8c531174505e6706816b0bad036606c802a82c7359c0c28c308203007422a40ed85b2342a068c60311261acc57040bd81762b1a057c65d110502b63bc80ad0cf619942ea86f511fa10fc74e8b0f0f5902b6057847c80cf0c6c0c14055870a12d2000c5c511e627cc02a81c5015a000202ac7b313e60c843748a0704de2e7402a8066800327cc19086e9038a00042928c54815b0ca40004067863e000612f800113e60c843748d630876058a02ac00113e6358c10a83210dd210ec50383b7059a0c7c0338cf8805b02f406084e700390006503825f064209fc57c87a513e6358c374843b020200042e080550e5633e43b587590f660b3c3f3863105fa0c0c091803d005a0342033c9f31ac60dcc3d2825f0fce02b4318882c80ab281c12f832104fe27cc37481011ac62be42e283730f4a083c6108303024600f402a851f147e03443b487a100ce256c1a3817880cf281c12f832104fe27cc37481010f4a358c1078303007a308409180550a3e03443b3865315f217141378b9d00ce127c37088f301da23b424986dd183e238c40688ea80cf0b0c4594055940e097c19087a500022be415e826f00aa0b0c5ce88b308ae238202aca0704be0c8413f87a513e6358c1078303007a3084374810115f217141b9895b122a0d1c02a80670eae1e7c0bcc0ad05a501564f9800106e6097c3d28c210b8a256c1a388c3140e0c8457c82bd0596115c4474001940e097c190827f13e61ba40808d6308762be41b987e700020b3c02a894518ee3062000c25f0fce27cc6b180bb0c52281c190827f0dd2040421d8af90b8a0dcc3d2826f000225144a48cf91d9a083c6108b9d0dba0c0c4a0803d0b7216dc39387290ed61d643c28179005b32cc033400193e60c8437481011ac610ec3d2825f0f221e2439587470ed61d643c2800103e2147c01644579862061c22b8e3e805b27cc1948d630f4a097c02d87e701a2048c016417986920d2c0b48178805b20b4517802d02d1058e0b187e68f670dcc47745c58e2216a600989f306421b842d4892b07d61ba22d4c9f30642272c4734163842a38440b141138aaa044a22bc1eb02de2b9c17e43738e320dca016c02d01a10dce4f986e106421ba42d489f30dc209bc177871906e5058e2e281628857149453b436f86de13e425c842b175a115c1cb87b3078924c66b68cb90f7524a62d08a8a923716cc13588268b4b3a142d24807801a231a2b5c6510ad5134626886f68f53195440387a8874719741d144d189a223923f4c9bf006a0dea1d1c5d70baa1fa41d1839b118d0e4625183850b320e4425c4907870a15e247ec7790cca1bd42ea837b07460e6c01a89bf118d23de5948c309163123c6188201118e1df445848d9986208044c386ee918f190c322846b084522c643688ac843f0c4410f8369049a17d2456ce15062122a612e8bb68107020c0408972914b128c1c288909127224c6d4468f806a00c42c2868e86bb0d747044893874a35ac618483f85be07421f5c3eb11c9115617284e508aa20fa429c39310a5224630085d491071a4c321476f864e30f441145f18ab2158c2f8400180ce00043b7487b8612368c36248798ab22d2c66048718a3227ba33cc0290cf235f23e2c2511d851d965e086988c3b33846188d110402086470a80371c462c622f7c5190dda18cc6c94561956225042f788fd1292187449a40c3802e158424384e70f8a100c1bc806b011e030a2f1c5e70476178a14cc2d717a9046e14c87e681f7156428c8835106620f44f98a3b0ff61ba410b87b10976) (q (ReplayFast.packedGroup 6 0x49447240a78e1a23cc38c802111c2029c26788e30b6e139443288df11d6239c1378cdb092e115c520880d0fc228f40a2837310ae1332053c70d0246220446f88eb0e32239c37088f3024a23941f5855d014e18a408f88e319b6125c52087e10fca28f408e89f30f62204c3fc88710dd20bf40d18476814f1c6447388eb0042238447685b50d02029c3a641258042314a091c02111c2286c01088e10e32188438683df116623cc6b0886511ce09bc2ae84570e99047e01081198916238207cc201165221b440340cf80422382062cab7036502ce0a880910189008638c8020810b06fc0e0866d049e2e3a023c0f9123d00f61348e0c80431c3401040398df61bdc1a2867f1b4a2e3c32e898b0c8625ac02881ff0aca2352010c021093e00e44728a8b0fda011c4648929046d00e647388f30a52157401c82ef007a274c3a986fb0dee164c5a684f909f6116c06682fb12e2209c31983751b3216e4390403d8042239c29487d3108a1ba401e89d48073239c479855d00420a5429480610fa62114374831b010a00e444c408591ce14a447988450dca127c37482170fea1f4c2ae80211c3e196c5aa82df117e237c1c7803f0b36215408f8ba880c3274c3a986fb00c21bda03cc55d13a61d4c37d85931ad213ec0918a3680c3164c27c84fb0246116c51b405b8dd2216427d403d863600e64cc852a8043127c473802111ca1fb44648a8b11e614a4023823707da27547768b770b6e212c4228d4d13a21e3c3d186a903962262010c02110ae1f5c42a805b11ce14a425186130a5227cc529402191ce23cc2ae805b0a52018401084a3070a262c621402191ce008402d806111e6157424f85290c021bdc33f85bf0bea0ecc10a816b00721924452403991e615742c986f70df614a459b86ed104a212c422845b0ea613ec09189710ece00e442484a5007a03cc06740398cfe177c479855d093e22d445c83d10946366401c8387008e18cc390879311290186479855d0a521f4c3eb875310961b94374821709f603d427c842f0df61bdc2c9812308b61d0202dc8e711e6127c010807911ca1fb404f805b0df616dc1f9852900c221143d1884b0f1e232454588b30c0e011c77682371132072c39282c080f3016c47985290aba23a446f89910fa627743eb87530fee212c27d859b0dca1ba408c82170d71016e294885513e6018402d88e480c3127c3748a8b0fda011c776405b8a5223cc42a89f31da218a437486e5042e1ec442b87d70aba13e427d842f01ea33e44c888de8043239c479849f00b62a2c472855d016601840108b7511c623ac62e88e880430184473805b11e6127c54588e50aba0f7429488c900f2212c422884d13a61d4c3fd86f70df6164c47484f909f623ac22d81230b5a25c44158767008a033c01080f108a6167203cc061010a016c24f8a8b11ca32cc03c88f311d223ac0d0889905ca22fa03cc49f00b62a2c47288e711e632cc18d80610a523b44059855d02b629f444c86fb10060d140ce831303f201e43d740618166239c042805b0c3e23cc24f8a8b11ca1574294812500c222640d28a7d16f21bdc37d8c430cfe0d144c5865d0e6e2c7c5c681ff04b5069624f861f11e62a2c472855d0fe206941c888e2834b2de437d8c4310060d144c587db07360a0c0288312824b187c479849f151623942ae852909d604944718391039d02ce473808500b6187c479849f151623942ae80b30b8206943e681a9039f0e8c62141a98aba21544f987b1116623ac44c88a905f9069645980b3010a239c02d806111e6127c54588e50aba06944648b79013e23ac132885710ca22043cd82c4834b157429482ef034a21544f986e51966215c3eb82dd094610e46e841a59886200c70640b391d2016c47588e7010a016c0d288f3093e2a2c472855d0a5216b40d4826f11662194440863112da1f5c0f884a50166017c3a141a98b5a239c1a78898834b187c479849f151623943e688eb11d216b444c81a11966073c42541a18b5a0c9c459888104ba0afc0bf87e70349016e306808511ce23cc24f852900b6011c0d085b711c60fb444287ed1a661f8447286f716722d1a0d0c60d079a1d240d485ed0bf1016e30688e711e6016c1e6849312ee2f4c472867f0176073202dc60d07ba239c2db85df11e6127c294804711c623a41f687ed11ca080c5a383b317a602ec76886ed11321bf4425805b0fde2e9a042c085034225bc0ad41a1863e239c04281a111d223ac2d689d1069f14a443287331165021624f80851516011c44c40859132239c47988e50aba25bc312852913b6135443288b3010a238a0d0c5d100c2239c479849f0a5221944598899008e2a2c30d85b7069e238a030c5c111ce23cc24f852902b6124c472855d10ca196c45980610fa61f5c12e86fd13a61d4c42581a10dee18ac17e415b84de239c29485b70e79042e085815a84071f8451e89dd10ae128c252838d04050e4642b839110b50b7642a87b110ae1f5c29084a501e613ea0f3c1ab0439079648b85bd1321066e16e84b7013a079c0f2819b137215c41a284be88a7114c59540b989c202e21f8c24707e124be0b581bc925b0fdc25a492b8212013247ec74b0cf522f647d8a39126d228666d874c81d7152c587853f066603ac0fa43cb879611fc200489b825a04d406241e783ca08840f348939722) (ReplayFast.packedGroup 6 0x23cc027884311ca15744b782e511e20a9c01084d909ca2a7a050c719018e116a02ec2e5009e1c6400484930142210c02e8101039a12743358ca907c2081c2b8405d91e2017406740a185ca1c4c4788021117e028447041cd80e20ce2078c00110a9017641f84e50e32002422a807504aa00742958dc31259011e00488c9116609946798bb917c2238a01cc0010f31002602e88f10012124c02388eb11da1c642db8039116603c412e8707176e23ca02ec0f1008e0172078c7190e2623c401088e1091a239c44c804711d60024476849311c61c4c47885b705de23941f581cd11be336c24a87e113e61ec46ff84fb0ca203c453141cd8e2623c401088e111ce011c475800911da124c386861f09c223cc3c68681039a340c30c80ba82af05b419a413784ce1d0a096c0770b01011e023804f025a192409b845b0c0200e40688891073e122c28d86990ed206ea09bc12d001202ec61c412d88b6286c38688f30e32239c01c88b3009e1c4c47881cd0aba002444c88ed04ba17ba027c713009e23c2023c45b008e3414267860f135a1caa023c45b09161c6422d848d08b60b9c01c88b30e2623c400488e5025a02ec24b884b147a011c451889f193e217a023c0391166116c173871311e2002447280bb092e04dc0cf884b147a16dc30788e30bf20ecc02384c0826f002401c88b311e2239405d849710961aa444c879b1aa6011e0238ebb123904b622d860f07bd011e12e8a3d11ca011c4718c9f105616bc439411f804230e2004c71311e2008400488e081f3116447040a78aba239a004c0f9023e19fc245848d11ca30c459485510212032409680090e0e19ac4798bed1a2213442028c1d10a9002607c8c31091a029c07c8c31165215440848b5901f230c4594832d025a122c2db848d11ca154408480090066032424780391a220bf420285010fd628f409b84e109ca12b436d86d707aa1b041478d410bf2055c471413781f230c42a8848d1a222ca4084800900660dec1d6811f096a0a1435a86de825b03e46188551091a2ca40848009025a0eb41b984dd0e2a16ac0538d0d088e10f468840a78aa22ca408480a6823f0f9c07cc11f061a12342478137007203e4221870d0b1d047e246811f186208043778343100e1c4c436434398621bbc4c486490636122c1a283f90e1a0d0a1ffca6711e50fe6618848d0402003401c870f0b1e1acc22143ad840211341d643db80ba226208fc48d11ca1c4c478848f068a00e4618848b0b9a1bbc18d8d0d065e236433f89a501f200cc098835b11e61be442b8855156a27cc3d8811f075a344417e8405087e10f41ff85b709f2146402783db117a138430f83f887ff13742d5411f943e23c207cc6ab194d00e622d848d0071029e2ba80f880731c3401c406182de0b0459d4039987200e438c846b08b60bbc053848b11ca16dc05d88f3052a125c42289d30dee018441c40a78dc2116c05388b108b61c644728649092e21144e9848b08b623cc2db811e814f116c16c80a70cc20b1668683fe814f116c2e6877d1c2a0b143bf40398e3211ac22d80a70072239a053c6130ffa13846f687b88073116c309846b0072133c51380a7113100e622d861300720b643e4403988d623cc472855d014e229c01c89bd0bb111ae23b88e511e61c642358497108a0a5417784930b6e239c030c51900c1125e59b88e68927122c22d447788b61804238c0d10ead11ae22d86490c3a02ea22dc71308ad116628a88e688af033c47844359a0e1914321836908d622b206ccb8f163e197417e80d90c8101f635e8e1d012a163403e442d8b8e1f52203c5e30d22285a1f6c0751d010f8e378831103f22c3a1efc0d10e550f4e5b483d287a308e40cb8a36879b08e451b434d869a34d201dc03b0e410e8e2968651158d0e463298323108d0dd670682010ef90a8e40c8df503fe2e4a0f6c1ed054503ae2a680ea86e72ca42a88139069f0424004433d856e1d345f68d18864f04e43314127824e04ac25d42fd9a1a0e9c37a42df8e961cec18e42dd9a6e30c2162c8ad058324ac18c42bf962e231a158c25d190503f609580fc81b30c4c06ac1ff03f2035401b84150f0e0362151c6390c7616ec21684590e7d09a60008e7e848b14a46a742158b5a17ec1af420381fe32320e7c92b0621072e00089e0828b0d5c35084710b1604e40a241c181120a8c0958c72837f1b4441989fb07161d020d9c6fb055d06a634f8daa834b0ac46c241a38d261b120d0c13d0dd502ae05588fc833b20d43d889f30a322cdc2f480fa82ff17d40d68c30824b148c092415b8ff2212c42b8aed0b321b943748ba1086a37420a2c4611a720aea092c7eb10961262091c0af0d2621ea083c615074a136c243853d020d0476203851d09f102e641e87fb1066274c19e40799006310a02ec02111c21d3401088e10dc21c64053870d0f1a0af447588f30c3e13841ee88e7096e17c408e80b907be0b7c6f6888110ca186447485ad02fe01e442b885510b62bbc3c78ab513e61fec60d805d03462f0c4d38aa280f30a542f888eb1452164c37d8a37091a23941f5824500f21fd205cc7190042238405384e10e1a23ac47988e70be2047446488b304ba02e4620811f900630c205cc4b700422384475885513e620bc47480b907c619da08ec8f304de0bbc11b837307be21545bc40a7814e))) (q (q (ReplayFast.packedGroup 6 0xe3417b82f905e21e9418040a1857a22cc0508865059e0b446a7889911020c6c77b8505051902866a7831b17aa3bb202fc62315fd013e311801709ce23e2026c007060a23ba01fc711009e02840518709009a1a5432e8d590012017c3208405002623940628357060e258461885bd0da220d43d884f9101600fc48540c5800e013c050804d0d2a19746ac864101aa017c0628c2f0bb6185430b801d062a0c4c141832f051231c406c84ec818b1a5432e864100260dec2348e04816b16dc27c40a18d2a19740278d5918621a5432e8641009e1c240268d5901aa07fc009854f01421c141ad8307006e056420e84150096045415f40a18e12004c2de80090d2a1974320840511ca155c27c8a590fd5013e34a865d0c820134009804f0c2a175c3f48c2e809f1a5432e864100be013c00484050e1216dc00988e50d9a20d441987b1147613e400988e505522c1428c893714de23ea02fc65d0d2a017c030cd591c19017e34a805f0e0a20a432e8641009a26fc2eb85db0c2a122c74e405f8cba1a5438480090c82004c47286290aae16341bd805f0c2a30ba02fc4050d9a20d441e89f30f621fec47885c100a2353c37284fd11ce085c07a859911be11e467c40518a32239a027c1550bfe0312026c65d1d8d011605d8496804b0d5c00980250062011415d89a1048e0c440508318804b001c1ab805f06260c6c0128013009a02d402781eb00c203b40788959128a29e444780510dce19fc4258df515de2e4c2208d8d140103c60098357004a01340308d7100be0c4c18d82bd01da0cfa02fc01306ae009402680611ae20af405a816d00fe04d417f86a11bea155c5c9849d00121b3c39c874c809f017c0278a1080bf0d5c6aa82db0f0637d433f82bd002602d40f580ed06360cfc028c00712b2254c40a8944809f0d5c6aa82db0f0637d40098061016a05b409a86a105fd0136241804d039d0096012835701da0ad416a82bb035601440ec81db0e22013c2308b93028a03c42c24051978a2d5c541404f8e220d5c15a82bb03620af4076801311ca37d402780bb092e212c50186d10011013e4a3804f129d00960038357056a0af415d819f01da004c4728025037a2ac40b78b3b00be0c6418d81390e2237d433f805112a6253435d88111095014655886cf106a20ec4f988130bca253c1a38936804b0d5c0098b1909060144012820506220424080402586ae2c6400980250203002c193869b1be903b61ab8045057603b459d88191422091c5ab81570bb60df402840f188ca1b12076c357008a0aec076816f048e0c2c24140a182120282076c3570632042402282bb11e2288c07680f102022e4c65d8178820301144d08e0c81e31c441ab82bb020203c412787b51be904061ab83190576004c0b5805f027232ec2eb40f1837a1a6c0aa8df508da118401b40ed8212288c38880c906360d5c15a82bb03b606ac0ea85dd070a3834618801311ca2d14374884b108a1f5c3a984a3121613ea022c357002601141608310808b01141ab8013009a092c6fa8711098e1ed2067c37d0bb501362418205004a0132022c357002602d40fd8044816b388c02f404583d61c4405a8df5008a026c3508036808b23c405a8df500260d5c0308d71057a057403f80450da220d441989f3102e28ec07682a9019d03b633f807f0026239425d8cc11272033c27b863f0b6a1a6c49b40cf8dd20c6c50886a1026a00da022c007002623944a98925172a19cc49d84bb0fc228f43d88dff09f613e4329862f0fce2bb40228a68816b001c009835700c235c415e807f0aae2e4c47786d1106628ec4cd40a18016014202fc311069e0c6202ec0070acd013e003867f12b20ad415d82bd0169011e0ff835304ad008625184a500be31b2004c8ef000f1c3400488c9000e1c6411b871311e20084470804f0b4223cc38988f10916011a027c71311e2001c1ed4047800e1c6400488c90b6e22640788b74800f001c17288bf0201001e02380070e261ac422b4047800e047c00d805d009e1c34479819b1886215c51e8ab50c42070c0ad88e2800f1c34027805d023e1c4c478849311e61c640508047001216dc621885510ae2ad447681cd11d61a0406780070eb2222c0cf8561137215c4262812d01da337c3ad852b0b16370c51084250a210736309888b1cb9047e02788eb03a2239408f81cc83a30174027871900122324009800711e626b43c682bd05b222cc04f826511da1a0458d8b66839b073447084e103a1073627a805d009e1c6400481cd05c626b45918869121620c20e6c4f5009e1c340e6405d88b60404270805d03a3187c513405d809e040402e89ad09161c34023c7190b6e011a0e6c009013e23cc46488b304ca1c0c35f88e50aba23ac5bc885d11010406389810083371c642db410189261c34080415b80361afc475886511be23a40e983bd116628540cd410191e21c642db804f11e609bc35f88eb1086239428c88e311be336c51e815a819f1afc472804f11d6215c51e80c791c6336c46f404791e6002404f8703008d02864798009009e1c6415e82e305b2124c04f85b7008f275c023405d8e320174050845500ea1c1c063882d0039031e03a84e505ca074438c845500120fdc5ea828f1b8612d2050c05d0e0e115a02ec00911e6013c35f805d108623942ae80a116f2215c51e87130d7e) (ReplayFast.packedGroup 6 0x18145af40cb8bfe1d5a02cc0e50631015618b805902ad011e05d8e190176043405d8ab10a82051c65a870912aa009449e8047122e14542a080bb127a156401288db12aa193c32686cd149a20d41c680ca808f150414c825500ea08940b98dc1008e38e4271805481971ec43f384fb04d6032a0a3c0bb028e1c2443b4147828e1c2449e41478d9a20f43fd8833147620ec40988350a82330466c8081037219343278cb50ab2051c53d8cdb07820efc5e78aa30d0a1c740b38d4883731c244aa41338d5e04ca07bc709007e226407b87011c3a19244c2813382aa118c1bb85ff136a1e8207bc0f709920ed46d88e0f006d03de44c803f0c921504156819f037206dc34d87110e0a03dc5eb898481ef155c7048173056203dc2f9855507661f0c01b82b5027204cc15e8287050630c41c0828f05520f5408a80bb1036189a07bc5ff0c1202ec07b42b185ae16942aa85ff130903de07b8876855b23c40bc80ba8553249c63480d8811711441e287bf0ebe022c60684fa838716d434189c8820f041c0e18b00849b348c3664087810e1c820cec835033a19446ff41a9941a06a20a2c6090ad104a60db8568822335b412686bc80d322640038b9d059e2194088805b000e2e7403488eb11320b3c43284b70252237c311801709ce121c47c871111e62194222846708de0512153c153041e16aa0a2c86509ce0a9c366883b1066204c51d8a99097a23b403f880f02a62dfa094c05b000e2e7403488eb11320b3c43282a7028a165c366883b1066295c40989d314761c444798a6f15be05240948d1505bd0a9e1d9803d088a2912091c5ff024504162b18104834b0ab40d242a385ae1bfa14dc4f50b29002e27a800a851f13d42a7428989ea108a072c0e511c9036e06d88e4850b140c47242718a8a2392134c50b11c9035e06b88e481bb037447240e381c62392133c50f11c9095e28388e4849f14fc472424b8a862392123c57f11c909162bd88e4841f14ec47242078a7223920ffc41f11c907ee20988e483d7108447241e588362392023c04701b1028605080d883b70b0c15841238cba048a0ecc4f503c903de07b80d883ab10e414d41d385ae24c2061c2d701850746245872a839f18241e541cd8c220d720e1c4e310cd06f630182c6835f180c2c4419b89be0c3a0c8c515132105e634d8daa82eb19a439b414d807e23ca059c3790fb9017e00b84e70166017a034c2bd000e2e7402d889900d223cc0a686cd1066274c37c834516390536003867f19b901a60d88d7111921b3441a800106b1017e0d8801700d1016e0038b9d1132016c47581b1059e219466e86ad0d361a7c47185b711e61e5402f814d11e1044601e88e280b7226402d88df059e21945ce8007007a044209ac51111c9044636688331476238c2db8a6e80b72e743118b9d000e22641678865007a044402d8899173a001c09a81ab08fe0b3c432803d11c6005c2db86cd057a00cc61d84e311c220d441989dd147612e41d983fd070a128c07c814280b704d45ce8007035e00dc5ce8007026a06ac44c82cf10ca00f42db88e311ce017c47886cd106a000402d83551191016e47889f30f6200044648d0111ca0fac02d414d868a0d5413488c882873404472413591320b3c43282bd000e2e7415b803d022301fc4bc85b7133501a630889e70711017e5ce8007057a0b3c432809100be27b4475405f8e12177c00382cf10ca024425b85b711ce00c45ce82bd11e615f446f805f09c6238403488e90b5a1b345628835106623945d789d311921dd40bc88ec80d3127c428861711ce12dc3ba88ed0ef2061c0348b5d0cfe340467588e480d3185c3bc8187185e19bc0488175029a01a438f81350fb20ccc08886f080d30e6c0348b3e80bf188c21380170e2e239c01e88e3112616dc3668833107a28ec3fd805f08ea11fc2cf803702860244224889b0281017e00b862300be100401983b315aa30ea0bcc65f149600dc1aa82b4800f001c73e415b800e3b5a0acc007158505160038c56826b001c276412d800e0baa08fc00705d9042600382e88203001c46140f1800e1c6a06cc00712b103560038924818b001c27940b5800e2452037c007115501860038874808f1424023401393e6004c4728eed139623442d488a2808f24f4493897919b100fe003870911de00fc00988e500de02d447488f107d6018413780d511d616b406c804711c632243668d4f04e2031417a40478d2a37d41518b930636011c5ce8a7681b3001c2d688b30f2e064206ac00700c21c44037869501aa155c2db8df5166222cc3cb8345182e09741e940d5802602d41f588f111ca1b34107883480c302d4388803f11d201bc34a801311e20fac41b801311ca0bbc47883eb01aa192403040d58b6e353c3668835140637fc5768472818b195407d40b58e22239a050c94f118a105c4a3406f807e1c4400988e711d223c446483eb0d9a01bc41a883311c2277448d8a4d048a12940f885c3071a0c8c242406f807e1c4405088eb0d9a23c4009871111ce0fac472883513e61ec459b864900de101400988e5091602d2050c01311ce0fac47888e9086e16b446488e7002623943798629018a238405086cf14ee2b1c41a883b10660c9419186550f621f9c409891b14f609b417c881d0e3a13fc1b88409080d03162d686cd149a09146448835072a)) (q (ReplayFast.packedGroup 6 0x1c5c46482370c2e2c240a1405b8cbe02b430a884103ca3a743d68ae900b5001e00380088077029432f82c3014a197c16380ea800f001c47480a502162324479871711ce007c0a388eb0d9a20cc4e985ad1076204c2fd883d0ff620d4470829502fa05dc01d417d8e2e23cc52d817798b616da0a3c65f0d261b74320823703ca095c3d6410b8cbe0b1c16180eb86660b6202dc2710055001e479800701d623a44598899059a23aa003c71701d6016c36880a50c52177c085809f18b6001a085c0a50cbe1a4c6ac814281d70294075847b0cbe0b1c1988d5b062e09c41258b1681d7029432f87170d260afc63781eb0c8607944dd87ad04e20a14134814705ca07dc10d81f306c60a4401b806b1dbe042c0a040a5814a0022065c5270549029647980cb014a19bc38b801f11c208bc28a86cd106a20cc4ee89d3094606e418040cb91da032c2da80eb014a23ac3378717184e2b6c08e8173070a016c368883513ba281c25185130de20c6c4118898819723cc62d80a502ee032c38b85b70469032e3378717184e047402d86d11066032c11f416d8cfe1ca2065cadb0bfe050c0db818b02da2a6c2fa82871622032a0bbc8f30e2e05f462d817683231b4477e883a82ef16dc45988e311d6310c0bb885710aa1f9c14b8a0482fb03ac052817d1166065c44c417d8cde2b6c1c2837718b61c5c17e86d11066274c2db8b791106356a08ec18d0285029600480a511e5029e2d7864f02f9029617f80a5014e1c5c00f8835106620f44ee87b113a61fec2c988e111ce23b447480f9023a06442cc80b908a5029617f824f052a23a447685af0e2e239c00f88e1014e20d4419883d13a61fec37d86f70d0e00ee53589d30b2628ec4ee868b17f212e43f38ba512e228dc136826b00761d741b58453014a167a127c8e9014e0bfc459871711ce20cc4e98b4f04a229aa0bec17d0b95029e38b80a718b61c5c2db422f8e2e239a086ccdd036219fc20882ba800f0cec003883313a625ec1f989ff11c6043445941c7922616bc487412b82560f320e0c6f90d160f4201dca3b045e12ec0e3891b0075063e21d80898aee022463941478cd60b8a086c1c116a22082075c8e1003f0024384801e8197388c15d401f831e1c5c47980cb061a1c5c0c7889911e6032c464801f11ce016c18286d11066274c51d80eb0aba2de437b867f0656228447540eb8196232438b88f3031e226402d86d1106a281c00f825f060a093c33786170de20c6c5e3827881971c5c18280cb11d619bc47388f3031e016c366883313a6286c17a89e9165e19fc1a288ed171e0f8c19983a7028e2d72065c3050bfe19bc0ab8c2718f603440c780cb06661bc458780eb021a088410d8e0d177a09fc589858f0ea10c1e63189aa860b1c244798305060e0f740c7871700120c365f68c3100b61d3418686d1046e20cc4e98a3b0df62de425d83450356335a186ca1b1862057402d874d0da220d441987b113a628ec4fd85930df61bdc3458b47097625c43a780030e421ef402183c50bc21f9a001c00306e22e7a183c18f0e2e0c1447980091436122c618805b0e9a1b44186883313a628ec1838b470cfe237c1d983bd153a23aa182c8f30012286c177871709162fb4618818f00b61d34368883313a628ec4fd83051006164c34587450f5622641a8825d075e322a186c05b014e1ada163c2c701c61a5a17dc3550281039e33f80e685973304473418f8e120b2c4dd854b00120bec3ce824307920cdc198818f11e6238c46f86d51066274c38b88e70b6e283c5bc857d068a095416b88eb1c12350a17dc70905960f241988009031e1c5c2458a1b11d223cc43288e71192238c2db86d11b8a0d2c1a488351066246c4fd87b1147625c466c8cc10102020c5fd8371104e0bec280430b91da239c47189a311d5086610c864683c30784618409d85aa0272183cceb0dee157448e4301860e239a165c4b10601032606482ca86130d6c00543018602197c37843078aba310a182c9e919862472180c009031e0f2447488ed0de216bc32486cf106a20142e581731bbe19d2121c07504850786148828d030a04b20c7c2bd060200240c781e08277061409d418f86020af404e818f00121c5c1808255079200a415e8d410e120cf2121c3a10dc5078604e8360831f002418082bd13760a64146828b00ee00ac0c78360813b122c61881630356027209dc1ab1aaa0adc0f0813b04860d9a180c04d02c60bf217fc6cd00110bf61d8800885ef06dc04e42f58aba2b92178c55f12e1009e0068b811356009c14442ed8c2e0ee2175c63d0c721a1c20642e983ca1912173c51f1b250b1e06e81eb170203920f5c1eb0c8106b616385f4830f061c0d6821c858307fc16042bf8d4e0afa171c2e30c810b9632081b505c7079401542df8b92173c2d982131dc50b663778142825f04bc0a142d189de050a163c1ad1c190b0e0f282c19a22050a15fc1ff0c810ac6462802511b50ab61df871c85532ecc663428f8b06130c2d542878bfe1a7c66e81551b3e290c74183cf1bf5045e16b81168483132c1c083d68377081c107802a81af035c09a41b9870a2b6a079c4f909f6102c1cb80f30f6d059e1468291032604b2099c3770bfe2f5c0bc869b0baa06340dd81550266090436283e90911016601b8587061201620abc39f0ba9051e30b8678821b) (ReplayFast.packedGroup 6 0xac1668157043600c41b441578d3e034463d85ff144626c40158157031608840b28b1309021d445de412f81a2007409741cb91e6002471b8835106627cc44c819711be092c54a81b383ae07dc4714039827a011412080d1045a0164078819b003a042401c812f8366054409741b398f617fc0e84039813e00e444c81b30ada035413c81cb119d074626f8d1b02a6288c015818b1861066e02281d1048104f602282fd048104be01880d10bfe007409786a308b904be26f85ff136204bc09e819a836706cc41986d111e6018406a8659020106ce4e9897b036500e613f88af055e00e446e422d845a0022130c35519c5094665988e0825f17fc5eb812f1b5d09060048059045a0904479808191d6238c04088de8483016407880451132065c08381c0845b226402c81db032d0646432888103222aac14a883b1066204c4e9817a83eb028c24581e583ba23820c8c8811166064447641db89160706368883505e2238204dc1e511c100ce019858301360902097c549136102de3678ac714ee20ec41983251026274c346856a81032b8c69f40598012011404080f104a2316c02c81c1025e038c02280d10da220d44ee89f303b6144c0dd80b70dd20c6c0fa814283b7038c12385ff026a050c1c1881b0b2219740c3824e8383316c0e0812f8bfe050c50d8a65025d07062ff86d904c1016662d85ff1436016401881c1025f04bc0ed41c182a2091c2ff848709ce0a9c2d58a230376062c0a14059943617fc02c81c1045a09862c38142845b316c2ff803503b7050c22e81b70ec907062ff812e80b3121c27381bd0db217fc0d4805881030024479889906020bbc50d808118b623ac0cb88e111c623b41c586d10b6a1a044068835107620cc64589f31026274c51d826104c60ca454a81c114f60ab42f5417b91be23b40e1812a810323ac07880450602316c50d81970cba0b0404188e103b61b4441a883b1066204c116817b11be238c43283bd13f62004040422d8c2e04ba0edc65d058223840418615060a1b44116817b8da20bec41a89f3065220cc4718881116605ec0ed42fb8eee00dc123815101220bea182c6150cba0b0402786d1045b20d44ee8865045a29fa027c487009d0c0600482518da22264128819685ff1c2c44e4105820a238a0ebc67b1a4a29ea043c1d7010d0bf62ff847083a317fc06881d085e3277428f8a730e15046e08d8a9281f703ec59b40ab8a3202ac59b42e587220e8c39140b9966e146405c88fc8257332c596812b152501160228008814331845b0874a800f001c0504025800e0092076c00701d9076600381d885c7001c4c242d9800e370a119c00704650b3e003849a816f001c05b427b800e09ea166c007160d0b1e00385d280bb001c02e42bf800e288215dc00717890ac60038552854b001c4aa40f1800e03c206cc00701b10a1e0038916850b001c4a74281800e24f213fc00712b909f6003890484f3001c4934277800e0d0213ac0070cf909c60038946845f001c46d4045808a23a2052c007128e2cdc49a4045800e011401f88990a820294367883511e227cc05d8b370a1a24e2052c711008b065c052804511e6286c367883313a620ec40985ad0bf620d451d8899045e1d32022c04511d509ae32b86e70426172a134c6cf1066274c41d8813106a097c192842a84bf27cc3c585ad0bf627e41af8bb519a508be2d687e704c608ba07cc0f91985049e003825e808b09a40cb81270d9e20d44f98541007e0112134c711024d097e41a88330fce225c12e82b084af15b45534251906a0004464424f8d2603a63218609090e1b140748da2824f029450d88e911e61b440cb8899106a20cc052848b13e61e444378a3b13a6093c37288e30a4608fc6758cc3024e1b0a127c64b047d092e46f814911c508fe2ef823d91c608d651d89d30ada33ac4fd868b0b2620820fbca3b13a607dc0938cc282ef1824243817683ef274c0a48c6119d507c608185cb08be084c29a41499476274c6618ceb0d16052411e8820814b002447088e91132065c03486d1106a277450389f30f2207c405281f70da107c636888350d8e08d2052c5b30b6207c405242378a621ea211ac80513ba27cc3c487e70f220ca41318c6d04ea129a117c7891aa227cc3c889f900021ec42b6886f198629ec1af8b9f0e3a0dc46cd408381ba2d6416340818d9a20d44ee838f106628ec56f83bd1076204c50389f309ae0b3c7738081070e1c740418a7b0ede178a0fbc8350f121b3441a89f30f22135c644826318da0a0469641dd83ba1b320dcc6930371076e51d897b13a60e2c4fd868b0e4625c40ed88b283e70afc0f583d5153a050a0a3c609028e08420f2c6d103bb1c2c41a405f85b6017a049c0930fbd06e630581ac832f001c478417d926e2f3c49c417789b6100a0a3c1b70285042e088892f1ad903e62b78a3681d7234c4668a711195033e51d89d310923a52065c43f0511001e38480068173157c1ec859a815b319c65f87e6814b260c216827c8117156c178404b8956064c067804a80f70b5403d405b8a2a128c252855919b233043e7887919de0774045403b85aa060200fc2771271001e00488f3000e02943148717003e238447380f90d9a157441a8833107a02e44ee87b113a636643fd80cb094613e42c980b106da103a003c01f014a001c01d805b0cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x4e403980d786360ffa066c00100ea1824105825b14ca30c205eca1b049e1a4c243860909b60e6433082110db20a246f740b58022015c4ef80b50cfe18240bf40b587e623ca01bc69f193600da02bc00100a2121c008860900be015c05a80190da220d44ee89f3017a048c4da881b035e0c8436c802b084a033416786e50c92241c56d40cd8376091c06b40bd8022014402b86d1106a27cc39780bd01763b4416788ed018f23cc42381030da220d441989d3102e232419188e311c2021c0df85930d1207b205ec05700be1a4c0a382cf0dca192407440b58002004402884870c12139c16b8321025200c40a882b901222c3406085ab00d6144c1e381bd17a602f202bc05f09b6015c00c8177039e12bc26d84870c1230c40db85870f0206842d581131631017e00081b105aa051202bc00101a2182402f80b480a3000400880f10a8200fc02880c700ae192409980ba818f03c401f854100220344056405780ae1b42028c0d9002203c42a080f700a102d603a82d70252207a045c2d3000101f600084df00ea0a6425a82bf06fa0eaa03dc001074a01d427184b518621bd42268d3680d3058c00040118022065a020c1d904f9007e03e8000800f0004140862302c6005c14384f1000e00f413c4011808200fc00887110082150447586cf106a27cc47688e711c60e8c2da80fa80230104388801f016a010401f85410d9e20d441d883d13e6204c3b187fb11d6022c034807b119221944738c4b11da220400888de80f701ec000406980821504367883513e623ac41e87fb106625ec41d88131192239c62588b311da01a446f408b8d9e20ec40988350f6227cc4ee85c1007e15041ee848b1c66192407380c71192238428f84a5075232cc47384a3042e23b4440843905ca1fcc04580f2818f00042a082ed070a34c4470401f80821c4408680a3016a010401f85410d9e20d44198a3b11d6049c066848b018e007a093c0a30a820794092c79f0001047e6688000821b010438880b5008200fc2a086cf106a20ec41989f30f62204c51d88eb021a047c47388e30a322cdc2ac8cc1116623b45e784f9053a18b4737411f8002185416b881b136a082423e831b1966272c618890c821b01042a086cf106a028c24580fd8e162382073c1dd10d100460e187f3002101a61328068819b010401f8541019a1b4c41e87fb106625ec41d8813106a27cc0ee8913116e243447a8265189601a2066c1dd119902d6020803f0e2202d205bc2cf158d02d60208541015b02ec028c051158d015e41a89f30155010e1358c8c8083065c47988eb008202b402188c911da0b3c05b404380ae02b402088ed0d020bd4021810711cd02b602080570b8218a407388c9059e29dc56386cf06460c9441a8833140633e44e98125016202d434680cd05f202b43a740e780ae197433b80438082122c040404191e6010404f8e930082286c02b80e7000219743208143031a37942eb86151d390106475800118b60a540788a1b00ae1b3c41a883b106627744f987a514ae274c51d80fd1412040408680a311921a3447188df11c2333c04383bd15be10cc1e1875d005e1d2c53d804300821e141918c89060605a442340fd8d9e20cc4e9883b102620d440b89f313ba03c42cb8a1b01fa23b46218ccf0d0216d45498ccb0aee23841f282390e5a10c41e187cb0ad6103431b41018002185408040fd8d9e20ec419881313a6310c47685b51526332c2fd80fc821b1b4441989d31076295c2cb88c90d1a238c440886511be333c04383bd053d042600083a70cce1bd2080c65d023a175a02bc19711e623a447580570b5a1b3c41a883b106620144f9881313a609ac08088c911c6021c10a852f11c104064648269143503b606c8cb3040632c202bc19711d223cc47580ed1191008628f8cb11236015c01040ed84d2316a06cc26f0001023e1e7808e81ab37bc15940b98cce0b0a05ac34b19a502ae59b86e50a3e2432043c57706961bea034c1a7038602e2000c00900d2000202cc25f008b0c9466a40138356078a000c0010011000e47588e31166237c00a88808003000c3888003113200fc2a0804500021a6c0bc8155033e0ecc04386d1106628ec009827919b20a02009c6d1106628ec4bd8835002603b4459825d05420d14382855714bd00060018899007e011404386d100020a9414285b5024d000636888350a82170402c800101da22cc12e817d179e00e4490409b8a322432043c197000622640ed854080df252c49188c1120222341fd86d280b324e449185190ab21b4441a8a0313e61ec46ff8aed10e213e42178cf8802300440554001906a000446888d7119e00e62ac819c800723cc004830105de042401c822d0482177c02c819700060186051809a8007000c06c806f00c202d406a87730201000e09786d10ada20d441987b113a628ec4fd82350d16330c2c98cc7168e000c51b808712e1042601c822d048201640228301021204bc086811f11e600246278dc510660d1451d82a8821b17fc509896516220434479412f81aa09e444f886b1212147c55941098602090401c822d008a17fc02c80a3021223cc0048045189e20d441989d3147604bc13c8ceb02da2d1a097c1c105fd0426509896505b62c4458e4039845a011412085ff0bbe01640788c7b01a204f401c819b021204bc0e580ef1362) (ReplayFast.packedGroup 6 0x1502019c00103063514550402f840e09140fd81348037000400882bd005e006c1d881810022006c01788f301e200dc1d8804d032e01a401a82c90066024a01bc00100220ec402680350c16065c15e81b900d2060404f885507e619fc0d640358002182c179803716b203ca016c04104e1007656e80aa803700040178011057a1f041b080f1003617fc07b8209006a007402c85a5035206940a882a3005a288c015806b073a2b6a02cc0010bfe082434e875b02aa023c15a4035800217fc104848709ce0c840de8151012201ac060401b8002004415e802f00361f040788361006a065c05188f300b2007401986cd106a027c349806d0b4a09240a8809105460adc0168b59036e07ac035406d8eb607fc06a405980020af4304848709ce1b6419081290b4a0544048813f068a03042d5806b0a260f1c2f98bd30cfe0b8c52440458c1606c43d3401b800200bc008801b0d4a0d8200dc00100be3824703801b0eb61f12019c02f0bbe025c3668835106627cc022870b121223d4487806d03ee1e2c0eb402f80220af401783b1023e11ea017c011057a03c402c836111e600cc4718035032e004447586cd1066274c6678a3b1076204c52b88350f4a27cc4ee836100fa028c2cb829511922384440868d010e07741e1802f0e8a25c43c2876b012a237c1de8adf071e0c743ae87610e46072413683230bce1b9c0b48302812b000430a848709ce206c08089b5188600ac2ab82a680fb23ac36688351066274c66789f313ba232447488e10f161a3404389f9120500d600080750532095426f879f103e0afc11282d902d600ac03e8a1b02a6121c15985ab006a2c32019c0010216044435e809509a63aac14583b706ce04c422484cb00e20afc01983ef05620a3a02cc1970132016447588f300220af43668835107620cc40989d3023e27744f988c911d2238c470878b010e0f0c10a405980220af408f88f311d6016462d4099800223cc4758727143601663668835107620cc4f9881313a6232402c88e880a3027c52e403d8d9a20cc51d81dd1222242469f88f4804319940f8401b80020b540d88e07007a384c00d813b013100460cb80b500a21b4441a89f309220044010864915b60e1402880b501d10146000802100a2027405ac001004200442ff80f718f600ac03b80b514ea0004373831b05b902d60008011004219241398bd6815b1bd4000409d802217fc3988142804302742a080210e2202b204ec02100a202744f0809f8176201447688df11d2214c470409d8916286c01080bb00a200442ef86cf158e20d4419852513e61b9c47688c90646237c0d988f281370dfc5b84023813a0002010c03f11e6008c01086cf106618a411f80108043008c02886cf106a27cc245809710662774474878b11c200843854097919623343b888d280db23d448c81491211015e28f809a804700042a0862900a2004404b86cf106a20ec40289dd13e6295c50d809f0b2e316c036864916b21b9c107831b004602d4479812d018a015c0f785571b5d02d6000820f02a601c408a829104ce265c4d4402380020c6c07780231196233446980eb10fe1f8c1c7823117d216c43d988628047000418d832311be23a4470888107260e3c1188be90046014c0b987d105262f6416b886480db316c008809700a21a4c320864318c601b4008869318b601440f9409f8a8203c204bc01100a2182c62d82d08127182c168406d87e217f202bc0510da620cc51d8e9513a620ec52b80110bbe033c37d8ae50b2622d443e88610696145c410405180a21c4402884870022015c05a80bd01a619240498019025a1b444238835063627cc372809711da01b406b80be80db00043048a23035e01b204bc01101261b44419897b00ae22cc04f860918fe025c0cf82108127034c32480b5016e0004028848700ae02d400880d30126139c07d8649018e288c0de815300e2083c423831b022a34dc06d40fb8c9202dc5ac82a70aae1b444f8883281a7004405e80b500a2093c368883501a6035c56d838501d30b3c07440d793e60b3c76840d38002004405a80d300ae02f40968051049e182462d80c70412050a069c01100a202f412780b50c12024c06980d701ef26d400040d3800201442738011012602f412780b5090e182406b881b15b62f5c0de802b070a06340a180d30a2603a6368883513ba15e2069c00102a601ac2d5803504b61b1434f808d01a603041418114806b00d4018829a81af02ec05b80c781761b4441a88ed13e6031c37240bd816a02f432480e90da220d447689f301ae1b92079c001090e139c1dd82e1002e07a4201844b04e903a600080bd00ae027c02880110bbe18a463f814d16b20bcc4ef86d107e620cc459897b012e08ec0c78dd8817b000405a801106ee02f405d86d1106a23b44f98ed101af0b3c05fc0b518b6031a01bc001090e182427382e1002e11146d081cf078e00dc03580be817b014424380110c12068c12c86930c862fcc10840b58002015c028801101a202d405e80d7057603a400c812d02ee0e842e2827481d3000407382270452355a073c0011b76090c01540d7800200440288057016a02f406880bb013e01cc00c81770966321c0f04073890e182406686c50d3e054403982530002136c61885ab0312155c06b8d5680e700040a884db1b76090c2d5802b0aae)) (q (ReplayFast.packedGroup 6 0x28ec00188f310ca238c12b8003000e0bbc479886511d2238c47580b11aa203e2001c19700061c440038003007e009400980370762150405186d1106a03f400b8007002600dc001803f004a011c00a81790d1e31ec3518060802b004c03d8007000600fc01280370762005c368854100de00544908039126d0056009807b000e00dc001803f004a0ec400b86d1106628ec2a0803b00ee222448e801511f501de0018541000e00fc0128017002600dc1d886d1106a1ec44f985190dd20c6c03b80c900a900ee45a88bb19b622e2000c03b000101fe6f2800080fb28d4000407982ce000203bcd57000101d6504800080e7056c000407183fa0002007c00f000101b6398800080d70b14000406981b23b8a033c8870001019606c8c8c80c7222c00040619012000202ec1590001016e6bb800080b303646e840519a1a0002027cd0f0001012e03b8000808f01d40004045851a0002021c32f000101061418000807b0654000401f831a000200ec1930001005e00181f50a81004e0018711032e000c01f8541017600740008003007e02ec00380250a82004c1d888470da20c6c41a8d5713e605cc59b80a500ca24e2009c00100ce0fb2001c19711e6001c00980a30006005c0f2800100ea31ec68682dc802f000c00b8007002600dc01e83b10d9e20ec419881313a6007c245804100de310c2b68734808300040428887186100f60008003002e001c009803701460b5c08b879f0ce200f40e9810b1ada1eec130828b1d3e05bc1a2831b0efa010442a89f304a101060ee8eb68007000400380130006010408e8bd68083000432e8a23065e03740388d37109d000e00b8013006e316c00180010d9a20cc4e9883b1026001c14a81170172001c177817b11d500de00082e1023d006e000865d171205d43ff40178002006c00983bb000e005c1d8807b00c1006e00980070042000430a881b136a343401580dd00e234dc29b40178002206c08b4013832e006c00b8013003e010a00dc001002e006c00983b10d9e20d44f9880501e2001c03a80370002144c6dd8ed1065a2bec0fc8434806f000426f8075000e12d4618838508520df46768d1109d1004e00d80f1002e004c00f8001000e01d426f82550532265c112831b1a1a36ec25a84290896191401b4013802e006c078801300671b3441a89f3100a165c0038033004202ec3738103005a14c447480d9000e0bbc0a7817080671b3441a89f3008a001a00dc0f1002e028c01980470096006c1d883dd009e0b3c0208ac6809f0ec436782cf106a20cc5018ac713a623a41d88a770f62277432a80d9042e001c17788e111d622cc646834d016218c407f80f50ae612a427f81d512e1012e00b80470066013c02588f2809f000403a8017008e0ec4078848709ce001c30480cd0732013c6dd854715f6202412786c5031202ec34f85a70b4601cc06f808d068a0502027c00100ea090c6868809132e087a025c3b10d9e20cc4e9800718621d342b68078808f00cc0788007003e000412a8299044a0cbc0734033802e00cc021c3b10da220d44f98805000e008405d8847006b02ec474803511d900ce0038a1b01e200cc366883513e6001c021804580423b42021c6cd106a20142cb8007004202ec0c18103005a14c447480d90176060c55886cd106a20144f9800705de010a020c649049e02ea019c0330001004e0008075000e0b5c14c881f0636004c01bc0bb030500ce3048032806b03642d786e50206001c177845f008500ce1908355057100be08288e6802f065c00b80a303ba00040b188e08037077448c4017832e03c400d80170002001c01080bb02c6165c0e281830d9a20d440289f31da200b447480d90a62060c08182df02e20e4c1c684a1085a084c45a8137191100b648781c703e100860098142802f001c078802111e602ec01a8ab10c46005c273848708060e1422283b30d9a20d440285c9128227f403140218002188c170801703d20bcc015803518b6020c017804e8037000400380f102c6165c0e28c5b01861b3441a8805003600b4010809a805b000417080448043036405d81830d9a20d44f98ed1020620ec4098805156239740108237154209ac5388ee3120223fc0b08bce8037006c0a140138002020c009401b800206140f3401384021bbc686866105d100464ee89f301d9001e0008011057a001c1b0804d0036064c25583f5058e043c13b82230026012a00dc197003600fc05d801111d223b42d782bd0065001e00d80070a82065c00fc8e101460772003c011003e0ec40928006803f065c00080070e8e064c47080010036150428f8011057a353c366831b106a0a4c4ee877a800f001c470801b007e0b8c0cb824d0a81001e0008011000e006c01f82e30762065c2a082bd00ea0954388881f0312350424b8d6d056e212c471807f147a0b2a003c007032e006c01f806900a1001e00083dd000e065c00d8541007e1c4405d8163092e015c4258845109a1f5c51e87530ff6007c2ef831f0b6e13ec0168827038e2f942518c0d06dd00b600d85410022065c02b85b709f61b2425d8297024222ec02d88b6803f006c2a081970176238455882e71dba2322003c01b0e22001c00d8541007e01a4366883513ba027c01640078002006c0e68541003e08bc003805c803f000400d801f039a00fc0238163003a) (ReplayFast.packedGroup 5 0x199c706805100b6019c1558b28802b005c00a88f300461b3a00ac017002a23cc14a86cf000e0bbc41989d31076204c47588ed11c6333c09540178042005400280170022040200ac015004100a60298078804720cc4e9883b102620d447588ed1d1e22cc2da811a804323844798007000a007408c80210616041c0114027805200f402740238006001c177819111d5007600e861700fa1b2c511804b00c100864708119000a197433b8017800e23cc0408020801b316c7068375001a01fc0658d10802b316c008c6cf106a27cc4ee800705de147c65981dd158e128c1d4843900b100160cb80050a82000c003803f0e2202ec0128e37009a20d44198ac7100a27cc28c80a51272018c2d7812d038a005a007c0070916000c6188201036e0bdc10c821d008222b2002c00f00221b3441a89f31da20b3c00780bb0022060c366883513e63b440818805000e0bbc01180050b2e00b42988026800b003c05d801103061b3441a89f31da2040c4028817000e0bbc13d8e3b000a16bc05380148047003c05d801103061b3441a89f31da2201440b81c5000a008c0194005820602ec13d82331c7634a42d7821308be29ec03487c7000a057c1754011801e02ec001800705de00441b086cf158e20d440289f30dce040c50d8523004f2204474804711d9006600188f310ca22cc12b88e280230044305800f0176060c04580188047003c05d801100be060c00cc0031c6e20d44f98805006a003e0078039006d003e00380110d2606d40018a1b00d60064078802700de04b40118003025a001c3208d5900e606640078419009d01be2458c31060e2a72013c69309b630c40e7802680d7286c008848b0c52177c00186dd029a38dc11e883280cb038c30483650eaa03841e380e4808f029c032403b80ba004e1ab88f68023004401f8012802b117c03240118022004e00a800306c223a43698835100a27cc55880bb000e0bbc563818304d6117c08180648023004c01d80370006001c17786cd002220ec41988691232243c33289111212204c4e98a3b1786354412b80f88077004c01c8c5a804719840354015802a00ec2a04015808e005401188e0808f00dc01dc0150073004447040378042001a011cab10176001c17786cd030620d440289f3102e3b44299853100450046366883513e6147c00886e480470194135820d128225244a189fd089d004628f800705de1b346a78a4d106a085c21c8010802f149429185cb04d601a40b08826802b004c00a81c5004623a40018e37106a201402689f312ea150456385250a4609ac2e5806902ba30c200ac0bb007e004e50d848b0d9a20ec419881313a6))) (q (q (ReplayFast.packedGroup 3 0x540008a1b000a001c62d86cf107a1d8c419883513e6277400780170b2e000c4e988e1116623b443288e313f60f0c04480a10cf61db4373814b063600a4054401780461b3a007c5ff0286007c0db806d153626c403285f500862c44189400d8006001c2ff801d18f603dc09680510056012c0224001800a0054003800d015e17fc03a869300020fc4617801b016617da000c0010bfe1a4c0918c2f016617ca006c0050d9e005400b800d106628ec0078018802f000c0038a1b002e0084096805b0285008e01788e08043061c0a14017828606dc033400d800e000c706848b001a061c096805a801b000c003848b001a) (ReplayFast.packedGroup 2 0x7c005805506120122005c54106220c4c10280490062002a007c005000e01441d386710159003600080050006001c006801300f2012c0848071185a00ac01e81f9004e08ac0ef803a801b04240284001832e000400282bd0006047c1b04001801a000400888e0801b001400a85ff01a21d5c006400191e6)) (q (ReplayFast.packedGroup 1 0x3c000800b06361c44000854100ae353a007c63500f1003601f8000801700340038005003a003c003800500020094001812d004e150403c805d0096) (ReplayFast.packedGroup 0 0x9032e000c0038001001a0094026800b0a820014369883513ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h105 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z1850,Z2675⟩,⟨⟨Z478,(R (R Z4035 u32 32) u96 96),Z478,Z478⟩,(R Z1295 u58 58),(R u120 Z2045 120),Z2817⟩,⟨⟨(R u6 Z651 6),Z4108,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),(R (R Z2302 u41 41) u61 61),(R u128 Z3246 128)⟩,⟨(R Z866 u2 2),(R u105 (R u65 Z1681 65) 105),Z2413,Z3517⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3824,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),Z1895,(R u120 Z2691 120)⟩,⟨⟨(R Z526 u67 67),Z4054,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1344 u59 59),Z2135,(R u120 Z2840 120)⟩,⟨⟨(R u7 Z697 7),Z4126,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,Z2336,Z3319⟩,⟨Z902,Z1730,(R (R Z2461 u44 44) u64 64),Z3583⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,Z1378,(R (R Z2196 u41 41) u59 59),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z735,Z4147,Z735,Z735⟩,(R Z1531 u96 96),Z2362,Z3373⟩,⟨(R Z949 u67 67),Z1763,Z2541,Z3653⟩⟩,⟨⟨⟨Z437,Z4017,Z437,Z437⟩,(R u57 Z1225 57),(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨Z619,(R (R Z4091 u32 32) u96 96),Z619,Z619⟩,Z1415,Z2263,Z3158⟩,⟨(R u1 Z800 1),(R Z1581 u96 96),Z2387,Z3433⟩,⟨Z998,(R (R Z1820 u44 44) u52 52),Z2606,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z1863,(R u120 Z2679 120)⟩,⟨⟨Z493,Z4040,Z493,Z493⟩,Z1312,(R Z2059 u72 72),Z2821⟩,⟨⟨(R u70 Z667 70),Z4113,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R u105 Z2309 105),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z876,Z1696,Z2422,Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3835,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u6 Z1909 6),Z2700⟩,⟨⟨(R Z550 u44 44),Z4058,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1348 u59 59),(R (R Z2142 u41 41) u58 58),Z2845⟩,⟨⟨(R u7 Z704 7),Z4131,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2341,Z3325⟩,⟨(R Z919 u3 3),(R Z1741 u66 66),(R u128 Z2480 128),Z3602⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u70 Z1949 70),Z2753⟩,⟨⟨Z580,(R (R Z4077 u32 32) u96 96),Z580,Z580⟩,Z1385,Z2214,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4152,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1549,Z2368,Z3380⟩,⟨Z959,Z1777,(R (R Z2562 u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨Z448,Z4021,Z448,Z448⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2786⟩,⟨⟨(R Z628 u69 69),(R (R Z4095 u32 32) u96 96),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1423 u96 96),Z2268,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),(R Z1585 u96 96),Z2392,Z3445⟩,⟨Z1003,Z1826,(R (R Z2619 u52 52) u59 59),Z3735⟩⟩⟩,⟨⟨⟨⟨Z161,Z3787,Z161,Z161⟩,(R u6 Z1073 6),(R Z1876 u5 5),Z2683⟩,⟨⟨Z506,Z4046,Z506,Z506⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z677 70),Z4117,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),(R Z2326 u125 125),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z884,Z1705,Z2430,Z3568⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2707⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1365,(R u105 Z2150 105),Z2850⟩,⟨⟨(R u71 Z720 71),Z4138,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2346,Z3333⟩,⟨Z933,(R Z1745 u66 66),(R u57 Z2496 57),Z3629⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3880,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2761⟩,⟨⟨(R Z602 u5 5),Z4082,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,Z2254,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z772,Z4157,Z772,Z772⟩,(R Z1555 u32 32),Z2378,Z3386⟩,⟨(R Z976 u52 52),Z1786,Z2579,Z3696⟩⟩,⟨⟨⟨Z459,Z4026,Z459,Z459⟩,Z1274,(R u71 Z2004 71),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z635 6),(R (R Z4100 u32 32) u96 96),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1429,Z2272,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1653 1),Z2396,Z3472⟩,⟨(R Z1027 u5 5),Z1836,Z2639,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3816,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1884,Z2687⟩,⟨⟨Z516,(R (R Z4050 u32 32) u96 96),Z516,Z516⟩,Z1333,(R u121 (R u105 Z2107 105) 121),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z688 7),Z4122,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),Z2332,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R Z894 u66 66),Z1721,(R (R Z2456 u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨Z368,Z3861,Z368,Z368⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨Z567,Z4067,Z567,Z567⟩,(R Z1373 u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u71 Z727 71),Z4142,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,Z2357,Z3341⟩,⟨Z942,Z1751,(R u57 Z2503 57),Z3641⟩⟩,⟨⟨⟨Z428,Z3884,Z428,Z428⟩,(R u120 Z1202 120),(R u7 Z1973 7),(R Z2776 u56 56)⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,Z1405,Z2259,(R u128 Z3096 128)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4165,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1575,Z2383,Z3417⟩,⟨Z982,(R Z1796 u67 67),(R (R Z2591 u113 113) u122 122),Z3712⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4031,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1291 u58 58),Z2022,Z2796⟩,⟨⟨(R u6 Z644 6),Z4104,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,(R (R Z2297 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z850,(R u65 Z1670 65),Z2404,Z3505⟩,⟨Z1039,Z1846,(R (R Z2644 u113 113) u123 123),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),Z1851,Z2676⟩,⟨⟨Z481,Z4036,Z481,Z481⟩,Z1306,(R u120 Z2049 120),Z2818⟩,⟨⟨(R u6 Z653 6),Z4110,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),Z2304,(R u128 Z3247 128)⟩,⟨(R Z868 u2 2),(R u105 (R u65 Z1684 65) 105),Z2415,Z3519⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3825,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R Z1900 u69 69),(R u120 Z2692 120)⟩,⟨⟨Z527,Z4055,Z527,Z527⟩,(R Z1345 u59 59),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z700 7),Z4127,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,Z2337,Z3320⟩,⟨Z905,Z1731,(R u128 Z2464 128),Z3589⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3868,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z577,Z4074,Z577,Z577⟩,Z1379,(R u105 Z2198 105),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z739,Z4148,Z739,Z739⟩,(R Z1533 u96 96),Z2363,Z3375⟩,⟨(R Z950 u67 67),(R Z1768 u3 3),Z2547,Z3654⟩⟩,⟨⟨⟨Z440,Z4018,Z440,Z440⟩,(R u57 Z1226 57),(R u71 Z1991 71),(R u120 Z2783 120)⟩,⟨⟨Z622,(R (R Z4092 u32 32) u96 96),Z622,Z622⟩,Z1416,Z2264,Z3178⟩,⟨(R u1 Z802 1),(R Z1582 u96 96),Z2388,Z3437⟩,⟨Z999,(R (R Z1823 u44 44) u52 52),(R (R Z2615 u52 52) u59 59),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),Z1869,(R u120 Z2680 120)⟩,⟨⟨(R Z495 u3 3),Z4042,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),Z2823⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2311,(R u128 Z3293 128)⟩,⟨Z878,Z1698,Z2424,Z3563⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3837,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1105,(R u6 Z1912 6),Z2701⟩,⟨⟨(R Z552 u44 44),Z4060,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1353,(R (R Z2143 u44 44) u58 58),Z2846⟩,⟨⟨(R u7 Z706 7),Z4132,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1502 u32 32),Z2342,Z3327⟩,⟨Z926,(R Z1742 u66 66),Z2483,Z3610⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3876,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2758⟩,⟨⟨Z590,Z4078,Z590,Z590⟩,Z1389,(R Z2221 u123 123),Z3052⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4153,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1550,Z2372,Z3382⟩,⟨Z972,Z1778,(R (R Z2563 u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨Z450,Z4022,Z450,Z450⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2787⟩,⟨⟨(R Z631 u69 69),(R (R Z4096 u32 32) u96 96),(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1426 u96 96),Z2269,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),Z2393,Z3446⟩,⟨Z1004,Z1827,(R Z2620 u59 59),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3789,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),Z1880,(R u120 Z2684 120)⟩,⟨⟨Z507,Z4047,Z507,Z507⟩,(R Z1321 u122 122),(R u121 (R u105 Z2102 105) 121),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z679 70),Z4118,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),Z2329,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z886,Z1707,Z2433,Z3569⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3858,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u6 Z1920 6),Z2712⟩,⟨⟨Z557,(R (R Z4064 u32 32) u96 96),Z557,Z557⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2152 105),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u71 Z721 71),Z4139,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2348,Z3335⟩,⟨Z935,Z1746,(R u57 Z2497 57),Z3632⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,Z1158,(R u7 Z1967 7),Z2762⟩,⟨⟨Z607,Z4083,Z607,Z607⟩,(R Z1400 u32 32),Z2256,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,Z1571,Z2380,Z3388⟩,⟨(R Z977 u52 52),Z1789,Z2583,Z3707⟩⟩,⟨⟨⟨Z460,Z4027,Z460,Z460⟩,Z1275,Z2005,(R u120 Z2792 120)⟩,⟨⟨(R u6 Z638 6),(R (R Z4101 u32 32) u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,Z2273,Z3211⟩,⟨Z845,(R u1 Z1656 1),Z2398,Z3491⟩,⟨Z1034,Z1837,(R (R Z2641 u113 113) u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3817,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),Z1886,Z2688⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,Z1334,(R u121 (R u105 Z2109 105) 121),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z691 7),Z4123,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2333,(R u128 (R Z3313 u96 96) 128)⟩,⟨(R Z896 u66 66),Z1722,(R (R Z2458 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3862,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨Z569,Z4069,Z569,Z569⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u71 Z729 71),Z4144,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u96 96),Z2359,Z3351⟩,⟨(R Z945 u67 67),Z1752,(R u57 Z2505 57),Z3642⟩⟩,⟨⟨⟨Z431,Z3885,Z431,Z431⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1974 7),(R Z2777 u56 56)⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,Z1409,Z2260,(R u128 Z3097 128)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4166,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1576,Z2384,Z3425⟩,⟨Z986,(R Z1798 u67 67),(R (R Z2592 u113 113) u122 122),Z3713⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4032,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1292 u58 58),(R (R Z2034 u8 8) u56 56),Z2797⟩,⟨⟨(R u6 Z647 6),Z4105,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,(R (R Z2299 u41 41) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z856,(R u65 Z1673 65),Z2410,Z3509⟩,⟨Z1041,Z1847,(R Z2645 u123 123),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1053 u69 69),Z1852,Z2677⟩,⟨⟨Z484,Z4037,Z484,Z484⟩,Z1307,(R u120 Z2051 120),Z2819⟩,⟨⟨(R u70 Z661 70),Z4111,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨Z873,Z1693,Z2420,Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3830,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2693⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,(R Z1346 u59 59),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2843⟩,⟨⟨(R u7 Z701 7),Z4129,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2339,Z3321⟩,⟨Z907,Z1733,(R u128 Z2467 128),Z3591⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3873,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,Z4075,Z578,Z578⟩,Z1383,(R u105 Z2200 105),(R u120 Z2908 120)⟩,⟨⟨Z746,Z4150,Z746,Z746⟩,Z1534,Z2365,Z3376⟩,⟨Z951,(R Z1769 u3 3),Z2548,Z3656⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4019 u32 32) u96 96),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1229 57),(R u71 Z1993 71),Z2784⟩,⟨⟨Z625,(R (R Z4093 u32 32) u96 96),Z625,Z625⟩,Z1417,Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z804 1),(R Z1583 u96 96),Z2389,Z3441⟩,⟨Z1001,(R (R Z1824 u44 44) u52 52),(R (R Z2616 u52 52) u59 59),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1065 6),(R Z1874 u5 5),Z2681⟩,⟨⟨Z501,Z4043,Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),Z2824⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,(R u105 Z2315 105),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z880,Z1701,Z2425,Z3564⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3839,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R u6 Z1914 6),Z2703⟩,⟨⟨(R Z553 u44 44),Z4061,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1354,(R u105 Z2147 105),Z2847⟩,⟨⟨(R u71 Z714 71),Z4133,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2343,Z3328⟩,⟨Z928,(R Z1743 u66 66),(R u57 Z2490 57),Z3611⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3878,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2759⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,Z1390,Z2250,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z766,Z4155,Z766,Z766⟩,Z1552,Z2374,Z3384⟩,⟨(R Z973 u52 52),Z1780,(R (R Z2565 u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨Z453,Z4024,Z453,Z453⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2788⟩,⟨⟨(R Z632 u69 69),(R (R Z4097 u32 32) u96 96),(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1427 u96 96),Z2270,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2394,Z3469⟩,⟨Z1019,Z1828,Z2627,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3801,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),Z1881,(R u120 Z2685 120)⟩,⟨⟨Z510,Z4048,Z510,Z510⟩,Z1322,(R u121 (R u105 Z2104 105) 121),(R u120 Z2834 120)⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,(R Z1478 u125 125),Z2330,(R u128 Z3302 128)⟩,⟨Z889,Z1710,Z2434,Z3570⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3859,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2713⟩,⟨⟨Z559,Z4065,Z559,Z559⟩,(R (R Z1371 u89 89) u123 123),(R Z2169 u122 122),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u71 Z723 71),Z4140,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2351,Z3337⟩,⟨Z937,Z1748,(R u57 Z2499 57),Z3633⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u7 Z1968 7),Z2770⟩,⟨⟨Z609,Z4084,Z609,Z609⟩,Z1403,Z2257,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4160,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1572,Z2381,Z3390⟩,⟨Z979,(R Z1794 u67 67),(R (R Z2588 u113 113) u122 122),Z3708⟩⟩,⟨⟨⟨Z463,Z4029,Z463,Z463⟩,Z1277,Z2011,(R u120 Z2793 120)⟩,⟨⟨(R u6 Z641 6),Z4102,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,Z2276,Z3231⟩,⟨Z847,(R u1 Z1659 1),Z2399,Z3495⟩,⟨Z1035,Z1839,(R (R Z2642 u113 113) u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3818,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),Z1890,Z2689⟩,⟨⟨(R Z522 u67 67),Z4052,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1336,(R u105 Z2112 105),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z694 7),Z4124,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2334,Z3317⟩,⟨(R Z897 u66 66),Z1725,(R Z2459 u64 64),Z3578⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3863,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R Z2725 u61 61)⟩,⟨⟨Z574,Z4070,Z574,Z574⟩,Z1375,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u71 Z730 71),Z4145,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1529 u96 96),Z2360,Z3352⟩,⟨(R Z947 u67 67),Z1754,(R u57 Z2506 57),Z3645⟩⟩,⟨⟨⟨Z433,Z4015,Z433,Z433⟩,(R u57 Z1220 57),(R u7 Z1976 7),(R u120 Z2780 120)⟩,⟨⟨Z616,Z4089,Z616,Z616⟩,Z1410,Z2261,Z3098⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,Z1578,Z2385,Z3427⟩,⟨Z993,Z1799,(R Z2593 u122 122),Z3715⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4033,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1293 u58 58),(R (R Z2035 u8 8) u56 56),Z2804⟩,⟨⟨(R u6 Z648 6),Z4106,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),(R Z2300 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨Z858,(R u105 (R u65 Z1675 65) 105),Z2411,Z3510⟩,⟨Z1043,Z1848,(R (R Z2646 u113 113) u123 123),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3778,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1054 u69 69),Z1860,(R u120 Z2678 120)⟩,⟨⟨Z490,Z4038,Z490,Z490⟩,Z1309,(R u120 Z2054 120),Z2820⟩,⟨⟨(R u70 Z664 70),Z4112,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R u105 Z2307 105),(R u128 Z3291 128)⟩,⟨Z875,Z1695,Z2421,Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3833,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1905,Z2697⟩,⟨⟨Z533,Z4057,Z533,Z533⟩,(R Z1347 u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2844⟩,⟨⟨(R u7 Z703 7),Z4130,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2340,Z3323⟩,⟨Z916,Z1736,(R u128 Z2477 128),Z3593⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,Z4076,Z579,Z579⟩,Z1384,(R u105 Z2209 105),(R u57 Z2927 57)⟩,⟨⟨Z752,Z4151,Z752,Z752⟩,Z1547,Z2366,Z3378⟩,⟨Z953,Z1775,Z2551,Z3661⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4020,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2785⟩,⟨⟨(R Z627 u69 69),(R (R Z4094 u32 32) u96 96),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z806 1),(R Z1584 u96 96),Z2390,Z3443⟩,⟨Z1002,(R (R Z1825 u44 44) u52 52),(R (R Z2618 u52 52) u59 59),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3786,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1067 6),(R Z1875 u5 5),Z2682⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1475 u89 89),(R u105 Z2320 105),(R u128 Z3296 128)⟩,⟨Z882,Z1704,Z2427,Z3566⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3840,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),(R u6 Z1915 6),Z2706⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,Z1356,(R u105 Z2148 105),Z2849⟩,⟨⟨(R u71 Z717 71),Z4137,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2345,Z3331⟩,⟨Z929,(R Z1744 u66 66),(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3879,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1155 71),Z1952,Z2760⟩,⟨⟨(R Z601 u5 5),Z4080,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,Z2252,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z769,Z4156,Z769,Z769⟩,Z1553,Z2376,Z3385⟩,⟨(R Z975 u52 52),Z1784,(R (R Z2567 u52 52) u58 58),Z3690⟩⟩,⟨⟨⟨Z457,Z4025,Z457,Z457⟩,Z1269,(R u71 Z2003 71),(R u120 Z2790 120)⟩,⟨⟨Z633,(R (R Z4099 u32 32) u96 96),Z633,Z633⟩,Z1428,Z2271,(R u128 Z3200 128)⟩,⟨(R u65 Z830 65),(R u1 Z1650 1),Z2395,Z3470⟩,⟨(R Z1025 u5 5),Z1832,Z2630,Z3749⟩⟩⟩,⟨⟨⟨⟨Z187,Z3803,Z187,Z187⟩,(R u6 Z1077 6),Z1883,(R u120 Z2686 120)⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,Z1325,(R u121 (R u105 Z2106 105) 121),(R u120 Z2835 120)⟩,⟨⟨Z686,Z4121,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),Z2331,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R Z892 u66 66),(R Z1716 u2 2),Z2435,Z3572⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3860,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨Z563,Z4066,Z563,Z563⟩,(R (R Z1372 u89 89) u123 123),Z2170,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u71 Z726 71),Z4141,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2356,Z3339⟩,⟨Z939,Z1749,(R u57 Z2502 57),Z3635⟩⟩,⟨⟨⟨Z425,Z3883,Z425,Z425⟩,(R u120 Z1196 120),(R u7 Z1971 7),Z2771⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1404,Z2258,(R u128 Z3095 128)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4161,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1573,Z2382,Z3413⟩,⟨Z981,(R Z1795 u67 67),(R (R Z2589 u113 113) u122 122),Z3710⟩⟩,⟨⟨⟨Z466,Z4030,Z466,Z466⟩,Z1286,Z2016,(R u120 Z2794 120)⟩,⟨⟨(R u6 Z642 6),Z4103,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,Z2278,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z849,(R Z1661 u41 41),Z2401,Z3501⟩,⟨Z1037,Z1841,(R Z2643 u113 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3823,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),Z1892,(R u120 Z2690 120)⟩,⟨⟨(R Z524 u67 67),Z4053,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1339,Z2117,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z695 7),Z4125,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2335,Z3318⟩,⟨Z898,Z1727,(R (R Z2460 u44 44) u64 64),Z3582⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3864,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,Z1377,(R (R Z2195 u44 44) u59 59),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u71 Z732 71),Z4146,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1530 u96 96),Z2361,Z3372⟩,⟨(R Z948 u67 67),Z1760,Z2511,Z3651⟩⟩,⟨⟨⟨Z434,Z4016,Z434,Z434⟩,(R u57 Z1223 57),(R u7 Z1977 7),(R u120 Z2781 120)⟩,⟨⟨Z618,(R (R Z4090 u32 32) u96 96),Z618,Z618⟩,Z1411,Z2262,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u1 Z798 1),Z1579,Z2386,Z3430⟩,⟨Z995,Z1800,Z2594,Z3716⟩⟩,⟨⟨⟨Z474,Z4034,Z474,Z474⟩,(R Z1294 u58 58),(R u120 Z2043 120),Z2806⟩,⟨⟨(R u6 Z650 6),Z4107,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),(R (R Z2301 u41 41) u61 61),(R u128 Z3245 128)⟩,⟨Z860,(R u65 Z1679 65),Z2412,Z3512⟩,⟨Z1045,Z1849,(R u120 Z2674 120),Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
