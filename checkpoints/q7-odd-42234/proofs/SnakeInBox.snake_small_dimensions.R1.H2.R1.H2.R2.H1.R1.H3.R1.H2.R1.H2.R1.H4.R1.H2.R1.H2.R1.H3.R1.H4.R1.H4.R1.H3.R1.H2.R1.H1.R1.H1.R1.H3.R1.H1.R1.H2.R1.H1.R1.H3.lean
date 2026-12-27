import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2440093 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 3288703013) (lf 13624713411) (lf 1071984270166999238)) (node (node (lf 100615985504407) (lf 102264782405656) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 14832607389) (lf 131955623329876) (lf 14832607389) (lf 14832607389)) (lf 12953526453) (lf 6241820693) (lf 16175194349)) (node (lf 125906229502117) (lf 9298023808194401697948) (lf 69825364451407) (lf 3383707))) (node (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 125907840311491) (lf 16175145191)) (node (node (lf 88520954929301) (lf 125356405981236) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 1884262) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 122060220711062) (lf 2072701)) (node (lf 127005875298467) (lf 69823216672815) (lf 7181475939) (lf 3162395))) (node (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 15503909063) (lf 61030076801067)) (node (node (lf 10404224882845128286226) (lf 131953610063926) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835849238) (lf 7449862223) (lf 61030076833871)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 122610379350171) (lf 17114718431)) (node (lf 15637881009) (lf 140200551833775) (lf 15772442787) (lf 3244331))) (node (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 114362498449544) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 117660629778496) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 16174948559) (lf 131407411994831)) (node (lf 15235113123) (lf 106115557187741) (lf 121510733455565) (lf 139654890193088)) (node (lf 129204361732267) (lf 12953575609) (lf 1062977070778040516) (lf 3211577)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 15235375299) (lf 1071983720075411622)) (node (node (lf 118209782145171) (lf 125354526933016) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 1053962173398221003) (lf 139104127639781)) (node (node (lf 2214846487) (lf 119861129461846) (lf 2214846487) (lf 2214846487)) (lf 16711622837) (lf 14765695124) (lf 16175177961)) (node (lf 56628540137507) (lf 1564735) (lf 122610245099727) (lf 3260685))) (node (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 15369674949) (lf 136905372803301)) (node (node (lf 101715094446217) (lf 136351522422836) (lf 101715094446217) (lf 101715094446217)) (lf 103915996881045) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 14966841503) (lf 2064508) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 8120885273) (lf 1711436585126035516)) (node (lf 12416508069) (lf 106115691405471) (lf 6913024067) (lf 3277089))) (node (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 127008023109831) (lf 13355929156955920744490)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091735) (lf 16040730831) (lf 110621361578709332567638062)) (node (node (lf 2886000675) (lf 139653681234026) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 122060556427418) (lf 17114833145)) (node (lf 1044936280432230564) (lf 9371810785588751548574) (lf 59930162520101) (lf 3178801))) (node (node (node (lf 954862087519248530) (lf 3441021) (lf 954862087519248530) (lf 954862087519248530)) (lf 16174686381) (lf 127557309071496) (lf 1941613)) (node (node (lf 6241361941) (lf 126456722931776) (lf 6241361941) (lf 6241361941)) (lf 66524816023605) (lf 6107603027) (lf 140203773452495)) (node (lf 55528894341157) (lf 139100906021045) (lf 139103053766813) (lf 3162371)) (node (lf 102816082649251) (lf 12953559201) (lf 1062977070777794724) (lf 3522875)))) (node (node (node (node (lf 147339658756124) (lf 3391835) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 55531042021443) (lf 66528037642343)) (node (node (lf 963870386017198226) (lf 136349643374616) (lf 963870386017198226) (lf 963870386017198226)) (lf 6863008549520194945170) (lf 6241755211) (lf 139104127639725)) (node (node (lf 4228112411) (lf 131955757547606) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 1761367) (lf 811059)) (node (lf 11745419427) (lf 35738356211759) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 5570256915) (lf 3391851) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 56630687883331) (lf 16712016101)) (node (node (lf 828746454143238280) (lf 105565330604086) (lf 828746454143238280) (lf 828746454143238280)) (lf 846776247694688404) (lf 1695823) (lf 69826572574827)) (node (node (lf 1297054836638056472) (lf 131956697071716) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105015911276699) (lf 51133398278219) (lf 16980353213)) (node (lf 11879637129) (lf 140200686117047) (lf 15504023779) (lf 3309861))) (node (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 13356277897) (lf 131407546245291)) (node (node (lf 120407194820755) (lf 125356808634426) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530070) (lf 14966972615) (lf 132507192090831)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 1810525) (lf 17114800321)) (node (lf 1044936280432214152) (lf 1581121) (lf 13134568224772871192612) (lf 3375413))) (node (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 10537361557) (lf 138551351017536) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 5839151123) (lf 8855513644349823500462)) (node (lf 12148056227) (lf 106115557138589) (lf 995415378645057692) (lf 3227907)) (node (lf 837765199746654370) (lf 4765294659) (lf 61029808136231) (lf 3522881)))) (node (node (node (node (lf 13691617436) (lf 3318163) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 13758931139) (lf 15638257893)) (node (node (lf 18143619768341) (lf 102266661453876) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 7315628109) (lf 139104396091597)) (node (node (lf 10805829783) (lf 125358956118106) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 122609976533143) (lf 2039929)) (node (lf 15503581351) (lf 69823350956063) (lf 1144036915530023070) (lf 3178773))) (node (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 14430036163) (lf 1974505)) (node (node (lf 50029859676187) (lf 1490998) (lf 50029859676187) (lf 50029859676187)) (lf 30239992635415) (lf 7449747535) (lf 62129856897071)) (node (node (lf 105563922088092) (lf 128658296356966) (lf 105563922088092) (lf 105563922088092)) (lf 855787295844221082) (lf 12765570287955625001034) (lf 210015244632126)) (node (lf 12416491657) (lf 105015911309471) (lf 15772475619) (lf 3227943))) (node (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (lf 1369155863667154988) (lf 15638077637) (lf 131407411962059)) (node (node (lf 981871590655615122) (lf 136351925076026) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 1712209) (lf 132507192058031)) (node (lf 11476983971) (lf 68723570810925) (lf 68725718605853) (lf 16980517057)) (node (lf 10994520702001000833058) (lf 11806208975238511067168) (lf 125909316706469) (lf 3522869))) (node (node (node (lf 10256777031044749778962) (lf 3506559) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959873587) (lf 129206375243971) (lf 68727060930605)) (node (node (lf 12684894365) (lf 1736788) (lf 12684894365) (lf 12684894365)) (lf 12953526455) (lf 1744981) (lf 13577312605488510992464)) (node (lf 125906229436579) (lf 139100905971885) (lf 1826911) (lf 3350935)) (node (lf 1417261) (lf 5033746499) (lf 131407277777095) (lf 3162439))))) (node (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (lf 4094042157) (lf 15235326147) (lf 1071984270166999206)) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 129207314768067) (lf 139104396091627)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 12544200348022960848916) (lf 16175194345)) (node (lf 1026919682631049378) (lf 9298023808194401632412) (lf 69825364451359) (lf 3178765))) (node (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 125908377182403) (lf 16712016103)) (node (node (lf 84122774184073) (lf 126455917625396) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 1917034) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 122060220711062) (lf 208915598770268)) (node (lf 127005875364007) (lf 69823216672799) (lf 6778806339) (lf 3244315))) (node (node (node (lf 29138736029715) (lf 3441009) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 118211393151171) (lf 13355938164705535475786)) (node (node (lf 10404368998033204142098) (lf 136351656640566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107957927) (lf 14027448523) (lf 69826438291535)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 121510733373595) (lf 17114718399)) (node (lf 15637815433) (lf 140200551833759) (lf 8634112179769926238370) (lf 3260715))) (node (node (node (lf 810733705035423890) (lf 3375485) (lf 810733705035423890) (lf 810733705035423890)) (lf 16174686383) (lf 1044949476048404616) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 119859653066816) (lf 6241361947) (lf 6241361947)) (lf 66524816023607) (lf 16174948557) (lf 131407411994799)) (node (lf 8338730055520019054755) (lf 139101174472891) (lf 139103053766869) (lf 139654890127552)) (node (lf 102815948431523) (lf 12953575601) (lf 1062977070778040484) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 1017924579749298371) (lf 1908841)) (node (node (lf 118209782210711) (lf 126454038577176) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 1053962173263995074) (lf 130307900350669)) (node (node (lf 4228128799) (lf 1753174) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 14295793812) (lf 16175177937)) (node (lf 56628540203047) (lf 35738356244535) (lf 140202699612375) (lf 3293453))) (node (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 125908377247941) (lf 16175145189)) (node (node (lf 6789122479188201341064) (lf 138550545711156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 8191210140627843104918) (lf 2080894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 8120868889) (lf 1711436585126035516)) (node (lf 11208532105) (lf 140200686117051) (lf 6913024035) (lf 3178789))) (node (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 1035945575865442498) (lf 13355938164155175485482)) (node (node (lf 120407060603027) (lf 116560715481146) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 13893198023) (lf 110621361574202983892762670)) (node (node (lf 3422871587) (lf 136355548954736) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 999920078253801626) (lf 17114833137)) (node (lf 1044931881714614408) (lf 9371810785588751483038) (lf 13134568226422340206660) (lf 3211569))) (node (node (node (lf 954862087519273109) (lf 3473789) (lf 954862087519273109) (lf 954862087519273109)) (lf 16174817457) (lf 1663051) (lf 62129722712165)) (node (node (lf 6241624093) (lf 128655746220096) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 5704933395) (lf 140203773452463)) (node (lf 1315079681447600162) (lf 139100906021037) (lf 139103053717709) (lf 3187075)) (node (lf 129204361715875) (lf 12953460897) (lf 1892455) (lf 3350935)))) (node (node (node (node (lf 1417373) (lf 3440987) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 55531042086981) (lf 66528037642341)) (node (node (lf 963870386419859607) (lf 138548666662936) (lf 963870386419859607) (lf 963870386419859607)) (lf 1482805) (lf 5436448837) (lf 139104396091621)) (node (node (lf 6375596055) (lf 136353804124246) (lf 6375596055) (lf 6375596055)) (lf 16711622809) (lf 6376054855) (lf 203416228479026)) (node (lf 12282290339) (lf 35738356211743) (lf 140202699579599) (lf 3244303))) (node (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 56630687948871) (lf 1908965)) (node (node (lf 828750302635278472) (lf 116560447045686) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163456660) (lf 5436465227) (lf 62129856929839)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 51133398278171) (lf 139104060407996)) (node (lf 15637815463) (lf 140200686117039) (lf 15772459235) (lf 3326245))) (node (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 15638077639) (lf 130307900334283)) (node (node (lf 120409073901723) (lf 126456320278586) (lf 120409073901723) (lf 120409073901723)) (lf 828762948696850582) (lf 16040714439) (lf 132507192090799)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 68725718605909) (lf 17114734785)) (node (lf 1400875) (lf 35738222010417) (lf 13134568226422339960868) (lf 3391797))) (node (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 12684861595) (lf 139650862661696) (lf 12684861595) (lf 12684861595)) (lf 12416639157) (lf 6107586627) (lf 9372026984762365821102)) (node (lf 15369281699) (lf 139101174472885) (lf 1135028616763703452) (lf 3260675)) (node (lf 1053937981860438178) (lf 5033730115) (lf 13208364209916567371846) (lf 3547567)))) (node (node (node (node (lf 385055) (lf 3342687) (lf 385055) (lf 385055)) (lf 12684992677) (lf 14295802051) (lf 15638257893)) (node (node (lf 1677910037) (lf 105565196386356) (lf 1677910037) (lf 1677910037)) (lf 11363464596172608782372) (lf 14027432139) (lf 139104396091565)) (node (node (lf 12819112095) (lf 136354072559706) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 14899929286) (lf 206716307046456)) (node (lf 15503646887) (lf 69823216705591) (lf 1144036915261587614) (lf 3227925))) (node (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 15503777987) (lf 2040041)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947558) (lf 5302214727) (lf 69826572574799)) (node (node (lf 105563922088088) (lf 131956831289446) (lf 105563922088088) (lf 105563922088088)) (lf 855787295844155546) (lf 12765570287955625000986) (lf 210015244501054)) (node (lf 15637880997) (lf 140200551866551) (lf 15504007363) (lf 3309863))) (node (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 14027366537) (lf 131407411962027)) (node (node (lf 981886983952629915) (lf 138550948364346) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558581) (lf 184723389923404) (lf 140203907735759)) (node (lf 12013854883) (lf 68723570810909) (lf 68725718556749) (lf 16712081601)) (node (lf 10994736874783114616866) (lf 11806208974138999439392) (lf 130307766132933) (lf 3359031))) (node (node (node (lf 87421443301523) (lf 3539327) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 14832378013) (lf 125358553464916) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 5704933397) (lf 13577312605488510992432)) (node (lf 12148121765) (lf 139100905971869) (lf 52232909938767) (lf 3449251)) (node (lf 3020251173) (lf 5570617411) (lf 131407277777063) (lf 3211591))))) (node (node (node (node (node (lf 141841429446674) (lf 3342673) (lf 141841429446674) (lf 141841429446674)) (lf 7315267629) (lf 13624729795) (lf 1044962122311188646)) (node (node (lf 118209782161559) (lf 116558433779736) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 981897982156300482) (lf 132507057873101)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 121510330671253) (lf 16175194321)) (node (lf 1368103) (lf 9298010295745849426076) (lf 69825364418591) (lf 3195149))) (node (node (node (lf 13825851550) (lf 3457381) (lf 13825851550) (lf 13825851550)) (lf 3288719403) (lf 14295867589) (lf 16712016103)) (node (node (lf 101715094462613) (lf 128654940913716) (lf 101715094462613) (lf 101715094462613)) (lf 99517816152213) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 12819095703) (lf 1966192) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 8120885333) (lf 208915598770236)) (node (lf 1035927981531652258) (lf 106115691405495) (lf 6778806307) (lf 3277083))) (node (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 127007486173379) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957911) (lf 14027448519) (lf 69826438291503)) (node (node (lf 3422855203) (lf 136355146301546) (lf 3422855203) (lf 3422855203)) (lf 68723839311931) (lf 122610245001371) (lf 17114587327)) (node (lf 15637880969) (lf 7084410014100092207262) (lf 1876069) (lf 3309867))) (node (node (node (lf 954848893111279762) (lf 3391869) (lf 954848893111279762) (lf 954848893111279762)) (lf 132504104607919) (lf 127556637982856) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 1572928) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 131955422773452) (lf 140203773485263)) (node (lf 1351717) (lf 103916399665325) (lf 121510733455517) (lf 139654621692096)) (node (lf 129204227498147) (lf 12953575585) (lf 1044961022799544484) (lf 3391803)))) (node (node (node (node (lf 13020446866) (lf 3424599) (lf 13020446866) (lf 13020446866)) (lf 11879686315) (lf 1613893) (lf 62129454243941)) (node (node (lf 819742003801809042) (lf 128653061865496) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550824099) (lf 1679437) (lf 130307900350637)) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (lf 12953526425) (lf 120960574849172) (lf 16175177905)) (node (lf 1324087980348203042) (lf 35738356244527) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 1026937276964839618) (lf 16175145189)) (node (node (lf 720660063086346376) (lf 139650057355316) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163571348) (lf 15906611405) (lf 1957999)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 1794139) (lf 16980484317)) (node (lf 15637733541) (lf 106115691372719) (lf 7181459523) (lf 3195173))) (node (node (node (lf 10182981046451145187346) (lf 3424627) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8781505959783715651750) (lf 14027382981) (lf 131407546245347)) (node (node (lf 120409073885339) (lf 117660227125306) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 14966972619) (lf 132507192090855)) (node (node (lf 6644097059) (lf 138554572243056) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 120960977551514) (lf 17114833089)) (node (lf 1044936279761125512) (lf 9371810785588483047582) (lf 13134568226422340206628) (lf 3309873))) (node (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 58829979639883) (lf 68727060930667)) (node (node (lf 85837127663781805736280084) (lf 131954281152576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023577) (lf 6107619411) (lf 9372026984762366017742)) (node (lf 1315106069726666786) (lf 139100906021021) (lf 139103053717661) (lf 3195139)) (node (lf 129205167055019) (lf 7121298999747529801888) (lf 61029942616103) (lf 3408193)))) (node (node (node (node (lf 1679517) (lf 3490139) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 1459212463857246274) (lf 132506789404901)) (node (node (lf 963870386419851410) (lf 139648178307096) (lf 963870386419851410) (lf 963870386419851410)) (lf 33538930286643) (lf 6241787981) (lf 132507057823949)) (node (node (lf 6375858207) (lf 139652339056726) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594008) (lf 6376054807) (lf 1859763)) (node (lf 15503515811) (lf 69823350956087) (lf 140202699579551) (lf 3293455))) (node (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 1468220762757849154) (lf 16712081641)) (node (node (lf 828750302635262088) (lf 117659958689846) (lf 828750302635262088) (lf 828750302635262088)) (lf 1499191) (lf 5436465223) (lf 69826572574823)) (node (node (lf 106113677893785) (lf 138553766936676) (lf 106113677893785) (lf 106113677893785)) (lf 102816351084699) (lf 52232909905995) (lf 2089087)) (node (lf 12416508041) (lf 140200686117023) (lf 15369789635) (lf 3162407))) (node (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 1369129474381430828) (lf 14027382921) (lf 130307900334251)) (node (node (lf 120409073868947) (lf 128655343566906) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 16040845519) (lf 140203907735783)) (node (node (lf 12013838499) (lf 139654889193596) (lf 12013838499) (lf 12013838499)) (lf 68723839311917) (lf 51133398294557) (lf 16980582641)) (node (lf 58827831894059) (lf 11806208975238779568176) (lf 128108474425541) (lf 3424565))) (node (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 129206509478091) (lf 68727060930661)) (node (node (lf 14832345243) (lf 117661971955796) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 6107586579) (lf 9372026984762097385646)) (node (lf 99517413499043) (lf 139101174472877) (lf 1135028616763637916) (lf 3293443)) (node (lf 1053944578930204834) (lf 5570601027) (lf 13208364209916567371814) (lf 3195205)))) (node (node (node (node (lf 148439304618014) (lf 3514795) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 15369543875) (lf 136905372803303)) (node (node (lf 2214797333) (lf 116560312827956) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 13758980293) (lf 139104127590605)) (node (node (lf 14966595743) (lf 139652607492186) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 14899929238) (lf 16712016057)) (node (lf 100617059360931) (lf 69823216705583) (lf 1859683) (lf 3277077))) (node (node (node (lf 12013756563) (lf 3309935) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 14430101703) (lf 1925227)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947542) (lf 6375989319) (lf 69826572574767)) (node (node (lf 105563922071704) (lf 136354877866086) (lf 105563922071704) (lf 105563922071704)) (lf 846779546229620890) (lf 12765570287955624935450) (lf 1720444884026638398)) (node (lf 15637717129) (lf 140200551866543) (lf 15504007331) (lf 3162411))) (node (node (node (lf 117108525703317) (lf 3539321) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 15637979273) (lf 129207851638955)) (node (node (lf 981886983818403986) (lf 139650460008506) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772813337) (lf 14027448525) (lf 140203907735727)) (node (lf 15235080355) (lf 106115557187765) (lf 68725718556701) (lf 139654890193136)) (node (lf 96218878664867) (lf 106115691421881) (lf 128108474179749) (lf 3408183))) (node (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 12684861589) (lf 126458065109076) (lf 12684861589) (lf 12684861589)) (lf 12416639129) (lf 51132995624981) (lf 13577312605488242360368)) (node (lf 15369347237) (lf 7084401006900703232156) (lf 69825364451415) (lf 3482023)) (node (lf 4094009387) (lf 6644392003) (lf 131407143526567) (lf 3342663))))) (node (node (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 15235342531) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 1245208) (lf 118208171532435) (lf 118208171532435)) (lf 12550856883) (lf 1053955576194228418) (lf 132507057873069)) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (lf 12416622745) (lf 14765695172) (lf 16175194289)) (node (lf 56628003266595) (lf 9298023808193998979228) (lf 12913148743045081579550) (lf 3244301))) (node (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 15369609413) (lf 1908967)) (node (node (lf 101715094462601) (lf 131953475846196) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447573) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 14966579351) (lf 2031736) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 5839167513) (lf 208915598639164)) (node (lf 11879637157) (lf 106115691405487) (lf 7181492323) (lf 3522845))) (node (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 127008023044291) (lf 13355938164705535279146)) (node (node (lf 120407194837147) (lf 139650191573046) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091751) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 6644080675) (lf 138554169589866) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 122060556427466) (lf 140203706269886)) (node (lf 828759099600830600) (lf 9371810785588751548590) (lf 57731139264549) (lf 3440943))) (node (node (node (lf 954862087250813074) (lf 3416479) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953460909) (lf 127557309087880) (lf 1071985919098699946)) (node (node (lf 6241394717) (lf 125357211287616) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 5839167571) (lf 140203773485231)) (node (lf 55528894275619) (lf 103916399665309) (lf 139103053766861) (lf 138555110064320)) (node (lf 129205167038635) (lf 12953559225) (lf 1062975421309026468) (lf 3440955)))) (node (node (node (node (lf 1253513) (lf 3359067) (lf 1253513) (lf 1253513)) (lf 11611234469) (lf 55530505150531) (lf 66527500755045)) (node (node (lf 963857191877664914) (lf 131951596797976) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550824083) (lf 5167996997) (lf 139104127639757)) (node (node (lf 2080595991) (lf 128657222615126) (lf 2080595991) (lf 2080595991)) (lf 16711688377) (lf 120960574849172) (lf 8892402629997261095088)) (node (lf 1324114368627269666) (lf 69823350956091) (lf 140202699612367) (lf 3162383))) (node (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 1630279) (lf 16712016101)) (node (node (lf 828750302635278484) (lf 102266795671606) (lf 828750302635278484) (lf 828750302635278484)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 62129856929895)) (node (node (lf 35736342749213) (lf 128658162139236) (lf 35736342749213) (lf 35736342749213)) (lf 105015911276715) (lf 52233044189259) (lf 16980484285)) (node (lf 12416589991) (lf 106115691372703) (lf 7181459491) (lf 3227941))) (node (node (node (lf 86321931657363) (lf 3473779) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 15637995717) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 1523770) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530086) (lf 16040714443) (lf 140203907735787)) (node (node (lf 6644129827) (lf 139654083887216) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 122060489179290) (lf 17114800369)) (node (lf 1044936280432230536) (lf 9371806279240076607646) (lf 13134550210374361710628) (lf 3326257))) (node (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 10805813403) (lf 136352327729216) (lf 10805813403) (lf 10805813403)) (lf 11511308769138242404376) (lf 5839151171) (lf 9372026984762366017710)) (node (lf 11611185315) (lf 106115557138605) (lf 1135028616763703500) (lf 3219847)) (node (lf 129205167022243) (lf 1597507) (lf 61029808365607) (lf 3440961)))) (node (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 1459221259950268482) (lf 136904835916005)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 31339638579237) (lf 6241755205) (lf 132507057823917)) (node (node (lf 10805829787) (lf 1785946) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 12617996332616565440534) (lf 1851570)) (node (lf 12282355879) (lf 69823350956079) (lf 1004422578034032798) (lf 3326223))) (node (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 91277957943850287122169894) (lf 13893165251) (lf 16712081641)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (lf 34638441930791) (lf 6376005711) (lf 62129856897103)) (node (node (lf 88521290514584) (lf 139653278580836) (lf 88521290514584) (lf 88521290514584)) (lf 855787295844221098) (lf 52232909905947) (lf 210015244632158)) (node (lf 15637880999) (lf 105015911309487) (lf 15369789603) (lf 3211559))) (node (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (lf 1369155862660497452) (lf 15637995657) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 131953878499386) (lf 837756402579759250) (lf 837756402579759250)) (lf 855784546461073558) (lf 8781650092566125297862) (lf 132507192058063)) (node (lf 15235063971) (lf 68723839311901) (lf 68725718605901) (lf 16980582593)) (node (lf 58827831861283) (lf 11806208975238779568160) (lf 130307497681061) (lf 3473717))) (node (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 120410282221763) (lf 68727060930637)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 102157552558725185994768402) (lf 1974385)) (node (lf 125905692565667) (lf 139101174472861) (lf 1135028616360984732) (lf 3326211)) (node (lf 1053944579064422562) (lf 6644342851) (lf 13208337187768711561254) (lf 3342661)))) (node (node (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 117111747289283) (lf 16175145191)) (node (node (lf 3825410069) (lf 1474612) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 14832738507) (lf 139104127590573)) (node (node (lf 10671579287) (lf 1867876) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 14430027926) (lf 16712007864)) (node (lf 127005338427555) (lf 69823216705567) (lf 6913040483) (lf 3227927))) (node (node (node (lf 801725406134829203) (lf 3375473) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040468655) (lf 15503843527) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 128655075131446) (lf 50031738707987) (lf 50031738707987)) (lf 11437233557518980268054) (lf 7449731143) (lf 69826438324327)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 122610379350219) (lf 1720444884026638398)) (node (lf 12416589961) (lf 140200551866527) (lf 15772442819) (lf 3195179))) (node (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 127557309087940) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 132505178595533) (lf 140203773485287)) (node (lf 12013887651) (lf 106115557187757) (lf 12839352759550854397980) (lf 1144052860462170304)) (node (lf 102816082665643) (lf 12953575613) (lf 130307497435301) (lf 3424567))) (node (node (node (lf 118207768879251) (lf 100065759117336) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 129206509461699) (lf 110016382146554406048989228)) (node (node (lf 14832345237) (lf 128657088397396) (lf 14832345237) (lf 14832345237)) (lf 16711622839) (lf 6241820741) (lf 13577312604388730732592)) (node (lf 15369412773) (lf 9298023808194401697964) (lf 52232909938719) (lf 3547567)) (node (lf 7315234859) (lf 13356277955) (lf 131407143297191) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p2440093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4642c8822969f0e545a54b4d8cba153a5a5c271155e0b6c5a44a8385fe2a0c38f4aff8cea298457f8722969321a43ef82bc968f01641564b45801200e45644b438b7229525a0c7190eb92cfe32e833e967b00f406b4b3b84fe1c5a59cc26f13852cde18683ec966b00e419c4b338be62cc6217851a9423284439b4b2f85221c5a584cb090a392cb63068a6115c21cea595c6230e3d2ca60ca8602964f28c4513ca270e352c961c482ce9647284438d4845908e2112590c2810e2d2c7e1428716963b18ac5334b1b8b6205fc30d85e496330e3c39c4b178b4217324edc2bd13b60aea3c9c79300392c5633687229627002406a8ac89623106c2854b0f8ac62562586c85512e12c2e20d840a961301b415e4b07890626b419a854e960b186c2f04b0386521992580c3490e4d215e4b6867510ad2bfe4fe88628fb321b43ec829a90df21bc41fc871107d2bf6140833895f72a243934af995121cda57bc8570e352bd6282846095e71abc2d385f293eb17044fa4af184e20a6a577c05905612bb656b871695d7196c19f4ae98cd2172a573c049053d2b961ca8a8705762b8e43a87df90b21f7a570c875105721644154adf810a0bec0594add8b72197a56dc08501652b662cf81890be92b5e00380090b852b56217846095a71ac439b4ad187121cea567c2ff05a52b360d08608959706843024ac9890e153a3f8c5c30e2d1dfe3bf87f0958f1afc2f94ac584f20af24bdc97b10452b0e17b827f05552b0635f85f4957f15e42a347298cde1ca255ec07315770e2c15e4ab98cde1c9255bc5a10cd6184c2e5476d90c21db23c8c79100392ad613882bc951f1afc5474ab3808e0a72558c34307ad26be174827306860a6a3c1c7830021215e4be88568ed71dac4d74aaf86a61c9a556c04905391b1e00e86c70f2a206441e438188021274216437f8702004c1bf47818e4e218c3c0886f13252aae01d808c9553066c0e74a1786ee285a553c6d9154b067c3014aa385f20b3a548c44915212a86254842c937f16c42f2482f8ad226fa29ac72910c61e0441788490c8614d43894a9f86e60ab254ec43f0c012a6e30f8602953310742f24a978322073254ac19305a52a4e380860095231b5c3004a8f872a1ce2546c5b90c012a2e3918a89941e218a543c3950e75203642c880c901721c44054a8593fa207a541c6370ec52a062d9871694a312dc5284a7f85020d74155481b860209ac1f6479790361de600e87790f2d29f61a4831c94f71c543304a798d861cda53bc271053d29d606a833e94e71a5400c4a71941e207a537c2ff14db18ec38f4a6b86a60a8e1518a6994c61c9a533c4290bc1293e34c8a4e94cb0ec450e4a6392f61f52530c6b514bf167c2f94a5d8b3e17da52dc59f0d6a18342fa4a37874a28da52cc19b0c05295e14383bb06712956220860094a7091c0124a5189721cda3e9c8670fa520864338820949f1a6c00c4a4d8c760c3c38f4a4b92e21ad45094a49884a141a3bdc77b10ad291e3e487a190be1e82522c63b1429290e09483cc94831cec2608738947f0a1c1b18338947b19d430689fa9477120c2a64a3986d20ce251bc28705a128d62158018946709fc17b82d094630d143934a2f8b1228b6240854e94571a7c00c4a298e4e289e42a8a2590ce2192511ca0f0fa128863ed87d0943f0eac4cb4a1d84fe0bc41684a1b8b1a148a50cc4830a9d1f663bf87d8942f0dd400c480990ce202250ac3090e3d284e39c8a1190a6283e438886e941b27f44294a0b90ae21644214a098b16148a3dcc8510f711f8e3c087e2940f11043024a05885e17ca4eec9dd0fa5280e13f82f705a52806220851e8f871e9441d87c293ff09cc1a4829a93fb21c441349fb8b3e17321b7c36f003127e62f285e309561a5c00c49eb89a627aa4fbc6eb09a600924fac1ef0ccd27ce2d0866b0c8927c6366866693df1684337864293db1684337898f0c86218c438882e93d7092c01249e98d5e24824f3c32b0a9127960ef833a93c716f438b49e18b6e1c5a4efc82113bb219c42a49db80ee01d44c149d9910e012444f482d908e20b24ebc1650bcd275601d871693a70efc2ca874693a3040419c49cf867227360948548904b03542a4477d8efa20924e5c0730579272628d8958938f141c4ac49c58e5a197a4e1c5b90e2d27062128958934f00140b489a6937f159c00c49bd86da26724ddc28d13730a3c00649b78cc2199c10f89b5894200624d9c4390a3d1e463c8878580221dbe3b7878493631abc2fa49af8ed200124d6c5bf090619924d5c5c1001926a600289a780221da442f8782934b214c3edc8710fb5268e30985cc9343107c283499f8802141a4cec6910d1e00624cdc4811333163c2a3499785020d7419c49958e2a25ba4c9c39b0e71264633a898f86a61c924c6c4410a35262e17488e4931310dc4c3c47d081526162c98958930706240c58981800a00743b688610f2125fe3c8801c92fb1c8c4bdc77b10d125e6389896d109221c442949778806100432f497585fa02ca4b9c0850a3d25c6308871a92df066c302496d8c261c6a4b5c0590a1525a6211850a92cf017c285496585d222c24b1c95912c310a4283495f92ba22c4174889692bb0b7c171889a92b7256c499893d0c1a252a4adc95b125a1844498495b8c1e184c49d4959924e23e44abc5251215) (ReplayFast.packedGroup 6 0xfa650cc9b0a99327e091854c993b06741674c9b81e200d40314c9981e214321a3c273068d325e30c8a5497871a243994347868e2f0a64ac4990f092ace13983471565324e1a5872503fe0c6a626c279189932462d88a66991f03ec05a48178aa214222afc55f0eee205a646ca2518b9322e4bd872499130214168851f05120a2c28383ff0019321e31f81da990b10a42f44c838852142a640c509120513de21185068007000400184f68c8319040ed4c7f8c3e295263ec6bf124531ee49286b1124531e62d985e298ef05640f84c5d8fba21cc15e8c5d0e7531d6479838b118d31ce05b854887ef0fdc3f94c41857a08cc620807898e316e433047c381861f0c0ed4c6f8b8207943304c6d89ce1c4a635c04b053918562d886150bc531a6020850898cf13345b04c658882187c631c6cd0c01318649086b51249317e145871698bb15e4036851c98b713d43b84c59810a147262bc5ad18ab13cc3f94c5386860a72508ca110e3531464c68a0114aa13540938598989f02141684c4d87360af2625c8730e6d31262d886170c01311e2d885e0988b0e7c1ce8790817f02fc4d44c4384e61fca620c79f0f2530fe3f98872987b24ac48b857d121530ee13c82ba987307843314c378a160ffc28f4c358b2630ce2ca80249863131c268846694e707bc5394c2f80c20dc41564c2d917e19bc45d4c2b823a04da614c6a3003210ac2f34c27833e1822612c1ef17961982611cbcb0cbd308601184cd183f199c40881f0983b187c3004c1b89a213342054c19824e024a60bc4d108952b062d38ac098172dfc6054c15871e0e6c4584b7f8e76301c5bf4c0f981e2524337893698271abc3214c118246035a607c949181224da606cb630cde172a605c8c9150e22ba604c5a10b95217e42f89430cde24c2603c39b0e75301626a86f51807007c2cd4c018b822ffe141871697fb1c0c384865e97f716fc38b4bf7824e023a5fac41b08c129864288926947f049c04a49e98b761802438c9e91245219e14188618e2e055c155485f8cda19d4497485981ae1532428c90b0a52221a427c84d0aea141a426c50b01fe141a40cc5611031212e04482d09093100420f883b8cbe2044355481d895612b428748198a7e15944088018902b120c20548118cbe084c333480f84e22fda403c60d14c11fae1d28a3e847308e45fa40118fd60042002c7eb00091f3e3f587ce8f671fac3d9401d903200723bac8190ee91ffe40c87fe8eef20ec3bb477390761dca3b8c8510ee11ebe42887ae8f3f21443cf479b90a21e6a3dfc8610f7d1eb643087ac8f7b217c3de47b590be1ed2389c8590e251fce433884a8fd3219c40847e590ce1f923c6c8710f191f1e438880e81db1fcc07647a78fe61fa23cac81d10291c4e42687128f1b21243894789909e1c4a27bc80709ed08de3e3823681db1e9c076401d8f2a0072008c78d00211e1e3c380108eef1e2400840058eee00123bac77500091dce3b980048ee31dc40024aff8c1a2bfa542c59f15092bb601e8aec92c71c644b14b718b3e2dc25e9c5b317a52df61448b7c97f30c4c5d74b6f85f62dba51cc28114712a9e2de8aa693e316e44f84bb5841e2ed25cbc301172d2d8624e8b608ed3167c2d485ab000a05b43b4885f0f552fde388827b02d617325fac20d04d92fce1438b8497e304042bb8bef802e0e1a5f6c4810a8d2fae240866497d313742304be788921822571c2bb15c61ce25f2c4810b721b8432f4be3801e119a5f0c48109ad211e21e851a906b211c41a4bdf8356118a5eec00f01692f6e0be801897b3195c2a647d590b21f52418c86710612f5e1878bac97ab109c2f44bd38d16197c24e85e097a311044ac4bcf90ca21525e6c12306712f2e342868700312f2633486fa978f079c19b478f8f1e00725e2c21303e508d61ad8726846708d411982ba808f011c1ad829c978703a414e478b802220643c540cf819e00325e0c66d0e492efe4dd87168edb1db40024bbd84aa1dbe008876f0f9529ee53d8336977708a411382ba977307b419b4bb780820a723fac8610fe92ed60a981829767003c05544b989721bfa5d8c15b02b20cda437c86f0df52ebe00780b2975b18cc38f4bab8c7625625d4c00f08d12e9e21d860090cb219c4328724974b083c19b4ba38a2225625d0c4c70a352e7e0c485ab0be92e7635f8736973707bc19b4b9985020cda5cbc17f14fd2cd61478b34972b10e428d4b93826a02d25c8c58b0e8d03be08b80ef026d20fe20684d908c1209e41f8826971f11fc2054b8d89da23da5c5c6fb0e4a2e265128840970f109c2f04a73867e0cdc07989b68d471a5c53946a18d42005c35147f990be1fe25c2c19b059d2e0e13c839b06392e064c9873916ff0e3c4584b7d83420b5a5bdc01500261a925bcc43f0c090f2609281290a390f1e1e4801f078d2b2e2de8aca96ef277414d41bb8ada15ac00c41b9837606e42344b7587ce0f7c1674b73802a005c1be4b718c1e1c6c50685f696df0ebc04082d096db23541a288ea96d709e41c582ba9097212c3894b6982e6178a5b3c27304e222ba5b2c1250a452cbe0058b2e96c7167c2d089388f1f217c3c74b618802121a542c5f3150a172a5afc74716bb0eac3b34b5b84e60a6a5acc271139525f633787229047172c4be882296af21a43914b558c1a172a5a9c2870e2d)) (q (ReplayFast.packedGroup 6 0x17c18382ae9c0f15443914e0586921c92701c50900661472700c3130e3d37fe1ca8d7e9bfb18643014dfb862629b26fcc3690e65281650284609bef07bc3304df580be0ac26f9c85b0e3537c60c982ce9bdf001c0344ac587162b1257fc30700be2f721edc8210fa62bfa114c3d707b608a412b4ded84e20afa6f5c5a5028217326f4c3b115452a6e36a8a9a84631b1439c82311bc1379e20685ca9bcb20842e54de38012018a101c20304ad37862cf85f49a0b09fc6824cd185ee33426efc66f0b422ae42e683411bbb05941554ddb8c6e28526ecc0370e2d375e07383d69bab0d4c138829c9093108c4244dd38aba1c9a6e8c30b1655373e17182c09af309446bc4dcd8cf2094c37d4dcb82b20cfa6e4c2f91709371e36287389b8b0d1439244b7896e130437c49cb872a272a6e1c4830a8d25be30d896e880f101c2254dc1840a0f520dbc2d7036e0b42542c66b150936fe06a833c9b7b19bc2e64dbb8e2a0be41684db986a60a72411c675104536de3be886b132136d6201842c9b6703542a64db18fe61f744e54daf89da30fc6ac4dad83360bf40e74dab861a02ca6d4c0b5016600cc04a4da780be14226d2c4671a0e11a26d1c44b080e101432f4da186ee26725ccc3691731367e33586429b3b00240324d9b83de19926ccc28105560d9e1b283670031365e14185b71b2b0abc15585e30bca03f4255821f00311af611486bc9b27189450a4d918e461c9c33b834d0f0521e606681028f2b1e5443c4d8f895a040400c4c5b89e6316a6c6c6211b1706643014d89931a2804093808c9b0f0a0c6c2c2850019360e39c8a41021608ac4bf4d81850a16e4141800d0502307c2508401080a180458d86210d5520e600888390cfd1c462e4871093bf25b44ef8ab69a2b34542a44d7f84e20b6c15d4d7d81fa018a6bdc6af114935e612987909aef040407a833a9aeb15f439b4d738942121a6b8c49d090935be07980d695eb03fc57a85709adb083c0f84b7785be09c45bb871a9ad70c241564d698b7218226b3c3530e55269e2098411134d359617c83a517e5358e04582d094c7298c4ff4d1f8b721b8c68f4d618afa2b4a6afc5830e75357604582d69ab71afc39c4d598afa1cea6abc5a91aab16ac3b84d538a8e043626a865e8217042c086873a9aa308f41364d4f85f6021451b4bcf979e1c6a6a6c2311a99052e0a581410535353611383d489d709f427587f29a97009c4d44d4986d20ac26a3c5530e4d35161de8336869f0d3c14d820107a9350e0f6833e9a8314642304d3f8f5e05b269ec4bd0be534ee12583cc9a7307b41de833e9a6f0d4c1ea407784e20b6c1c98077057931ae1a88c6a95630b6c1c58ab09a6b1ac439c4d338e7629042c34d3199821c92089c3a3057a044c39d4ccd892e1c8a1acc359199934be1d1807105790f7615783dd056111c61f984709a5b16442a34d2b8be634a6416885b12e1349e3c688529a4b065c1d682d49a4705a41a7829a9a430e8411987389a3f07b43304d1d872a0aea68dc12902460cea2d1c5a30b4a1daa68ccaab0a3d046605a80b1023204e2657c465195e11a268bc78d10c53456266854c9a2704841e24d11823a04e258bc169162d1a2e346868b0031343e02f82ac9a1b005400986a8886710c421989809a170de41bd80189a1303342a64d0787fe112a681c2130679340619c8211067d282e37c8a0b0e3533d657e833d04862f12631c59d19d2172a592c2bd19ea0e4c3c74aff8b9a1c46388829a94a30eec19b4415891e10523c4c7890b95269e0b389a6904f061459247f58b72318a289c3590cfa1c9227fc5a504ea1fca1f8c6750b3e183435a8d010e721cdc08a882707e217cc5428aff105220ac24b8821144a210c4fd87250df203ac103878314a21e3a1f8c6b51a021cdc306859f0cea12f4681884310822d4451285cb0e460fc427f87fb0a2610d227fc4970fea13fc20a4d0585ee0b3a681c6b51a021cdc25e8739104e0454306859f0cea1be43c788011a06172c3be886b0e46125624a84da9a0712f424984da9a031ad4306859f0cea21d4439887716a220ac512884513f6172c52d87230e4a1bec1038141092e089c07587850f161f2c3d88255131e05aa67fc5510a0d209e35a860d0cea08c41148a5b104e1bea67ec30314fd33ee08f808c99f316ec67bc5bd001933d615e8231057d33ce0218277053928d6284850b020228d2678cc2f06dd33be00784649363169c4d84c1f8e2a307a676c58114f133ae366860299d310342834ce789d214ea672c03300c527764ee829c99c7050c0fd81da828f051c0b64aad8cea1be23d3c7a710d91e5e1738aac8b0f1e5c2c34ce1987e1ce266fc73715a61ad449c4cdd956e336e5388ad28f131df43c44cd9873a1af635e873894571a745154cd78b4e1fca66ac4db00222012669c66b0b95325e2d88c9699a3187438f4c9d85123272667c34b199b19e43924c918c323242665c5630a1133262b18960990f0174284414f829e321a663c7d5053932d62dc8cb4998b28943ee4cc38c5e178a531ca6316013306531829c997f18d438f4cbd8082205a65dc0b1016603dc09c4cb986222caa65bc18514b532d63118a5499670a2c144800c99630e3c39d4caf898a139264fcc9f0a8d32b64a285a1126532ae1448ca98b821c5a653c549194b326c2844ca38246) (ReplayFast.packedGroup 6 0x93c0e082671b323cbc66f8f4d8e36227c495891f05d20fc44744cdf90aa214c4108a0f19be303a7a5c94f128624c42d0873b1e9329c42e54f478e660d8c3b24f458702151c7a1c58912b13d0615582b1060e019279fc94d12aa25444a38cdd12693cf647d890711fe240466e89029e6f244c4868911156e243a5aec58f1e6e18ec5ae4f3b921623e479cc527110d3cde79b84731d913cde2a583270e653cc679888a89e6b05c471b8d15084a0ccc0668d99003207041104f33929a23c44a3893505d2277a798c897114e2294450895d13bd3cbe454893d128a24cc4a5895111de0d4c3578e229e5b033407e833c9e57006423d8c229e530a043308685179639ce1b38e729e4f049408f833e9e4b047c01c8094870b005400b8384941b183c6f08a0d0e353c8e0bf830105653c861358621039d35261408d489e3f34545b0854c9cab05c472a4f1d8c260ba451389909e3712a41b74f198c5a365278bc6df0e8d3c5638a82ae9e07259c02f8509095206ec6858f0182f60aca77dc083004937f62d88dfc817f02ec05f4edf88823b7a76dc0f301b539f661a898c986716c430c8e8497cf048c143833f179a08440f945238a46164c3a28741186616542c98b7d03462f9c38a82891e012f9e0d182d71aba14646134b7d851600940d18e7c8a47148c77d8b7d07820f0c7764b7d9df60a2c3a385ff1cf9148e5f387471e062df4782852297cf0f041e1874317ce3bb400685bb1db60b3430447a78f4e0c72789c34917813c460cb82d69e1f142c426806285ab065c16a49958c4e10ec4ca4f0d85fa3c1a785c6271d7d3c2613081c69db700942218eda9d7f1ba475f4f078786020416a4f05888e0032781c08b1db935766ae8e7d1dba33e4780cf01001935761e18d5c92df16c44b74f01888e182277fca01011233e277ece291b913bee04485229df333e43044ef78dc61b840124ef58dae1b640124ef38f5e1e1a778c4831d113bbe13f82f317093bb6224802497cf06842de80250dd22f9a775c27f05e60dc2774ca31063a15446394ee781fe0192772c6e50e8d3b8e13f82f31c613b862dd800c9dbf189c3034edd8dd21bac0124edb986a148a3dac43d0a4108b61dd87468283050411681fb0f693b660ad815503950dc60cd82d286df0dc41b74d4b8a12141c07e84ab003134de2a48547019a11ec00c47b5831e1ed40b64c95872a17bc2d48d4a840b0d4c3f7886910ea34dc1eb898f155e08146c180e719292f1e1b58bc69daf3b5c44182e310fd3b5e17682e511613b5644682ed11d5352e1a982db04e21ce443a887310f61f543ef8a250efe0aec15e8aaf131e0d3c14e814b01d212646a54ed3878239e2768c1730bc93b3e1a0886083d707ac0124d278b4e349a766c33d02420362765c36106be0062764c7331d8f0db41b580189b83003c53046c78e722904363420b84163702762c0d9003204841b581e3066d3b0e02985089d83187c36b8ebf887e181a75ec59f0c1e172a56dc2fd15b53aee34186629d7315942b080189d6f0abc0b8800c9d6b03ec2844eb385d225c2758c27305d2349e693897099e3017c6784dbd8b4236f2757c21b03053ab617e8c4e9d5708741584ea98b1e16440124d9582fe3652753c94f072a23b2752c395057933c668782af19e23a8e10d810107053a8610f821d05653a7e311845e9d3b26743304e9b803220bc23b85469c530b4c3028e290c052e265c486f89d33133c74bc54f1412151c74ac0f51c7d3a4e28e8e9180660232747c3bd066e09143a34bcd82522f32746cae11bc13a2e2b0854c9d13199432f824503e13a1e32f8e870cc5276e17189da9d0f170412181f09d0b10a44b085e10bca21342568e83843a0062651c715024e328a740c4cb080a121273fc6250c05281e3138a069cfb022416b4e7b851a003273cc6eb0e8d38fe08f8e3e9cef04a473ac1210a9139ce066833c9ce3049428e4e6f8c723892736c00f1b5139ae17288969cd30d146a34e678b42349a3dac7b50f5539960c4816a9cc7074c1104e61810e003272fc125007d397643989929cb701ec0064e5981a22df40064af995f21c8a72bc3f1114d2a8e0cb8aa29cab06540e64e539b8a2a246584e51913209e444b4e4f893e121a726c2db1575392e68b87229c9304941e24e478a9e151c07a80d69c8b004c2bb4e4391ae19d44684e418092383a71fc03901ad2d562cf8b549af7229c6bd88a29c7b23e42a989169c7738e42a7854701ea12942bb4e398986126c2724e378702153c2a38e3581ea12a42bb4e3381061472718c197059d38be09c813b01ee003c0584e2d81fa0e1a715c46508ce128c2164e29824a27aa713c00f03a1389600781ce981b09240124b59811614724e5c2e113952c5e31e8c0c90970b745ac46718ce22c5a377c28b10951bb607880188ae71bb401186ee8adf15bc00a85729c4719d45c54849880621226cfc5a11b3d308626a8c20958f169c5634d8d8db23632613c5bd184d366e2e08d9a9a4b1b7c6b4441585f234921f9c3f3082929461438a50829f07fc0a74c77848231da6b6c1531ad933ee01c8cfa9c4311942628468953b2a740124e1f80a600fa70ec39b1875386e1858bac9c330d4c578c2db15e1385e14687169c2b010c14f4e13850e0eec1674e11800e018a707c3491a61383602482dd0539382e3188e009c13))) (q (q (ReplayFast.packedGroup 6 0x153c06b8aed0c46187c3b343cb836612a42068381089e2a846da800911f621642a781290e8a29c4669859b00461d5c1e54cd38a3e1c5c1658757078d29c63a281290af229c401283cb0b121d647c04a71905e182c2bc824b048e18245ae823d04860e2466983c7142e08840b28a710e7621d45a885cf123d334e09480230b361c5c165851e90b306cc2548db51542113c1c08551071210343058cd31f4e04a47d780251e8618d431189291eea21627d7c63b0af23ebc31c8f3e9f5f091c12585510712182c30488590c72217a7d3c1b31e8b0e0455080091ceb23ec2a7485996ba1c8c434886316a2283c42c85cb1e89334e00488fb0e8a153a47dc0f50242035a0d9c8fb19a617547b78e7503663ebc0948f97083a00327d2c3670561334e6698e771cea3ebc7d281b308363e5c0064fa599a639d447d81b304960e9c1de82431ede3e947d3871501aa11ec19e850900ae00641b5863b0c721d7a7d9c9150a5222527d8c82500193ebe0d988fb1cea3eb64128dc300193eae171871a99a7334c73a4fa989aa00927d3c663066615327d2c24b12ee0032743c8730e7139d647d8e870baa3dbc0d98e75184204a40124e7591f63a1c2ea8f6f1cea3e7e5f680249d0f3e7c0d988fb1d0e39dc0128ef91a293e8e20d800c9f433be42a44f9f836623ec7438e770046092c4bb800d089e14247a980330a92147c3a2859a9b6f24cc4a989511b6e24f27b5c8bb05ca2222743c3811ed63e740128547184213546da80171d0d3e761258c391d0d3e6e5708d5a9f3320947c685469f2f00942668db295df0a145774f1391ba3c4c4aa48fb8c6623ea7cacf5512b13c4e4a4894f1e2622b27c9c36f05613e46139834306393e3e05682c9016932b601183c491f723ec0d98cad1e3d3e36200800c9efb09fc1574f5196ba24ac7b8887516a23df442f8f509f17231c16f88ac9f1316240124f858a36009404484430019023e01c808e9ee7235446888d913be235a79ec307055923ee47d8f1f02423be67a9850891f723ec669c38103661534656c0d5066232b4006496592ca230c16d88ee92cb25744b24cad88061c5a292c5791df23cf47b98cd30e7621d45a88f370a4a32b247dc8fb1f093e061c4860b1e7a189c7c04f8784fe2a7a7c2c3811ed600942a3863b1e853d966b7873291f7007c1c0854d11f6151c3a28023089e3d927c0cb5d19a73e0439d887516a23cdc2928933128a334c4a54f81922a14944a94f658b36147c71f80f30e6523ee1c0854d0a8e3e043a28f850c76117411e82470496113c1c4840d0c163be41f0862711f605940e34f53806a3d9277cc5791e7e217c77c8b5d1ea53be628f80391df13e161c085470e8a1d8a7c0c01f08ba008c22787450c6a3e141d683e107ca166c28f80391f0233ea7c2c7450ec13e067b280b49efb24d44a38cd312993de642f87249b6f0fc44a54859981e25522a5c015002e0e0a0d9c1b31cee00942a58f7910b236da7bcc5b70bba3df26dbc54b036639dc01283bd1e3e0c9c3998b610a8e15e414683a7071210347bc89e31f022d7430586371b6e24d44aa8947129a1cec3358f489b6f217c6db873b10ea21cc5a88a250b961c947c1c8e706a622826dbc937115a253c4798db7181d3e0638e88669ef3152c78f83270e6606cc73b8025077a0e9c3b04b2385c62c8a2a5c1b31cee009442c854b003e3de27bfc2df13bd3de600385091eca3c7a7bac85f1ef224d242cc5c11edd152e0d988591eea16dc2ee8f7b1efa009406981290a962d840f786610c3218ac37a4f7d851a091c0f481629ef70ef41df80249eeb21640d983810a8e18ec7ba4f79928e19ac4a64f75825200941de83a71eea1d827bbced70e353dce7b989529eeb1ccc193854c9ee724dc4a488f3129e231c17189de94e324dc4a485a114e1216631988589ee3318439c4f6f8496090c3304f6d8b16256242cc00b085a0e047b5801510b123ee5ae88fb14e315e42e7881f141e1cec49548fb91f6243449b852514e13dae09481210a95216600388589ed30f0c1e080249ecf0a247ad806102ea00627b2c0f101ad27260b88162836727240d98021000e345406b80f10a113d3e49a8f4f129929f61398a7c9e9f2adc4a34f4d8c12056c38b49c99e9a16dc2ee8f4f0996133466189c89ec702c405980f700d13d862d385f49ebf23fc2d388fc9eaf0ec43b34f4f9e9a17742db8cc3036626647a78f431ead3d7650b87329eb70dbc7acc2f105553d5e01080070a96035c07987330eb93d56227851a9e9f18ac7a6c1b300460084005800707121034305842d0702005400b80d71e9e0f2c7a686350c46152c2bc84d51d0e2d743ab892910be3d4e495873b10ea2d447a8c5cb123d3d360d980210702001c005842d002a035c7a64f4f8b1e152a7a6cf430a9506ce31c81b29e9716f470b43038606343a538c945126624f44a88d5b14e22c5a7a2c7391e6b24bc35f892c9e5f02b45304cdf86122182631c309055506ce31d81b296bb2d8c49785a7125906ce0d981c18b6e385a0d9cb5d1e8a345419983270382151423980cd00321204399828d081a182c3138f3502de0884127826703663cbc0b18c631e6622aa631c9251e9a217c42a882118c6247a0e0cf451a2a0c9c39980cd06662d742068d9b0a8e15e421280191e7e0e242bc860b10be3d2c313816f0442) (ReplayFast.packedGroup 6 0x24844678fd911c940f616780a505ad40ee33686faa07324e450850378072003263acc7511b940d61ca88c89aa712046a9503383c240c612e8220821b1204086502f84fe0bcc1554c218cc230346104feb8a9215342c78b609fcb0c6c08880c283b70c7c18e822f03b53f7e06380189f7f00940658ef7a0360062692c3531191309e03988869363248c4d8892097c33bcc0b541eb85e63f9209fc025184e003203ac1eb1f7e18e45f08021193e2d8423d8733142e1d940f58fbf17c2327c1c08ccb008200845b0847b0e660d0422e8a171a16113c08281b30c1616446928fc90a923fac08b811f01a2326c3568659001a227c0598717027e0b6417e826f13ba2364499893d1226230c477859f053a1f5c3e8882d0fb617d42f98e4d031601d421949dd93ba1c6a5f0cfdf03d63efc31c8ef7089e2f842128ccb1f423d747a987651a2a162c3a08ff3001a40567618a6097c33efc1c085471eda2f8277bcfdf03d63efc0d98be5202a3e842278ef71a4a166a7efcfdf03d540b671f851e956f2adc491502b917622fc4618cdd118140a632f82450cc9409e16f82eb10fd40964688993117507ae31c81eb0eb9407e80f86b51182301c46b501f91a6301c45e4f8182de071a5f0caa1085a0e0400a80170a9a327c71f8c11000e147c602859b145b198c01181f083d73e042278fc9145a164422c8be112b207ac38a901f204a3ae280fcf81145a113c22c8be11f9225640f58715084a1644284901f0032409680d802483d73e04516844f08b22f847e489590b2207ac75c853f004a408e3738c3883d73e04227845917c23f24516859112b21094284901f00322984761800d0b8207ac0b78025204306440b1501f80ba2982516c639145a1d726d5c0ad01620c3409c4a2d8c723e0471b8459089e11740d98fc91b5615945168eb8a03b235c58088a6a0371b9c0f08660945b2f843a386e7145a170432c854f004a4066068800c945b1d9c3a386e70e2e405c516800d007600f4095813314c1405e133815f02de056c11083e7038d3f0633a8e049b573e042a485470c7238dc212845d0a123e847f58659023e045c7e08c9b1b561d9a692cf170b722f942c887411a4a198412080249def16e45f2851b0b1a009477b86610c12078463b50158b722f94550842d0702005c3328c9f03d63a22047c08f0049404e4bd8e04811f065c16782d705fa023a808c747200e151a7c0c6391f01403e0bd82aaa01b22ec1f888c0a0170fc44764f819f021d72801ce05113d3e06206860b200615447c05003a0063f127d3cfa720133c7c7f08508a00f133c5b0500584220ac2801cfa71e3e14242c88f52a0033f244ac4fff91920e544574ffd810e29827fdcfed0a113fe61a4831e9fef147c7fac03300193fce2e081eb0cc13fc62e081e50cc93fa606380d11fd200627f7c51f0e2e02244d54fed8a8e3f842a64feb8a921bb401a8fe998de00327f3cf53056139465b38e509fcb0b3c006819d00493f8e1cd88b29fbf3efc7ed844f1f7e3f7c78f8ccb1fc3048c7a94fdf9f7e10b41c080150a9a38fc28f89589fbb00d46654fdb8a8e3e9c1c04c9d8b1216343778025193a00324aec95d12ca225a616c8bb117e30b46044fd98d7e2c627dfc56315413e9e2a38fa116db00845b049438716239a49dcfa70e4e25f45b6493992761ad43588938927724ec35f8942860b0c1415641b38c7606ca5f5cb5d10d221ac5a888350b9624bc4988c1312590f2e121823d044106ce1e581b31f7e106c5f54fbf880610043328f6f12ee0ccc2a78fa982523ea25f5c4590c7206cc20183ff08020f2c5388fbf17d615cc4ac8765074e00942c484d697d70ef4012858f17d53efe4ac8fbf0a353f3e45d82df11413f1e0f38664836706cc7e385631f9e3f5e31c875c9fab0f34538c12914e13f4e2ea87169fa31c542e08fb49f9f3f1c21481b31f8e0f2c2b18551081a113c22c83bf077a182c31c862719a600945f0c58f0dca2f827e6c33d1f9703540064cd396ba334a7e4c58b0a353e961408fa49f8f06cc3198aa09f8b25642c58f549f870aac159828500c928b659e8a2d00493f0638b8c011b0939d600484831ce93efe094858914a600941258608879718cc1e54fbd96023eee4538b1511493ebe15882ab05ea01927cec0ff02020ac27adc2f31ef9235658a88d49ea3233403988809e470dbc7914f4584fe3d6a610c16300192fae3a184d687bb0a141ee43cb83660f2c7a281290a7e3e745f58fa912ed2fae1e581b31e8a14fc7ce812918423ae45f585050a823d4422e8faf0b360f3c00684d51966198c01f8d6d041a0b2416681c69f5f04a42c78024984312a45508db5001630840124f4583663d142b18faf0c7218ec3ae4beb83ca00942e08bea9f730a2c01f4faf83660f2c7a28459089e18e47dc83b507663ebc37280249f7318ec2b187669f6f0d241a2889a9f6b00fc0064faf97c200927d3c8d11462239a7a8c3cb03663d54094853f0b123e74012485986de0ab21e5c1b3079621642b18389081a182c31c86271ea123ee71f854e90b31d141e58a710366158c2828565081a117422788590c76146c2a8860b11f61d4c7c0ccd30c4e2d72669cf75123e172c3be886b0e4624a247dc8fb078929c6010812116c2153a47dc3c3076204e47c78a6090b306cc1e585630aca008c00f83b316c2)) (q (ReplayFast.packedGroup 6 0x366a72fc28f1fa6397c0124e73850239cc00c50a786ca09a40f3817b0441209e41488731582209c6ad4a738b820a3453950a5851e3f4a851cc010019428613f82f1059d427e71f851c9a6f3ae469b509d8b7e120c82f509b9d7242660308508a12f1a1423d84e3084a15842575095896a17ca849cd0b0e65375e19c8337019a375a848c8b918b2221a40ac5bf1029423e24c85ca9baf079c00c4dd390ba1dfc42a8a2506ae375c3934ccd944a208433d8ccd1d7930261ad8dd295d3182c2068ae91811377e4108a251bbd3fae03a850693df20c4512897d1fd627ba846c089211710e4006508980b21432744ce8921113d767ae8764a11306044178bc29d13086c34485b302f2342c23d8e88a10f158c28350859272264c45c5083906a21da2aec55d0ab61e0a840c07d001941fe4ac896714c1210e2d485f2897b12dc25e884310562b1a4ebc7d3144a38144ff866913ad41f644f907b85be22e2830c06120c141e61a48273063541de2ed8c08a0eb0b7c46250738e761cdc75386b5180941c616f8a10a0df20c4321506d9d721522835c4871b653e5e0668386967f3e5c4124999967e2662834c33108fa153a833c3b9076e0092832c28d067e09347b24dbf851e36fa831cdf9030220ba545ca8b0e71418675c850ca0bf10e4205505d9fea142a82bc5490a8e033423b8018a063251c579894c9fd715447f3c46b0a8d3f4e06a88251a020ce42a78eb90202127c2bb4faf9d72141a4c4c98900193e566bb85769ef33dbc5dc4e9789021b4432f4e459a023ae259fc47d001917e623e80248367005c722410d95fa0cf412181f2811f16d42db800c80eb302431181b3181204340478f170e8e401c37485f91cf23ce403a8e97167d3d9606980249e730094069854e811f023c7b285631e713d96604861f0eb9302631d8c091e7304347ca4f3191de0d4c4544cdd9a163eba60acc1518e9334e21687669813023c2b185510366103430586390852106c03a8cd31d72302438a85c11f963402604cfc70a863d925fecf39121510b6765833a821b18ec0868bfd0b1610b431c840d0c1610742bc8cdd1812254a66ec5791256247c4928cdd124527961b589e497fb256420d842c821b10b4201808f0a7e40a47988959085a023c29f84032052043401285910ac61d74216808f0a7e100c5fe442d811e06cc03a84a91ef210b44dd8fd29ef3150475c8f659e8626e46804f43851a078c19f4f318b1216340124cdb89aa1bca047c63b011d303e7658c0f0031023e0478cdb1e613cfe13582f907d93cc620085469aa735bc7f34cdb811e10040048d5319b6153464f8f649287250c4684d53811e10042a68cdb08061ccc195871698132514499894b0cd6302266dc08f1fae162c59f4c09928a24cc4a58cdb1811308639d89e715a63a9a607c1df20612e6e0cb824c967f106c4ac49e791d62a1c45f49ab993e354c81480248bab058438b408f8c76023a196c3350cc9023e04780750366175459f8b9b13ce0cb424e89aa973706cc03a808f0baa2cfc5cd89e793ce41525cdc6270c72023c2ea8d53173630443a0865e9737023c0d980750baa2cfc2a289b906712cfe6cd85450bb9279e38a8545167d27061468b9a93570cb42a285dd13720cfc0f381ed003203f400689ab1f2d0cb62a6832d0cc9177614685dc9357049c01f45d5811e01d40d985470a9234dc24081e70baa26ec19b45d583ce034c41289e7043626ac610408f8c72023a0f5c1910499023e03a81b30c4e175482b808f03d6319c2a680cd0c16327c7a38579051a103479f89c11ef20d0419b81e303d2006401284251e852706434886316a2283c607875f92721cda0f5c28d0ebe416a047c08f00ea415c0f581b313821d2c7f580cd051a3aa436e81e9066e1d4c1c3825f049a057438b4bcf8fb637b24e0c1b32021023e03a8feb019a034c82b828d0baa189c0f581b30c1611742278fc92022163c01281e9066e023c1b589c10031023e1468feb01a640442c7802503d20cdc1a08191019a10344ac8425003205bc12d835f038e023c16c8f31179e25144a8852512652f3e7ba8bcf1e65416e2a38549093a033400c5059917e0e5447545d580ea175470b905780ea3e6463390559b660032829c0d3067d4146147871690df2b4c358886e8ebf078c19b836b06be1d7a815c36b0e6540060f181629f8b39ec38b4ea79d4e2302602c8e9072a22f25c5c8310c892c5e1a98bc08bbb07bc19f41eb80ea06cc14081eb0bba12a42828eb906ce2e947d2497b88563e922eec07503d606cc284806100b210941408367003225ec19b41eb80ea0a040d981eb09522a841b385dd066e2bf415880d50dda25ee0f1800c83d718ec03a8df903d6187c7e2875c83d718e40f54525962e25ec55c41eb8c6601d46fc844f036630146d98281081a182c0068d9b1eea40042b989590a8e153464f85790b123cfc01281e90322093419b824f04c224ac0f58341127240ac2928b8b1d4d304632f90290de93016140849d07020d9c2ee833715fa3e9406a86ed03c63e32601c023180528b62a3854d193e3014608859b000e28b4576504f9fda3c7c5b0904d80423d4a825c97b0b9501d631d8074a0930ac4155830b00c9411e2a68c9f167901d63198074a08b146c2178ac6a0871c9c7db8899155e2322820c081004940fe0398c4c9fb3) (ReplayFast.packedGroup 6 0x3f9c49150d9905617cc56a8ba0a12307c422b80df21221b9c86c50db8a92047c28e50d99742256477dcefb0a39435e18081710565272614189c890b30c0442c50d58ece037c842874690a31bc43a34457925218e422b86a100ea07c406f90910d5a1bc400f8c430d4201d47ba8b5d0c1615442b285610e461394434882b159224844288ad50be52b2628e8fc91c7e10e456450918c721d9c06f9091076a1d1a848c6390ece07c406f802507661d1a842c3b31a5b0ed4012445781be18e40f8876708ae42146964feb84ce0fb2696c4570e8e1b9c01290911a5a193c7f550918e8e1b9c0128eb90ac2099c2728851061a003c09980b507da141410f821108c226b422550858ece0ed47ab8e6d87c20f9473644578a3a3d547e4909d08ae42145c886e7004a021c08f800d0a9e41b42e0864f202e1c5a842c3b31a82009256ac00f15a907c631c81f10d4201d406f9085108e1d1c26484d308c2003c428508580421d9c7ab83e107ca211c736ce6d10a107c631c80df090242140f8909b21221aaa84dc4ad0a8d07c631c90850902037c37280230cbe198c2e081f1212306cc4cd50858902037c37280230042266c2a785651d723d4c06b8767000e099c3a38f5707c20694842821d038e1174285508580ea142a830c3bf214a0032816c11700493fb624f854e9887310c2a44fd7851e39127e1c48121a93a5e5e58e969f132e444ac4e718d5a08b2722c5411c890ae62fb82b90f1935062c58e7099ab233c48f89230cde32de6e288e4993b0ef4539800c98973edc3924a478186291c12b4c439ea614325a6c0350a1526ae2df84831355269e4ff889e8fff03545a68dbe896b004c830445380fe003206fc0df125504c602289a68213042409840df8c66037c48f41bd8ffe1f3206fc0df124d05a62cf89fb134e172a06fc9211fae06f42298c4301be2e84284850719363c7a06fc60b1fae06f42298c4b188619a44ce80df113e3f0c0b4871b10a20b648138ba10a0e106c2278f55193a147c1658fee82d31ad442a885b1042211441689fb1d7a1be44038169092612d466a4c4b88a601d462585071741312e2298fd71887158c5d0c8f9172714ac4434ae98a5623e255fc5490a3a00e46b74a2d9c721394264865e940b079c6df445388a6249a257cc431895114e49086330c7206f486b8fc308a628b4257859f061a003c50289590a0e109457486a5103e099c10e89fd196e071a516c1bd1f86114c2578075138e28165878fd6895f003c04b86b50c16248c44f866b17262afc38d8b9d05be15e484844538c6618e47eb90d7140a0d8c50b837506ee36842b3847b00ea12bc2298a2d205a1532502c6330c723f5c86b830d001e28145d0868f133a04d405a80b300ba03c44ac8a2f09ca15342a483811a812e8650287331fad28167eb90d70ac6159c417869104ce42a403a89591f8618e486b800f037a182c84e8a050e360c340078097001a227c03f82df016622e484881331f11281642a885b104220b44038a05085e2e842724fc38c72249255fc60b10ea21dc5a8882b108a2afa7a2c21b042e071a67ec47b1d8d2e4e35a860b10aa216c4108845105a2afe37c84d9140b182c2cf86b515d228120decfd70c6618e430581bd127a252c2cf86b51726435c1b983011f861ccc67e894516f62afc53f902f0556236446190472136264a67ec30121b20dcc3998669060205940b885cd103e283c1b987330d2226743478fed17b23e1c46c899311852e4e0de893d0c72252c35a8fd70c66182c183800f21ae0dcc5c98f450e6625145bd8abf19fa40bc15588d9208e421484dc46b10e634664188d9e957f19a449e859f02ca05ec2e68019103e12845078abf0ebd06f67eb86330c72435c1b98d1921b63f0c3998b7b10a20c040de8a7f05560acc1429047050601947c68506837b06f484d50db86e60c040078f450e662dec86e90df19fa0aac1598285208e0a0c02f90db0019437e0bd8019095641fa86ecb7b001e0c046d3909b19fa0aac8238d8721b738e41c0840508c1426e0bd81710032129c25584a108c2153421c8aed00193d1618083730ace20bc0bd8267217a3d141558283034a090439682209a333f5c86b837317263f0c399899d0d22426c4ac8b931f860c0468c90d986e60aac15982831fd934667e1830102e23fb454f8f871b0e433421c858d1a313fb61b987330d1e26743488bd900aa3fb4819c48300192f660668bd91ce53f0e18083730ac620bc2b4817b1f852e4e1808373001e40cc399899d00b62e4a819c3730ace20bc396817b04ce42f48198f45215206927f3cfe71b3d435e31c8764a1ab204469b50d392ce0c0c20d8d869e370fc4492430392ce369c78d83029f5f10947d74f0983223c22868c5c102c5433e07b80f9055943365ca8d86a19700ac0264d9b8d0a366a864c185141940061469000a18f2f2c85550c5851a0cf2861c243067143060ef8336a17f2f2c3698c38a17b0c040bd81c6a1772b5c82850b9905e14fc2a090b786d6079c7e38715067942d617c90b39be21bbc00650b186860ba41ea4229919e09cc44f40e781ce08a26f8c2891be13e2620a8f88a14f1a1c85350af86ca05ec14082aa869719f41a58724a15b144c3c150ab8b823a5c85580249de3002c2df8ef0a1571b4c7f950a982de07941104fd38b7e120c4084d9b88f6)))) (q (q (q (ReplayFast.packedGroup 6 0xf4487641f18b6e07c24b2c29312c9123e1788f8688e3123c2384c79880235c2636c21f1b1d23ae1868e26919b1a2463c41878d72061c2fa45278d7235342fa43818d6e25fa162c02903b506fe3a382d10dba1b6c82040a782ae28540ab88eb119a149c86c851d0a361c7c48984391c720b141c0846905fe029c67d81bf0372152441787310e5a42a4110800d0cba2752162c5b30d12330c38b803b058a0554148452782ae38046cb81570a4e3cec2a490e90a3a00e40478717058a1c7a293cd970a4e3cec2a4854721c243a417b827f1efa1c5c0b884090b85149e6cb88eb0eae233429385490a8e31b4009909e8a4f3544475875716ba365c466892b1272149c17f85490a8e2bb463680131c7e035c09082d104de233c49588f91f6e2392636d08f0e6603cc1be45279256394429388f918da2e02847c4a10d49423626584669fb71474846851a9f6f2c64636cc6d1215365e0ab8e0111d6159c79d851d1fb6146a466c75511d5149e46588cd0a4e22026a8c74911d7423c187908f0612436447581570a3a146c21e84391f6e1d8c4898d970b661c5c01d800d02aa056c2f285e308a21a3432787471aa2072a6cbcb4516c2121c0478d969f6f1d3c494908f21b2147403682ff0626394449590dd119e3edc44350dd9196237c44e88b3138e4372879c17902fe07440e682610349365e25085e082f305e46cb50f189521782877c6bf19ae3a1a876ce4105c221f2814d0291ada1992858ce011e753ede7db88e5113e42c449550e58cb21d1a86ec27905b6439255ec27905c22af2858c38f21c5390616d82dd110523ae49490dd11d6423c858891f11f20b6446789250452227c44386751c8143ae293888291d71d3c87547299192239c4758fb70e5143ae8758f1a98db31b443a4f1b9252247c4908f1b125543ae3ad908f125223e4467892b11ca0e3c1a28309113e08a48718313110d43a667d851ca1cf1c4c10250e5840a1f7c72650e385ce0124663ccc70409438601a80f100c943760ab8a14a1b703fc6b550d99e7642c6189908f82ae1c7a452c8a10cd6229283bcaed204b00244b1854e9fc72d444fd4fdb887a10e424389129f43091c0d24f5592621ad449b4e99895a1aaa74ac907122a149c44a4e638b6e2ffa711d025126d350649c86af129132b61f68762971303d459e41578c76055a587c215042e0ac2564cb890e452aee0a8800c938f3f8c465495d91fe1afc48349138a8e3a542a741319b8640642a4404b809604c23d3c279068a37141c587a682af055c493447d98da244a145c2510d72388a0f8c69f02ee179a0abc639051611f486a89c703e2055c83b8abb12b2151c267895d0a91271e31c80df03e20a2c0ab907708fa435455d89c6957f237c44d8ae71105258e267848688fb2afc0f8828b02ae11f44b14abf83e20a2c0ab8b0f08fb037c3a68b9108fa2b242a485470a3a2afc32c895c9593037c23e8b910e9a159c2b4851d1c7e153c55f865915912afe5c8865301120b2c2fc89e100192aee2b18c4282af18e4145815721aa2aec2a48547099e25747d0895895770a2c0ab81f101be158c4e3c5670ad2256474c8ac892bb147471f80150a3610e424341578c720a2c0f880df02ae3f6c28389590a92147423e8e3f157e2dec399415783e21cb40ab4659804232b20abc1f101be1d340f885690ace158c14580df02ae008c56489588ca70f043a3415783e2158c06f8157004a256423ecd411721055e0f885690ac6037c01081c302ae0f147c441c38042002423e80d70a9d055e31c828b03e21cc401080750ad220bc659871715ae170c06b816102ae153c1108e390996070c230428b83e2037c3a6865303e20a2c2a485470cb2193c38b80750e6600f46b790db138d0a2e06f86530dce1b940f88563105e1a4403a828b1802256428e8e6311f7021c01247c387aa0f5c11281070f850a2e0f885630ca60a2c728895d119e2564305871b10a61f6c28e806d11ca23ec55d889691f7393445c428b83e2037c3a1882f0d2201d42b4856311f61c5c144828b12b2398e84e800c91f71c5432c88fb036d194e0f880df0e9a194a24bc497211d2056450859f1145194e06f81f10c72205432990e10e8e266c7b44da38786009240ac0df03e2205442987db21b243744ae89591ca2438a4e4c273135e0d0c85881650636093c7314815a1b2182c38d8ba112b231647aa895c8ca73d5440a85491b86266c2a3847b212626743298657018e032c00680250322272240ac0df105e159c396873102f601d463790e5004213946d18815001a0a1415581c508c143960bd874707960f127aacf55213a14745c88c011c92003414280390e2e15242a78653105e1cc40bd83caa1c714745c8806d07120af445c50dd81be07c486c874721ba2562870c82f0e62437e0bd902ea1bb3d5484e851d01120b2c654800ca1b3158c2a48fa11b86151c063847b133a3fa286ac021003e1bc274cc4d31d312d1601c8b450a9e127c2a450919e8a0fb280ec20f13593efe21e8fc89f7b3fcc7df800c9827169c60941f18c6607c246acfbd11aa40727f3c48110213d5e7ab87469077120441d4e438236049405944578e461c9c7218675068a23b20f8c1f1125106f60de825483e318e484886a100ea2d7422b81f10c16435449086ad1eea38ec86c883310d21c8c2a88925123e) (ReplayFast.packedGroup 6 0x9c445d4d1fa22e347c01249e593ca1d8a89cc6050c020924379513780ce16f42dd8fb0a26b31ec4954ae3872a2b8a829c603033e0564829802493cb019c4f285bb0b7a16e47d891338ace2c4c00649e580ce18948978717220626ec21d89e50c0a066479c51038ace3b1c4178569133a079c881512f80ce18948974e259c4a3cea897c7170a8e152489789ba97e70bfc5f949e5905e10142a1860113ca1bca898c99d160d44be20280d3225b18146068600a2573c1428d487990f21d8a894c4cf0996180243cc0670c2e16c443c8549019a28ac2f081c11f31413e6a8904e9c4b18ec1898e24a0cb132c22f4f63801e0c4c7b14f97851a419419b833f042e3e5a88fd11f1125449e51783368c8b169c3224e7b9fa236fc73d4c3f84e230fa53ac28f14e9449639d8a890e49448e1098a2f0679415e41281e903be415c006512191a2234c46e88d707e2236a4dad11b136a1782706c2711c19447e445888f07e22222805d00b11d1447608583d6a237179410e85e0a01b231c80688bca23309c416d9062a22f029c06990a50bba0032053c01f004243e2033c4f100ce162c0538fc90a3a10f43a4874f21f600941de90a514de37ec04650fb8042274c1df90fb21a944564a78675126d395e45188ad1156395c4505113802a004c355511187ce3f424aec95d11f91a9e25686a680cf29340334ae785ba2b9a887c1a5039d4436131910b832e073a861c6371c013f46861833c9f8b147428d807f0872023c7e240679256019c31b8a151c0229bc3aa8fd09367003404689b2a2131c946cdc9230cde247a654c28d1951279e4f38c050e752a5628d851d152a10f46cd4fd191f2239449488b9110e227c1ca82711fa1279e5ce89e6a0b3119c23284a309c9019e5378067014e15e45228e511bf624ac39e903590ea1f547cd501f857a313481a4f9b919e23e44728887113e0d0c3cb473da03e2dfc7ff873c80cf019c3b14ea591ca24944948923162e227a727c1f30675366e67d86ef8a9e393c2a440678dde019c85d86ef00ce13c46fd8a6f1d4a15e42c6808d0a3e10bc4958d9b10ea20ac48f8921100e2492752c51d152a33ec046854f0a9200847274e3182ba0b5a6b9c465080638aa563c287076e38c255acf9b158d229645288a694470b6c55a406780ce23e238ec17d0bd1019e27886ef00ce16d42db800d01aa44242c4858d004a15e438a871d0c622eb416c82ff06263a946d98d7314453a96417873103be36fa511c0d51b661ccc5b0836d0bd201ac0b2803f00da24ac6cd8875144622e455fc271113d288e55f8a229b37366c82c8c04957f1f543ef8ea5157d41666cd8b9d20b1288e44b88bf117a21fc5ce8a2315cd442628d851d168a132c2a7406789e21c7403348798ad220bc515817d0bc5019e3188717051e0a345a98bad001a0c4c0338a950b1a04ec046851f07fe1784515872f0e5a21e254ac51b0a3a101467d854e945f087c1c347ff810a2a52377c76309e21bbc51787150b7e170400680d5221236fc3ff833903da16341e651098e623b1c23d8db2945f42e438b46ef850e2d4c17f8bfb0b82003437780d501120ee45178a5305a542e6146828f001a120c85c899d0e5a342285cc9ab21722c1a881d1031f8d108621085e0a0c73304393504989021532188c31117593ca613e87709b3724e439e4bd9850217040f78bd91e521b4401280d3067a366c1b34fd580a201ec01f4bd98da607b47944a0586d22f64502800c97b320bc6fc868f17b139ce34a8b86939b005400986a68e3b0a041b48749220e44244e6872d0ace15a441790632092366406a8dbf0e3a28e40ef8fd50bd127361b48df914561a7434f80cd1ce628e467a81e9139a0f32884d10706d20a0417b863102f20aac8318a2b019a33d2883c5b30d12418c882c5e700ea178a881c5430675440668081f2908737ec44344318862210a873c2ff1759325613882db192a439a567c287159d2b5e56b8c5ea1ff094437d50fd877e43ea64ecc9d051e035469c50fb81a61774830c01f0b22418487cc4831e71327637381ed193a16fc858c4830ccd13c631d90b089df06cc74c407790561f7c13880770e2613bc27884330ee217cc35b8792a1ef0a3c5e68d011c5a00fa873c271072a0b6c87350f584e2392a5f5c01f01a615242a7849f17e206cc2bb833d01fe2fac87a8487001607ca87ac48303de0032806d00d1189402e80588e69b0b10746c250ed82fe05e486c50e39c72423286ec82f0a9143660e881cd0476069270dce1b1e7542fe522889ea17b0c245d650b784fe365284fc3c11dc50b5617e82d48207032c0814c95992a3472847c7491251413e173887ea08316cc3408f6e894f129c2724ff984ce05f44754fd186a6438a6c8cccf1b2136ae0078daa99bb09fc66e40dd800e03725f3c12917cd3ede34890b69e0716fc7e84ec5860e3c0a6a0c6f71a81352e6368d4a9cbf3e9c2834bd997b20062610c73518412fae06a8e5e90bf217c5f540dd9d8a0372145c60d05150436140810c9e9b16f47a64be7803e2f9a7c3c60f046133d61408cf4830f16ac0c34f7d8a0a413a707c2731c1d39361388e4c9ceb15946434e27802642fa64ec6e71939365e13390bc9a8317ac6a04d8f84e63fe26b8ce751b85337e1418cde9a97087c6a54acd8b7a2b32612c5c11849305618b8c149aa3)) (q (ReplayFast.packedGroup 6 0x383c44d4beb9132394443487d51b72227a44ccc4b1ace22625d8c309215d1ca6434889f1ace1ca25bec35305351b8e3718d8a90771b8441d4b3f83360bfc553ce29170927b68948405225927962418e46915b153c2a380f503850566033815302b216441df87511e2e1d247a580d3077e164400f8b790502152471281b31c9d05660ac875102a50566033862302a605642c7858b00ce27b44568009051e03540128fd1193a1d244f28dd11e7527b62de828d004a3dec3759052915b054c0ac858f00ce0094239c6eb001a10ec4f4415982a6019c22284730c460562239c06702a6111400380d5104a00942a7848108e61d247ca4445877a39e20acc159004a019c2de81530dd22a720acc15300ce3b840ac42a7894a13920acc00d02b22a4473c802482b31ba4222860082a7019c0ac81530b7616f42dc82a701a604a448a42a7854e22b4033861d02a605644f6858919f200941db8b7c93db166c26884d50336181a153c8ad0eb622b43aa80670c3a054c2dc85bd0b761c540ac8cf901aa2bec01186d918063f444f282a70c0e294c55342a78a3200fc153871e93cb2fbc5f8906a915b019c31189ed00ce054c2dc85bd0b761c540ac88ad0b1227940068eed01aa444438f48ad93da019c0a985b90b7a16ec38a81591806003406a8b3f16f21d5c1ef81b3115927b6033862313d92c4e3ef8a2295f70f345bc49ed80ce05644f684d10882166a4f6c06702a616e42de85bb0e2a05644f2802309aa003406a8b791a3e0f324f2c9ed14a6279430349ed93da0094303800d154f090453a49ed99b6091453a800c922b007c006828f16f121e657d873682a7056443c806702a61634682487980ce05643118a3b225a166c2238bbe8feb151423b842c82a705642bc8067122a18743aa8a3b0fea0a34553802501a604a45e6833f0bba414c1a081530d5a24ac39b8873144a24a488487250cd218523fac06702b2245430e8a3b0eaa2c8443c86cd0fea08ec79580cd13da2ec421d800c93db2a44589802490f3019c48a8b210eaa0564782801f01a62ec40068879080a327c0d98bf103e6346a43cc06702b2245478280d302522f9c3aa861d164228ec2bc86010c0a21e435681850a9a11ac6338beb12561cdc43a88730fbe289445c8dff22123e0c472889f13da248a6ffc8ab1bfe23c2782c61d14762a44782800d004a286c53a4f058c3a28ec0048f049477134426a8600922b019c7a580670ec6414448a81591fda034c094800d1476188c8194a3ba20628ea819c91500ce4144897800c9fdb019c0ac905115423c162cd8f0522592ec6093812921ed2de6880833e96271b8c0f6866714ea40ca50dc241048a180a48ac15900ce134426a890d8c4a1802456c1f31b7d212e48688bb109622222bbc915115a231c42588948477079c343866082b3019c11d875502b216f42dc8cf901aa20940d0854f0366008c239857683430354589882482b3019c11d861d02b2286c5538bb100422de40d0875b07992ec6033823b0c3a286c146875502b22a441d48bb09ec717fc3874e2597e215225f7c01517dd286e033823b0c3a286c36b91290c02153c2228fca943708ec3aa815900ce187454883a9024a034c5908bb10a9e0a3c006840514363d8c79d4beb8c3a1c042f0423b80ce08ec0118beb0b7616f42dc800d01aa20942a7849f1c4a3e560d985778aee07cc0808dbe9c4b08ec5f580670b7a16ec00680d50a9e132c2678023004205643ab83cd0c46347e30382c70e3d341665c8f3a97d72fac14689e300cd2b3626784cb15992fce0f1833c97d7056411d90510e2e41a4006423b80ce08ec2dc8bf3226e0354589cfed162508ee033862302b208ec0338a9107521d8a5d8cb2117d52a863118066952344b452989eb0c0508ee033823b0b7216f42dd9133226d08ee0ac80671e9608ea4f2c24b0de508fe32190830e7108ee8288625001a1c5c55083310ad2153c898840522710566033823f0c3a1d54852815919f22a447a5875b0475056611f8755214a019c30e8cf902b2008401186d7153905663ad8755214a019c30e823b051a2a9c01280d31a020ce419f815913ca04042a449e5870e341465f830b012204f4095423b8eaa4294033861d13ca00345508879080a3ce42a786d9019a180c2bb823b095a12943874aa18a8e1524069912d080a00324f2d0a51a3e2f2c00680cd143121e63aa81b300ce187430286010db230340f980d316422fc419d423f80ce3d2c03388790eae08fc852912a847f019c43c8757214a2fcc4f2823f1c4a3e54550862316f12a860058aa117623b2c2528e9f887e3a7a7cacbf300ce003471b8987888a261a712c0230366185c5bc8e250d4e178c2f08151095207cc7ca4e258dc229cc624844500192fce67c8066847f019c5f9913b0c460a34033913920a617fc379823f1c4944ee5f9806710f21d5c852800d0c4644be21d913897e7279403388790eae2fcc2778d1e97e71d5c68f868b019a35dc32b854e93cb019c89b913b225d21e6033887913ca112428d487980ce21e438a85bb0b7a003406a90a5104a3404417487993ca008c010887900ce188c21f8a9d099244f45f990a5227e002c5508e9ea27f38dc4c44bf3a27a019c4f280210c4644a42b4813917e6153c7928bf91e752b8e6a88ae2a27b2794033913b8c4644a42a351179142) (ReplayFast.packedGroup 6 0x10a428580531da53a961dd8ea49da7023c3198e8499e316c438b4aa58c3226d24ccd09316f61a9459e8fae84bb0b0c493874104b91ca61b38ed287d3150475c8f43133109762c8858f004a09741f485630a8215842c58729154a0a1402c803f213e30641838cf09e673dd47994aa587d2158c394825d05863dd43508eb90aa22a94206841b1efa01d4006828302ea0b54157895b05b21c6c42a8f33904228943918f4e954b097417dc2c30b1641fa12ec3e90ac61a842c7856109ca150475c85510b22162c161825d000e00240128999154a01d417d840d14c2227c12d8199001e073c0e582d9061a05947b98a631e652a965308053200a01f47dc425d8b22163c01283e90ac61a842c7856109ca3ae42c582c304ba106c03a800d05aa0bee6e08da485ab33e4552425d8aa22984285900507821d9c12e82fb001e0b540cb80a1212141ae67c8e5ea00b3dd444f800f08c211a4217860b0c4e2484802907b0e35401642a885b144a20b439190308e530b0c1de87289f5f424c6858eaa9cbf10ec2054c1f801e11824a1c59d0e2d212e45d894310951fd65b9873287d3397c2c8858f004a307c3fa83e92176163c2c88ecb1da600346d4c41b0a0d0fa600b8fae87cf0f9c1f48da8983f0b0c60f87668feb307c1de85910b1e0b0c3b387f51492121c765906a8feb106c21d85bb0c12102c12087f4983f307c3998ec706d63eba60fc6a10b22163c60f9005090e3b1c835cdb31da60032802c425210d307e20d9086915b31bc0118481115a00343318c1f00b235b48024fe99b86151c2a4847b018e2f2c7f450698b66446a6f3c6e5090227d46f3502b8ac61a4481550618cc60834387505386823b4a7b2c3bb1ec9400e134817b03a13f5e577800c9f8703540d090250a9e130c387820d042e36fa7b2c287045a340436e86db1ec905de2db81770bc53ec651580190e66086c2f14b75850e2dd45284ed3851a00940f48f7b066d36561838d949ba30f0416a4d8b81a21bba696c6df1e2e16e41618eb90ac63f9c5be8d2d0ecd26d62d8912916c217844e689b499a7008478341a984ce0fb40d4822097e3176c03a4beb8a8e008c00f8b6118852df673c8b3787661d9a594c8b916d623924d3d003119d261e2dd8987004926661de8fd700191ca675c85610ac615040ef8cd28bf716c421181c113721c5a239d1290b7a266222bc133166d0b1e4a289330cde2542161c4570586162c4c642c388ae188c3a48c3316561d3c3a88473058e16e436f89c30c02180c21d843f0586056c00680370076142c284845110323c5c529811b015a3742163c47308ae2cac3118751165217ec3748eed1d7e0b1c3a345fb9652115c61987490e9e3dd42398b2b05b21d445f5841b1efa1bbc28485511d7217ec06880251da639e452286a11eea0dfc49483cb11aa1ca40b287d516fa269c46445fb8c462cac6198f7517d63df420d86ef1c7e2d847d18e470b7a278c2fd815b022e0a0c3028451015a2fc2594c4571866188c3a4874f1eea11cc59587510b1e16443a08beb0836362c00685bd1651362e5958c331eea2fac7be85090a8229bc3118d8b0e2a00fc6fd8c189b17362c0124beb85b2141c285855100820c2417f8beb125111ce22b86230e9e2cac7a58fc308e6111482980210dd210fc75f8a9d045a27a438a8fb1001a37ec0da80d501261194282803ea0a706847d1cfa30a0e158400684e5206710ec22f44739f86115c7a586230b1e16443a2802508e60a3c06a8e451fdb3c7c2834e3f9226121c37780151c7d3f0e22b89c3195232741478de7001a3aa487c4f958332181a432c8b910ca227a795c2811f4a0d94107833c9e0f1d1c09086ef0a9e3c1620289e89ddb1ba48724acd8b761c5a432c27106a621922fdc28913c517e676985fb0e8e0f0c72380250bf22b3400645fb9da61ba42fd8f070049115e53784569a0f341c82c4eb58a0e142c40c80530b7e0032752c2871c89341638a840a88af115c3a787491a0a162c87d8ea51bf62a52752cc9d19523ad26b3c353223133061a98d6704e20b6c6604d0588ae1d3c752862f08523a14682858f011e03542a78e3920c93a9622b874f0e921d447528ee1993a33166548cc51d6b379c0124ea59bf642ec52289211eea3c3c2068925123e2d543be886b1d49379e2c786e509023f0c2a785bf1f9503de09c80f71d693316010906090cb33046b34457998a055c7008cc502ae1d3c3a4875110ca147467d8a950a9215445a4845712512d262d98e8488af1c7c16c845711d223b4473859f0cea1834411840d0a1601041848bea88af1c7c16c851d00da22e4467891f04f20e2c5a484569897183441148658e9224a466281570e9e1d4438f82d91dc221944738a4511d223b4464859f0cea183444d8c4b1bce383a432cee10e9e2192770ccc502ae1d3c3a889610852341474285610a16008432c85b3011e3d4c81287469c9f41b475c8ca49c4b0024005829117f533166fd8cc49bff014c2854cc58e9e162c3a887490e8233146e885b3103225826e8cdd111c9379e434804116a2379c2854dd1925221964328db9924a347e33a891e90cb242c45c88cf110e2af41a288650fb934164b084291d0a158420384e508bd33163a887490e9e162c5228bf191ca242c45c88cf110e3a946628abc96fb394443487d516fa227a5f5cbeb1192))) (q (q (ReplayFast.packedGroup 6 0x12c4012445d82ae11721eec25d05aa04fc2b1854907ba034c08f8ca502ae147422e43dd85aa158c2a4825d084a02a41ee80131cea393a1efc84b11410f7600c902b01ad04fe20d80a91a5a3c5c2dc86df133639dc548844f027d0b561ee80a904ba106c16a858f0b160f7c22ec00f1a0d0f7e12e84251cea006416180a9081a10a420d82d507be219c2c8858f00ea1174334821d043223ec4b2c94b115223644998951127a404c5aa48fb92b6247c0068921004a064475e81c70efa0b646f94867993a3aa21efc2c30b16097453080a9083616442c78e75133a1d047f9800c85ab16442c786df027e3aa4006844f05a9097612e896b07bd17e66368eaa87bf097405483df213a428a1efc25d058641fa12ec25d0a0e17e41ef8867108e23ec28e486785860f7c2fecdff14c10f7e787825d0a0e17e40548d2d0ac615842fe887d09ca219c71983de90fb00842408e4690cf055c272885f801e36922feccc5015117e60548563096b0b0c258c6e708e72cdc3a343df82ae142c22f846900a6028c4f2851d08950976283825d07bb0b0c2c58a60852325944af88a884bb02a475486e71032170475a41e38c663b420e1c3c11e2106ae8138e6b10f902a605481e304ba0b0c1ef8429084a12c40d58b4d035610a421284b1052215940e1900721aa41dc72342918852151c2a48beb2022262457683c51f1a35bc1f08866835710a421284b1035609fc25a871683570b0c214842509622df435080751efa106c23985650bf238e42a1900716c20a440fb87471dda3afc7c6846703560f722fcc54f0bf2034467c8bff001917e62a78025167a216477644738a8e40445b08a71078a11cc1b783e1050a0ab2258cf7d0ac615242a38b6d13310f7e05481e304ba421c25883de896b0b0c7ab8b7d0dd216ec2fe86ef1c7e0b5c0908024896312c40ab8e63096a3ae40c0911b0bd216d46368fd6896b15244c48c4289632a942d88e631cbe2c7c00643df8962141c2b082c3210e078c05484b504ba070c86a90771c8e035c0fb851b20fd070e16187470ece0f841ef83b3076a219c01281c3001a170c58f44b1858602a412e84b087c732cc16b40a98586249c0548429081a078c12e82c307c617e42a8885f16ba256c4ed8b4d9eae2b5c86a90071c8d276e79988550e363dd45ab8fcf2096235242fc3e30152106c0f1825d05862df442f8f570dd200943778e3f14e2396242fc25d05860f8c5be80a90bf23ae421486a100ea106c42f86e9004a1bbc0688cf9001a1d9c38b8195202e1144302485f858602a421483e303c609744c68b7d0d4201d466987471cda0f122fcc1e307c602a42148f75081a0974161854708d6401c7ab8b570bf2256c42f89a68bf309742a380a916c2211c16183e308521a8403a901508e50f8e05481e302ab3df466540a984ba02a42838eb903c60f8c0ab911b0b6e16d40068b4d02a90f8e30c85b1223505562a781f71c72117a054c50703c60974054815702aa38e42a1845f03ef132c20286ee82ab09742a78b4d03c60974489854f0586141c2b18e47022e1d9c4a18f0e815309740aa854f1c720b0c283856316fa078c35085611d720a440fb80a900124094243874709961d9c1f183df1e16189c5ef82208523002c243896309963d32054c25d02aa153c71c81e30a0e159400681c30b7610ec38b82910a162fd47878fa3015217e20aacb4d0a0e150c0f185631d720b0c67c87171cbe32cc148876702aa189c13388eb1e1d262686a81210e8d250e1868bae88632b545b041e383c60974218841b084a250c4c48eb90a0a3cac7d280d502ea00324c4c42508360b0c2a38487099e2d7a4a1c1e30862109420d825d0586158c2a38da715aa121a218c1e30502141c75c83650e5610c4161825d004a211c83f472b877a4302378d0571a8912c64c6907e83c709740f184290de212c406a854f1c72132c319845e8de309740d081e30852141c75c81c1001a16d476944b18852023c70b898883c70b0c0f1892688630efc0698d0083c710c42b18f750d42158475c85650aa2097416184b1081a106c4a18b5d12b6078c5ab89db0e561bc456ac84714c11bc616186f083c70a1c38b85c302ba1d9c0f18b7493b70b0c12e84310ac612c435080751286256c5ae8505083610347ba85610aca15445ab872b15aa0084423800f1b563c94871854e8e57008c00f89db034221a400690530e552d5e4a3894d126a22ac7bf88c492870b0c2228b5f200e1ba479c44b18962250c85d8f0e92870974161898d14c112c6218825d0a1612c44a182c304ba10c42b18ad516be134c2648c1e95ab0b0c218856304ba1bc63788b5e9287097421884b10ac60b0c1de89431eae0a1c124903c928710c42a885650ac2158c161895b004613945ae8f750d42250c5ab89db96a21dec38d8fcf12be276c2e64943929a22ac462893f12860b7c69449db82ca303a4a1c93f15aa40c2258c5630ac23ae41618b5f0dd2139425883bf01a6153c3778767080a2fd42168ecb026602a410683ec89631114012443184ba151c1618507200e2d7c16185470a0e401c7cc8b6109963d344ad828d128608b442384b120b6078c2068a490e9a3b1c4af83370e661c6c1c4866910aa216c4298821105a1f6c2e58f37125e24c488b88bb125a239c4ed86af08613b4e319911a84bb162c1618a6104ba) (ReplayFast.packedGroup 6 0x2cec2fc8b0f033a1b5480386db0b86244c7b48e30833b02a432987470e1e29c4270802481ef01d416180f700ea023c06b80a9033a401c36e86db0a9e40b457f419d80ea023c09f8eb90ac2035c282813121ca01d4047813f1d72158406b8505026202a431c819d14e21d1a0cec41b1c7e1bbc2828eb90aca04e459e8025015a17e412f845b0e1d04c60bd8fa481af04fc75c8565011e02a431c80d70d4604c206bc19d011e01d4054863903ee2cec06b86d50dba1b6c012870508be2d6420340d78152194c3a383c3004a035c1f48ad681af035c72341f78586023c4b38314827f0b0c0478da700ea151c2188506811f02a43a9808f083601d4054813f1efa0a3c80386dd0db6153c489902d004a07dc538800d02760f74659819305ad0a3e04782c300ea0a3c1ee86530e8e29c422e428f811e0a3c2b2813f1efa106c03a874714e204e416a800f1f1d0b5632c8e3f1b550a3e0478fa7027f023c03a80a9027e401c36e86db1e7104fe0478425058602a403a8639045a12c42b28eb90a0a0b5409f822d01521d2c25a83bd004a211c7928095051e448c7e144b5845a42945c88094896301d404782c3015218e42a38b61099613844238be314c1023e0548753011d07de6c58024811f07dc047807501520b0c1ee84b10e8e1b6c0128b5914c112c60fb83dd011e0b0c03a83c308bb2b5401243e983363afa1eec2c3062b01d407b41f78a0e3ae42b280a90c7207dc351817722360bee6ff85b5001907de0478075015218e40fb8c5905f600941e187470daa1c1442f41f7815218e40fb800f0e0a11a20fbc19d011e01d40548639062a00846698cef001e0f7409081f70a9d0f7605485071d721d2c2a8819d04d2394404786391722112c005850b034a01040e781cb05b20594494893b10d21f5414f889e862b02a401280d71bfe391a0cec075058602a418a819d1d723d9407b419d811e01d4054863903390ed60f98a50862b01d40548639062a034c16a854f03ee1c1422f4315815218e4047802505f713845d442d5877e1d1a0cec5470a92034c01280d789c24192047c2c3015201d4011801f0dba141c2b2808f0ca6035c0048b450dde3d4c09fcdab01ef2a5453040d7858602a431c86dd0a0e007c03a808f1c8e159406b81f70ca633bc0468a0914c1023e05480750dba0ef43a3407581521d4c161858b14c201d42c880f715fd01d6161858b14c2023c2b280a900ea001c2c78591004a002475c813f0a0a10a436e8639033a170c4ea8daa858f247c12ec60f1241067612f8199033a181c10e844d0e1d06760cc800f0395023e2c7859100ea009409f808f201104fe03a858b058617f2047c00901521d2c06a8db3051e0ef419c84870ea62fba03acea9027e109420d808f0b22163c2c580a905861b7400682830e523df412e85651d72097c0ba81dd0bf23e4c0ce80750e1e344451f845b1e5d09762c78591084a106c006872905063c7c0b88d52827f0bec0474131830217a2047cea9011e106c16180a90b161b7400681310aca3ae4282825f03ba06743a98d11027e29820cec3c1033a0932098c0a90ea604c20cfc3c1033a0a2416b4131811e106c0068c6702623fea09fca3f0277003c056413181521b742c7874b077a07a40c88f96811f3aa405481310c56023c742413181521d4c05485070a7e0b0c31c858b1d7215942c78d11027604c412f86dd027e0f040ad819702062fdc5da81dd0426070c0e5800d0e1e1c5422a840a827f04fc530415b85fa003c886413f801e119460b8407165d04c667c8130827702a42838eb904be14fc2a085510dba162c3a582c3077a3a940ef8e4507d228fc19d824d0e2a09bc835840b068231b40c28639085e1c3c22a8f0f0a1602cc02082d9027e04ec4548951058e34c209fc8a120c624d209dcb71124104c672f8a9b033e0032081c263173502a605482c304ba10a4212813f0276056c142805902063b8409882d5062a03447ea8ffd007d0c560128f9f0dca22b475c42d584ba109409f815b015204ec08184b482630b543554103800e158c0988102827704fc12e84250152162c2c7859102b60a1402c80250dce427c09d8ec3183200fc2a280cb003230e416ac21f043a2bba09dceb90a7e17e461c410380b2158c3a690931a163b0c09d81031339056e054825d0836428c09fc15b027e02a4161831505aa211c28e808709610b56161825d02b60b5418a80a91dc2055c1da86e51b82341a1dac3dd062a0b0c0ad813f14c202a477082c300a61d1c3b383b507c20f9401280af0902244a1eec0a90dce0c54161815b08e50b560548d2d1e2e16e436f899b1cee0b5218ac15b027e158c7ee854885ab294c548844f0c11056e2c582c314c20b0c12e842902b602a42c7813f0b2200943738c9d084a103473a8ec30032150429f881903c2408c2ce87150b7219a410c8e1f12b623ec036807d1ca21d9c1d9824d030a233c16a8fcf0b961df4435889f1c0a41d216ac71b10aa214c41087db0b960afc45d415b8586162c09f8563202904fe05482d5027e379c43e413f8586097416a813f084a106c05483dd109643f400681570b8232ac433845d14c2146c38b845102b60c5222ec0a904ba212c1ee90fd05aa04fc719845c91f7252c49989510cea259218ac16f03960734133831490cf3f7c836484b87ba0b5405482c30963)) (q (ReplayFast.packedGroup 6 0x2540b8819303991bbe225800901291bae33a8c8b14791b7603d813317651a9e17582771c29194e4108dbd02ce19c451285a112fa2ae424b829906b61fcc3c38c5b0abd17f62d88b048bf32cac033458b85020ab46cc80611d0512ce6058a8920850816173839513961f7c102447191b2383c4544431a03a3bc218ac39514263eaa051c0a30a4106f64938925086206f418a895908e20b5218ac8b90af200fc259858f12b211c406f903915d20b6418a888688e316c430c8470896715e401f858f226a41c444f4471807e17e2218c1bd0af210c44a388c508e21844619893e88e300fc4aa86b114220b7c17284291156259c4494431999206f64938431124a17f448f858f07a215e429689230d622b4c2c585a10cd621d4439887710de2d4441888450b9a367c4f986f9040212cc2388225037917f6309891e8bf3162422091388b231ecc402458f807e24aa2c5c5a10cd63d245694431807e1d921e2ce410575088e170889082631b9c32940f78c222bca054c4db04aa1f3c402403f807e02a407b813100ce05641118f170dbe1d442c78c490b1610c4724851d0789162e01f843f00cd0f1601f813100ce088c36f858f02b202a478b8d7101ee1d441e285b90c2e180c0c283890b1637ec0ca88f9001a39dc58f85510366242c63b86610cd243ac4948e511172354415d87dd144a22622c7c03f0262056407b80a900ce088c78b86df0ea2162c3a7858f1a2616e431186030a9206cc2778c770cc1163e2dc843109022f9484d883a844702a4098803f00ce1d3c2c581590446185c2d889b50e2e151c2a78b89007e04c4033858b0446185c4da85b10152151c2a781b30d4e031c8788018844716443a1858b02621d3c2c7803f02b2019c0548e371c76088c01085f91c7e3964377422382621d3c054803f0b1638ec71b858f0ea200840ac8067044617e631190328b2304c42c780a9004200fc03386251e0d163e2c58131007e019c07b80a90e9e009471b8e3b1d3d162e3a481308abb0b7483141318262249a2a1c0d30ddd12d634b870e826312d47df8130896b02a407b8131004a00fc7198ba0896306cc74c8ef088e7065454d42bd9172097c15e4445999e15746c841e18d720782218cda31e2d0546475815103490a3e061831e83c3062c6f0415792de066c0ab8f0d13ed055e0cd8dfc81ef02a401f815700ce078431180f683c3008c01f815700ce1bac0548e79048e007c0ac81e11bfa1d241e083b304471bbc05b828f119d055e49380a9007e088c373865308621d4c4ac8b91088a41040ab83dd924222e4472891f03ef183c7d54157807e07dc467822308621b9c0ab80a90ca61d4c4ac8b910712215451287e508e622e4472827907b911ce42987db0dce2e441c487530ca62314478827905c62c22222c5b901ee1c247b744318152088c373815708e50f761a28ee8851f24a445c892311ca247c33787a682af02a40fb874b04461d34373865307ba055c147895b02622e441c48445096210c4295851d00fe221a258c0a90dce2e4411e81570ca61d3401f85c10e2e3004137895f0e3621543e98f9b001e3b6222ec17b0561111601f88cb11be22cc13c82e31f56214c3ed8b088863007c4f2800c87bb02a411186e7007e39e42dc824717a21822111c1f7004602a4111813084bf233c45c838b11c9088e7e4851d087238fa0fbc03f077a07dc36e8f8883ef07dc1de801f004600fc4ac8b91181a09143b38b7508ba02a40fb803f088a32741ee822311f2242c494892505aa22e449188710ece0f4412f8b97113e0b7c4b8885510b628944228b1518120d6481d855b1779097e494891f13de20a45988af283ef0ef40548c9d003e008c3a5845d04be08b414386ad181a09140fb8e1314ea1cc41b6836b05b23a6c0068925124625c42a381c110aa11ac68c891e84bf1174054825f0e961d341ee895f0152111464e890b124a0b54491887112e2169c218445d81521114490443190b620b459943dd807e2e8a18ac00f21d90b56490861112490b0e5ed89f8851f007c01186e70b661a245e9901b1de23ef486e425f85020da40fbc6f10e5620ba0f0c0090b7618242028e46827f16e431286e282770d543c840a9807e02a42c584f0826300fc4ac40d79652233a054c03f1ed9023e3138f94807f02a43a9803e80eb04943a3403f81ae3ae405480750d9e15945e58c6f1fa600fc04782c3026204fc006813b010e147209dc74702360f0c7248a6100a604ea09fc075015218e401f80d70d9e3ae42b28bcb004a13842409060826302a43a58cc481af01d44cd803f011e02a43678fe9004900fe04782c3015218e403a90970d9e1d2c00f8c9d0ea6194c07b81310aa2159475c8bcb0272035c7e98e2703c2097c85587150b66150c387800d0e8e0e240fb813f00b200fc57f8092827f0dfc1108165027d07de28d851d089a417209fca6100a6387c5ee806d05b204fc0ce88a911b2298c4a8419d858e1c6a09fce5110aa214c51287db057a231444b8b01115d04c6047854900ea327400f8ef881ef007c0118f170b722a42047c07501523aa40478eb90a7e389a06bcbcb1ded023e054808f083616442c58075058629847618e75218e0032047c5910b1e02a403a85071d7214fc713802480eb02a43a9808f00ea02a431c813f1d72158406b84290836141409880f704fe) (ReplayFast.packedGroup 6 0x319c136859b925610de39e88751056166c60a8921086e228459688a68b37235c468880711a510de231873d10ea1f547288c15124210dc4738b2d11d909b685c8ec71bae021e7e883cc80c718ec38f82ff142a38040318ccb0ac6329c0938e9080c718ec7008a150e3e0bfc20d82d90eae1d542fe851b08a2018c009856d0a12380c6be8ff51d22007c1368ed9010d128e49589390b36143a043c56d0e661c5c2e08b7a80c710942fe851b1d0210bc4238cfb08361d5c3a4801900c6380c043803b004a1b743988fd1078d018e67d806d0e921d5c00680630a121cc43968ff1094e2d74495893909451b7628d842f108e01b43a48757000e380c043803b004a1cb46808717125616742e18c390d5a128e25187df10ea143e5c088ce89473944287901f117a22ec458860d094517f603687490eae15e40938e91011a166428480230e620f3459a892b0e7a166e43a85978fbe136644f88e509b222e2287cea711da229c51188c089b30e5451144a7851a2fca251c4a310ea1f7c41585f3180a228c51188bc89472c644674463912a222c444888f11023054596444fa01e006221bc2e718a5106666585631941102e6c48a01131a00cc0438ccb0b3230c426a81b51dbd0fae71e892887cf0d4c66343cf9a160ece212850e860716e43128b3e83eb44a424341a9824e091a0d2c5b114b225bc1d789ea830700645158b8682a3003c186883b04d63c8447580250266054410e820f0436390c0d44151801e01ec135830d1e4223ac0ca81510032060c0d28abb08761074231870b0bf90696186804f0db9054600a801709c6060c21386a31ec6118a03ec30d001e05440e7407b80f60c3400780b11096250c02f80510266069418181f5076601f41e7830300f6250c099800f061a189c41d8024879f2eac6d2846520b2128c801801880fb01ec007830d016201440d2894302660c0c0fa83b300be2eac03d8943001e0c3405880511096017c03e81a5060604cc0fa83b3001a10ec01284151b4a4364879817b0032138c37843b3a1161482181c1a500f61ed4181884b001e189c21f846709ba00640bd826711d50c0e011807b128604cc186800f060618ec53783e707d6337c887430380f6003c18680b100be25620d2c07d00f6003c18680b100be069461886330c72189c31d89851e35069603d89430266003c18680b100a2091c0fa908b00f6250c09981a483eb05c47848024834b147c123407d80f6250c099800f061a02c4028805f10960dcc3a1800d03ea0c0c03e801902f6099c4758cdd0c4e18ec0d280df0e9a1662181c439086e091e2cb803f0b3507d60fa807b001e0c34058805100be212c3a1800d08721d5c4ac41f5801e0c3403d80b100a2017c4258743001a0dcc290807d003205ec1338bab11d501f620c846508c218e426e84a7094a1cca03dc30321a601fc42581f50e86003421c851b00f601f431d80df0606434c42581f500fe1d0c00684390e9a020c042800f0b32069601184c7034a11846cb8419003107d60fa844f0606020c03f807b00fa18ec06f884b01b20214186800f07660f3c1308247038e365c0b88019001a106423c843909b2102a1e7c025079e10f41ae8281067a079c0f78019001a10645f443b38766009422cc43d10bd113e0fa807d00f60c0c319808300fe18e4186800f0d421164006887d02e2113c784802510be3c6a22cc84b0606021403d807d0c76037c007800b0872136422c846108320dbc00c817b1b2e0f2c0d2484b861a016c394c13517b9116622c840b0936130c24444d9860610e4041807b00fa18ec06f800f08062e5423084c7004a0ecc2cc41f580fa18ec03d83030c66434c041807f01be18e4305830d001e219c43e800b0872118426c8729002a005c26e849b01b2009420582610b7e265c7ba81f510962f741f683410552071c0c28929103221a441589b11249212e38a859d0c16028478a82ad02ca06b41a0824d0d5a212c4108a250b9a206449a484b90821be44924729861a212c5ee81350e51212e186805b0142212a43ecd87001a05c47848025087a118426e836f0555219e1818083010a01fc03d830d001e219c050813510fa00943948419001a05c4784487d804621f40058419034a365c00c487d9b0e3ada433c30300fa113c31d80830c720c340078bdd00b6212c20c8ff502e23c24012875d10bf164c28d430390ce09fc181885e90cf217c57f805f0266142c6d3809509520a1442c40df807e037a42fcbab00f91ece27484e712111d0e0b8828306e63d02378c9590ddf1d4478d407d80fa04cc0418aff148a256203ec07b061a003c3d98bdd0e861bbc012843d086e1bc4003807d034a0fac0e746ef8e8601ec186800f04c223ac0e78171032e1bbc03f908a8f6701ec186800f00be014402d80a110be3fd43d98465086e10e4012809504c2442a42fc00b02e205e454b80250de210f471547b39fea10641b7801904ce1eca03dc30d001e189c72a883b00f6009421f874308ce119402f80511fea132420e8d7314b2295404a407b8c4e0c340078e5500f60494099800d17ba10ec02d846708ca128c425c36f1fd6006241dc19904c2073a40cce3d0e4d1ece3d381cf07da0b340d247a78046007c13081cf14a60fb23a1c30d001e2f742338465026a128c394c36f1e020062377c1a50046007c37746f1801a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x439c31880630eaa28fc3ab88e5018a06147008a451172227c1388597091641443a48abb1256233449c8ae28b2f22e444f82710ae63e6c51080d6818b018c3aa8a3f00ce1d5c3188e01018a29bc5228e51124a23947cd889f11f2245c45c87d109d227140b145739aa2390444d44d78e6a058a062c0c50b6e003426b848b80c61d2451f859d0066019c3ab88e5113e23e448b892b1172122c27489f889af0224567448b92561d543ab88e50b6e15e44f2851d1fb621d4036859682c71d2449540c580c61d5451f80670eae18c4828800d051a05cc0b19001119a17942f181d3047207a40c184270cd21cbc0e587491256122c228845b0ae624e4062802509ae15e43af8873106224843228922818b03145e68b650671281e0ca8a06947f16c4220896f189128e661a8cda938f271c4834a37994633e2160c2c1117125be3118441131a13544b74a298c5639ca509cfc710be133c63c405b80b6323a2b8c5710e65015602a800c9413135412349b99cf63f440af89b8940b176428646d38da21b4c01246b78c1a1adc84a86f8835b00840d6473f85020cf22bbc86910c61f7c507873f0aed280e3308667094212124fccc3f150d27de17c8a3693d712a428549b5876e350a4cdc429109915be0ac856f0066227c27881590ade1d244da803311f2245c472892b09d237ec44382e713d621d443d87d50fbe1dfc53788b909b209c41ca899b1a3a01bc389834f0ed206142ce8a07124127ae0ac856f136a1d543a484f111ca2796495892514de22e41ca87390d5a44d435a8cb51241278619e833702420f32153c2a71b49276e1898b2a93971ad46ba49c584e20e5450787db0f1a1ce46bf859d0d5a1ad40c28e7f124126d60ac87570add015e02b800c933709c45734137a19e04da4ccc1ef218926162d48c5483c710a40f1497d8876244620d845e8a53223c294891092df147c28c851a92d730cc4b2488d912a1ac444649659742249a4afc5b10c32255651d912c922716e42508e81122525261d4833692770ea40124859912a0b9446346a18d62252a0e4c1c90506113e255893a85070c04617836f089d07261418285001a106c0e4862710b22c6c350828505061c54006843b152507263138859050a0a0c38a800d06021d6420d8b1b12761a9410e86a504ce07240cc843b1cbe180489486f3007e122249dc4ad0a0d216642c828300b216e4006841b0876397c489c64f0c0121662dc86270dc6244c40e83011d423c8c42c86ab0d9a3602489c3011d4236840dd8a9f21ae0a14006841b0a19236636680150d0a1c3c24d88d8818f031c2a64909976a072a47dc19b0c42237a476c9030aa6246a471c43f1839237e2dc8cea91b316e461148d785fe2caa465c5930b2a11040478024917b0bd462748af8daa31fa456c0091e1d20963158e848f8f13a4725458b89520fa6080857487870f041e183e900490bde3e3886282f30c1c007863302fe36540bc90ed1b0a26fa086c00f18b2021456d811d1c5d01963198a6680670da41408065021a00ca0d6c023079900ce2c580650e921d5c6fd828106d2209487080331fa23cec0d683cd179a14720d6c36900ca2094019828105ee280c15581ad1429209614083691ad51a7e17b82ac8baf019400480070e92054c45688251b6642245028c668b1701941408369147200d46b5410d80b235aa032c7550e921d5c6fd828106d222bc6fc858b021a0c24156806521c22dec19e8fd115fa19545a983cd179a049428e8f3a821b175c4578df90d3e1a241b482810b1637ec87089e10219175e14088af1bf235242eb87168b172ec44578df905020da42c5801900c235aa2c5c4ab210e162a45bc5070a1212ac37648af9bf60a041b488af176206ea457d0db00ca35aa456c56302a51a3e14083691d9a2e622c5c28106d20c2466f900f055a162c02c80610d1e33d406c801f024207cc5cc40bf817e076a44cc16718b61fca440c99d0e6520fe564883f104521f62bc8c06840b09c410243e7872a0b6c13883e690cf19a475e485f8026079c74e484b8a1612a428445198a32049c896457189520ac47ce85050ae11b0623686c10c851ed6514871a8f67108c2868c6d0bcd1d0e18090ae8e7b004c2ba471d8b722c8237ac8e51172221c55e88ce8de3187450a46dd867a0cdc0908d3a8947128c3d988f48bfb31d460a8ffe858330ec7a882c08b3722dc1ca88e289471ecc5c64463909a006221bc1971bd110667078d251a61102e6808e2d067109b65438395162621d204dc26d0af21474036840b20861544284804109b2288404d440b8b2e21a2136c26d008214242a884b284db302c43a87d51252026e728889f053a0d4c1a488c880c71d2431d871f1c020bfc2058063085218ec28381bb0e5a1c72031c63b0e3e0bfc50a8e010eae1d243aa80630a0e142c8438f0f0ad606ec0208c9b000e002401980371fee147438b842f1d0215e42e18fb70b35018e31d8e01142a1c7c17f87490eae1d5420d842500c6147c28e842f087a15e413685990792048c20c86dd094617f4231809b086d17f6206894f126e25044a4860d1a822a1220cc51f087a1d2428e842f04da166400f86f502460f242128e8108361d5c20c80410bfa1b7676389bb067117f628e85790a3e10bc2cd44198a123c0c4e2426d8af210943ab8749199610642c680411936) (ReplayFast.packedGroup 6 0x1a740308fa5140a1c5a4afca010106257c28d4a899bc638447fb40f181e22942542c271072a32344c74a798ab21e1a1c0c6b9070129663128a5894eb103467f4a69986a211c77d44e7860e139a488c4391221299e1cc911c85eb0bd46874a6380a602c20adc00f18b22b7c0ad8c31023a009211ac559046929567e58fb4932f034c4cb4a5389c2119a1b8c61f08822b2c500808b14a508f60cd8ec102aa187c5c28371024a009477a823d221a023c22a870e94a73bd41be806880ff147c28d808300fe25521d7c3ad075e0092528ca51023e001a528d037023e0362361ca790d8634f251fc62701bd28ee30d80de82d705140b54a3785be28be138811293db160c1cc873a8533167c4108a250fe628f414c872493d30d4c6a349e389b61bfa32bc5b90cad275624f8574936b3004006430f861e2caa311c62302a50c0e0aa8302932b16d4006409b8eaa430c6ed875b01a2026a4c4c5631eb908ae260822b0f1d25f66c382b08f7701047da43978d8a0e5a3c8cccd1f0e1e421cbc3970e7106960d28dc8821b0bf4086418f8f76063a281c5bb0b7a3fd220bc4170a0525d627b8052850b0a4c142496f8e6a41ca35bc59f0d6d24566598fee9213048c4c447ff84523e6a360c5a70d810a2614487fe91c3033c48a41e18c1a078245ecb07137522d614389b4819309fc45e40598dbe2b72006c05900190226064800c80d30224006404f809e0032029c05300190146028800c806f00dc006403b8076003201ac03500190026004806881b3002406c4007800e0362046c0070119225e13f88bd010a0f0443fcc350a3904c6011801f048e04c2417c00f12e91b66344892921ce1a24303868f07d618c470090bd0d0219a43ec875101a21b643fac68f11f11f665eb87628e0f26ec54046e39bf6223a36cc89f110e239402488648d1f18bc5a4409193aa0242346cb1f17f60032345c57d116a0e54470466f996e233a304c1850c11195e62f8cab0019181e32b89270d1200fc340860707bf0f7c59545d78dc6175a32bc03f0d121a045a04607807e1a243408b410d1a181c75c89608c0f019c49340cb819600322fcc6070bf20562303c03f0d121a043ae45f98d1603343468eb90a9a120c32b89bb067a3cb451a45d7804a1b8454e459781fe06ec2b18059041e1a3a28ac5150e7515de65c876280ff01fc67c429b94d20a6a2b9ceb90a0e142478f84250dd9139e02f81188967248463e892a889b18ec01c803f089912865b084c3001e4232226c71f07bf0c3c3b143c59916174a0dac715168e33e20d0cef50c0d03462b9887f112e0b9c4584095812a00e401f8b2b061e06840da87630db21b5c06842c18942153c7c68f0e836b06843128039007e2cac18787630e0a0b040da85ff08cd0b063128095034200e401f8b2b061e1d8c382897d12de1c1c77a89db1b26181416087170942003478784511db10b063128095034200e401f8b2b061e1d8c382897d1dea0bfc4ed89290d5a364c2bc812902463fb42a882c11e962452160c5fd0aee410a0d0c09516560bfc18782d90072364c31289db007e06841e280d102a6180c3008185032a06bc21d800d007e00e4494876307be113438786691a1a28bc5e28dbf134e17f443487df05810f7e0068dd90a150f1621f8607036a119c270876281a3034401241a1812a189459582ff061e0b646c989db007200fc0118199011e3b7c73f871519f224a43b18c0304c606841e383c5049a114448443c58a0e142c2a880411936102c8218e5110d21f7c1ef8923113e19bc20c40d199f216f438a8039007e2cac18782ff1252364c06884a10af204a451b8b791efa141c2a884b31255025604a89db00cd054e4b78a54812b165c3ad859700ce139c04a898d1dbe163477a4095807e054c04a8a6f0bfa394401c81851252335443487df11720f1444f44e78072025401f8153123e24a466a88691246168447c890b09ce08a438945978b2e00e401f87628b2f0c3c2fc44a1801200846c54285931e0d4c82787d8812b364c0334039812a00e44178dfb09420de40bd830918c60acc1428ee68943025401f81530b1e12845378e5089431d5c6fd803f0eaa02540a9892500ce128481a803c89430e242fe81f585fe2e140aac995196500e66fd809500ce364c01c403d9a6a248a01cc75702aa025403381f50a9a151c01e80390e2e235c2ce85790eaa0254033803f02a628047288e951216308443a871309ce23e20fac757007e02540a981550012019c0fa8963090e132c312860703360254033803f02a6189430381850b2d07d625087f482ab0254033815503ea33e404a80670c2e28fc64f85471476091a0fac75502aa07d45bd873301e615320fac155012a019c01f8153208e07d4566800c83eb055404a8067007e054c82389e282ab1d5401f809500ce175c0aa8477001a16f40fa873302a61d5c5b986f39b0e1c5a2ebc095154107d63aa809500ce00fc250862502ab05547828cf703e90df622389e882ab133c3798963003e33e44f640d581fa086c154837c812b02540aa9086812b332c2eb85630a0e3c7c64d80d501a61d5c066813900c62fe4537809494430cf47e881f293cb020c29048f1a01623c24d9d11f1129226e37286e700491d7e48f89230cd62492062c6311c020314245c00b001229b421c82ff0a36147c09389b2818b)) (q (ReplayFast.packedGroup 6 0x18f43e9834905421c9c0748499051e2d6c0a380bf046e1f9414982c5126624dc41c8fcf03fe324c47d831f125a00a42d585a90ee61dd43d2879d0f8a053c188cd4700990b1651283490e4e03a470284990fca09cc28984ff0eee1e2c3d2879d0f8a0b140ed855307390a3e49281478fca1f4c512834904e638143938bc106b2126418884f9051e15640a38b5b05421ddc3c5879d0f8a027c1624147851e1f94512834917820d643938e05093215643c587c50c2a14cc3d88273028e1fca147c28f07ed11162d9910487ef0c5c51282371c0a19a433a83490e4e154418884f90fa609cc48d893314760fdc6404311944a08dc47680bf120611143de87a11812254c18883490e4e38143f287d304e61b8c15084fd008a0e743f9814f063923b6188828f944a381433a835906922f0439387e5051e1b8c0718d8f0c2a050c69f87c08dc72894702867506921c9c24c835917821f9413987770f1624043d287b10f8a1fcc0b686150062050c7f2439d944a30241a487271c0a1f9413984fd008a1fcc06181110dc50a3e5128349017e1c8437b87270aa2381424c866906b22f043f287d304e60a4c18b8b5b05420b6417580e90eee1e2c3c387a50f3a1f1416284fd008a1fcc3718389029e3c4c48e8f8b135632cc5c28d571281053e1ce839f029e0a3a371d07914fa1b8c0a74311944a0d2411b87271c0a12641ac8bc10fca1f4c139852d1a8e156447687770f161e1c3ce87c502ae2d6c15082eb0589055e51283490e4e156470284990fca09cc0ab8310939f338c83c4615869209cc18e8d8f045e338a188c9010fe5075e66b893c82af14cc62d81431b1d02fe51283490e4e0c4448f8e05093219a43e982730f2e156405f89ff02ca08243c38157124a20e430a87531242239466b89cf03ae316a0abc349144a1c9c05f8721007e0fac188891f1782248c2d9842913ad02fe1a48a250f2e1c9c2ac803f046e249c188891f0e420fac2a88e0509321f9413982d905be0ba417588b911ca221c0ab83b10ea632244908925121626145e0867909da1e2c3f987c50b5602fa3cbc03f122d0c4601f8917062208dc51283491c0a1c9c2898499124e15643c3879711331d4c47247978fa60d2413982e9135e1c4444c4311944a1e5a11bc23706222894702874f1b7124061048ef3028d08de11b892a86231f4c51283490e4209cc318871f05b2381439389ff053a19a42a881650082178c2d8850900ce0faa11bc23706221d6c4724311944a0c443cbcfc112491b8e00d80c2862328941a487270aa2381433483110fa609cc48f892517822b7c49143118fa628941a4827305261b8c033879711f2240448f85b11c0a19a4882816505420c444ec49018f2e28947e088198eb624923cbc23711c91b8e5128349103108de3f28a2504e6263c1c78aaf0cd241e453e81d3046e1b8c2e28d9b12021e5c57088fd00ce167c56e88f695c328941398aaf0aa208dc3e983490c6e1c7c28482d9176d2406512834909f2351c48b80670f2f16e450246e3944a263c13987e5071e324c557849914fa038c3e986e30f1627fc83c87b10f2d1b8e11b82d9197d08de5128aaf0fca0e3c53e80e3131e126483c827319261f4c1a4823700521e2c3c387830f621f143cd87a115c21b8c4c8879716b60b9c0268e6909fa030c00d814f0fe51e5e0a1816c8dc724043cb86e295c328944c78aaf09321f941c78a7d01c609cc64983490fa641e465e8237853a0a8417381430dc61e2c4c8823695bf14242d98041054205946614add8a661fca1fbc0410542059488285e90b663df20a3c5c9028d0fd61fa83f695b715643da4ad79d7239148748d0095ab106c6f1850a959f2fec00646b382fa321230dc9bb0679069630d815503490e367cc8c670a99037e31080de811b263450081270119094664f82470a8d08de3d8816c83ab21743bf877b04a235341c686b303aa08da063c10101fa031c2418fb4959b014c2854acb801617042674ac98ac61cca55ec17302fa0064065906c8d173f2c2a68cfd0f65166e39b87390d16166a228c4510159109e2d988cd0d1240a42f08c79084e10740118d6d099d060602f8180955316e45df4aa580a614224dbc2810d1a07bc4db8998899f198433284cf090918068338336878718044858aa90c022a94492863b226a2af40fac3c303e92af601f875111ca37ec45c90bf122e13b44918aa104e221a43898f3b0b4230cc48f4abb885e145a554caa912512a5e48588b9122e227c54b8886952300341564601954a0c3c55d44498c02112428e8747024a2a4255dcabb154a1ab454f4abb8ec62aa663d8162954b21c44924aa1962e248a54fc8cb13192a762dd85bd00192a5e27682dd04e236c2549cd4112811abe49f894d0d5e251a51ac8b9125644d44c94a318c2e311a502c6cd0cc1273e3f28a25068a28c4299831e80ab01547da47b38f663f442a4854d099a00923d9c0d3139d0ace3138aa8855f326c2054181855e060451a850b055a108c6c342af855e1ecc15942c5809a000416249cb93962b8452d46bb8d761604508469f84fe1a7a3d9c7150f66361a0f8c1bb06f207c24cac5b7132907c62b681bb145606040f882b10e2a361c34ec4230bcd07c60dd81810ada28ac28281f08ae30a0434e81bb0ac61cb40c08571056207c62f381f113291a761408df91456) (ReplayFast.packedGroup 6 0x24a22a1c0d3014e08340bb80c7004215242a7855116c210245a989291b36142c02088b911ca330444f442d807e24ac04a89e6875300fc1068760814f031c05384830b7e327c75c81e71f8e087c68d42c18e2a10ec60e420d818e002c06983a9132e150c2ee820d02660b021afc2df117d08361d4899701a617742a48561085a41b410685430042153c5b0835f018e002c09583ed0582029428545dd8a86031c00580d30bba17e61c685068bbb031c1d489970aca0474093894315a9150e1d480c701a6120c64f8e8b1d72079c21643659b361c8a063c0d3018e15242b1906d007e26ec68083a90a86079c1708365077204942a88ca91f6a010449488b911ca359c44f40c78a8626ec09481271c8a031c64f4543937600842a181291c8a034c7f645c98d4225120bbc5c902ee17e42f240c781a60ce4680847b0bba031c00c45f98c2a17e44d689ab03ce3ae230ac4230b6a002c2e4817701a6007c5bc82810c2a175c83646159476446a2ebc00b003e3ae40f98c9f0a1a346c23b8ec701fa3b2c1c345c981a6007c0e085c91d7241b464f81290bae14342f28477090600640f980fd1a3517960e0870711c1175e21187071e3d172606985c9084626ec3838a711a01172606985c91a021c54318911a8b9304a431785c882ef175c28580d3025241b40928bf114e2108c2fc89bb02ee3ed22ebc0d302521524836850514761726010911b20d216d42a145ab810a374461a45a98d7243fa0f7c1ef21a1168e5ec836703ce3f2c39f45339716210227fc63908bd13f633384cd1405130631385b90bad11262dd85bd1cc10c86528851e805f1f9413c8993180e0e6c6268d2102261304620801d005e00b43e287f317060c840fe864086df361c02f8b1080ff189c220807e85130bf414442a186020a84316817f06de1a545ea44279d0a10a44ca850a841325cc104843919650fe6642817d03750bee2db82fa87ef09ec794439d84fe066c77782f31dd638a428182ac868f1afc55a83f9047d0c7e1df833913822fec06742e1803e008430089e0840b04cc72d894282a7276c3a489290dbe16e452c88b90ea2239444386250dbe16e43018185027e0814170890b00e6364c38b889f02a637b446780bf0fb908162dc86df186a11220a9c5b90c4a26ec0a9892b0dbe2e9a0a9c5b90c4a08140a9890a840b0c3c472820511ca0ad454388750fbe0c7c4ed8c26863f364c26c42058b72144439a8579187a056438b89db1a6e0a0414388872056227c45c820512510c46220895e85df07c4286842b0846342c4be42c58c2619ac505428f84d60a3a150c63302fe0aac38a8a991b0d0a3e1868e6e850b106c4564209810a3ab428f8c5903ff13441d741d784ce064c7c041739b5232ca0abc27f06e63d620a7c8cd084e441c74441118d7a0952071c00d0a11037e6c38282818716e4632409f860229fa026c04d0ab2155c3c5404d8e4e1c8c1ab867b0f15012640f88630b9a1c940b2834118c5011e3d98483137500c62d885fb146217943348165050900ae2618c78803702fc495801b144a0d2402187270fa600c44c583468037289411b80431c0a0d243938499005608240a387e504e623bc1c7907914fa050c071878b106e011c3f985330035011e10485c90c7e19fa021c0470056059411b8a2506921c9c14780310ab209ac48b80df11d500c65128e0506921c9c24c802b04121f9413987770f4a24043f98043003600040a1831b063e0e7c061401b80562894702820906921c9c24c878b0f8a1e1c3d787770f4a1f94139816d1572076c01880c3003604444e74047808e010c48b40478a5a01240268b93008e2212026c4f9009214b44438047944a38141a48727093200ac10487d304e60bac023855e809308dc493404380562894702820906921c9c24c815714f100ae3e9827306920a845ad81470fca28947028727093203a402185c5005601343bb88390f4a1e7402482eb0fe618fc18d831f022200a418880c28093051c51283490e4e381424c87d304e60a8402185c501d2013441c802b017e08dc3f289530092230c3f9839b013d012613982370056051c51283490e4e381424c87d30542010c2e280e9009a20e40eb866902e6053c44880491922240a0b9c0bf046e254c0a38a2506921c9c70284990fa609cc15080430b8a03a40268839005619a41478b5b05b20e3c877823d1279053e04b82b5144a0d243938e0509321f4c13982a101d201343c287e105de2d6a04fc63f20f101363e9827306920a8451287270a021f4c139834905421f945128e0503fe0c7c01480b71926044401580430e4e03a4334828f00822d6c390809f05be0bac3f9804d0b3a1e643d080c30a5a22e41f5862d0bc617840b9842319663ed48408886813f08dc481828f144a38143348043046e19cc4a285b3163900ae3e9827306920a84512872701d21544702804116b608dc3f284fd0056053c0ff8c93063e044429980c30f461e6c04f414f805613f40748551093201043bb879d013f01341758c8080871f4c13983490542289439380e916b6010c27e802b029e027c026414f944a0d243938e05093202fc3f282730f321e743d087770a2607fc6498937063e0e7c29980c280871f4c13983490542289439380e91c0a12645ad82370fe6053c17580431266168c856414f84e61fcc5128e051b36))) (q (q (ReplayFast.packedGroup 6 0x30c4250854682371c644ac811914c2003c08d8a3f210e332c20d8053023e12841288c310a8d047e01f8013002e26742e081e518de262474b8a050e0a369208dc719023623944ac811912c2247c5308139023e248a09cc013002e22044ce82111596141c284841b00a5047e38c84bd113e0ba4485891709da25642d0811f10ea04e44928ce913bd04e600b869b0e961ccc4958c3d1d8e32c4467411f802e1dec389896d04520834492411b9216245c38c811900262984007830d0eb2099c1ba89251102248c3a6892b1ac221d441587331456087448f88eb038e184c313818513610466485871912b2298408c830d05fa22e408d811f0ac6245c27681fd123e12f444f827111ca0b6409c87e70fde07343c6885312da24943a5892b187a27e20e6c013002e2394007859d0b3e168449089230c4e26740e68925195e25b420d8a1310aa133c467825f0fa608444e441cd8c4e003c10a86cd184631e47408cee827309c43ea877b0e263eac4b6859d0b3e16842e389251242248c4d786cd0476233a08fc90b11ca154425e889f12520ea401f8aaf1256218c1ca8b4f141e145208dc719097a227c4858a6102320bf445c8271061a239416c855112b23ae40dd8917125213b41a98aaf0f6a0a6c434860b0e2616742e38e85123d04662a8871914c2003c25e889f1216256426281191d7206ec00c89171252109425284ed08d2182c31986390c4e247c49289210b3e215c33a87231c9621a414b8fe28233046438c895914c2131425e889f1216099c08d8925023e248409c8633147e247c48b83a909da07440e688b883a30dd4485891709da167c49282670e32298400784bd113e1d344958c3d0d6a272c2578185119e071c14383a517490736490859f04e20b7c4bc4139801e0a9c01181cf00f9047e4928267002e003c3138c33056620ec47581cd195e247c45c820f02de08740c2840d0836141413882df040a02c4012806d087e0afc23387dd098613244108663156d046e08c871914c2003c31c811b042a054208dc1190e32298431c8ff9123e003c28c821d041e0594147818512b2131425e889f1242167c307875912520ea408d840d083614142e781d70162207c45c907b00da2f3a08dc921123e003c6778e21085e112c52e8829104227ec4d68d9a82331c644ac8a61098a003c25e889f1216239417481190082141426e81d1016604e408d811f042e18e428c8cef02fa083c0b7821b123e0cec5668229119e10ec1a189210c1e277210bc021002e1c644928caf09ca182c3198627147e118438d891f1242245c217885510b6167c2768b71105a1fcc0c28a5f100e09bc1148f4510e20c7c49541d18e3229840078959098a046428284dd002e010425e889f12162394174855100da139c28c8925195e182c3198627147e1c6c48f8921122e29441d4885510b6214c2cf84ed105a1f6c3f981d104de08a410b82390679074617481d1038e189c0c2892114b637b42cf8eb1125622e44678ec714ad146631c826903a1139e0368719097a227c174890b14c225640b2817d041e087410d891f09ce24a45648a510a320a7c137833d04511466564891709da1f443e9880b10aa25b449286390e9633bc61e8aba89cf0ba453544dd8e3212f444f88e505d215444ac81bb003224a425283530f6a182c23444c580ba03ec5ee44bd8e3229844ac805b9b4e01ec007830700b6139a10ac43f14a5047e08b811f0165075e17e80b10232075c8404197801e0bf40e78025032e073400c842508d212942834081810220ba0e7c00f05fa12f400c8e21083607340c9908114c507360e68215039d12f621284dd08d1047661881a9048e047405944bb9d1a1ce224acbbb177912461a987271542263c2a885b30cd2141c28484f70e2e10ac267815f006d11de68289ba88cb008c00f8246888b03fc1bd82ac885b1e4c3dc818c845708ac3c1440998fe2634500861f0dae1462203c4d11d250c2e214846508d213142038e8483030c2c0c043d39a3616620fec63303f90f2e31981fd12c10ea600b873c871b181c22242f584fe0bd21a3c6e10ccd0ade3968c87133907f639683f8837b0f2c8604073910e242c45c807309b106e621484ad094a06e464240ad88a602b206ac0d50bcd01962d98064824f049c55540a98c2202a42d386b5097a1cdc43a8873105620c42f984bb182502a630886b5068e0e3456980a9106a20c443588410e46125437c40a98c2206f405481150f261ee44bf86b5182619140fe886910561dec560871b056e05240c641fd8e4a1c8c07581fd09221e121c6c61110e621dc5128831108a1c8c60986f90922136a1a3c0a90c2206f435a8801100a0d1c3c787cf0e6e21bc1cc8873144a20c412a872503fa1912054c611037a169c35a873915162ad4525823f10e621dc24884bb144a20c442287250c8a1bec37c81fd07a602a21a3c5a70ff21e3c08a8585156a0d1c21a41bd8b4e1ad40de88771a6a1af41178533207506f635a8845105a1bec1138ac082ef1ab463883c30b9101462da85b700a104a60b8809e814f03ac2af400b803e034c063800b014e05dc1408b790252153c204871682ef029c063800b01a605dc39085630072327c2a4838d08ee2f9c0de85d7041b3b1c34d873282ef029c10680c7001605dc06983a90a8615e45f3842d10e628942fc855106ca) (ReplayFast.packedGroup 6 0x336469941d19af20f520d9c6ad151a0f0a0d2c19303dd06066ce87f082ef10a44b081b9109d04fe242866281e315d4284408f8882146c73e8741011d02c601f83bd03da35dc4ea866280ef16d420085e08093009c02487511879012601380430eb61132021c0270af21d4461e892b008603c4303838d0b6602c4218902908f62af2021c0270eb6009c3a88c3d02b2233c03385b912561c6403b889f008621cc02486070c2e178c0d2813f117235b40bb89928093009c2bc8751125630f40ac88cf00ee227c0218873124a019c2dc87190e42247c0248fc10c4a218c3f186571172264c0c086ad0366180a0c0c0270ea230f4033892b02b2233c1a4839b03a101de2bc80270ea230f439081811b0e2a0403b418180ce16e40ac80491432370c30386171c6a1782078c91f004e0c3c013892107e2206203bc7210af201dc01f892b123e24941f88095124101de03386f102b216e437980498962370a018c7bf12fd009e024891f01e200c461e874f122e2494024891f11ca009c4348aa113d21fd2013c8e506a6009c490890b0062245c2768049123e18c43ea8181117209c4578871302ca169c03b892283030124873891e82d703cc52840f1a17a227a03bc5b30db2178a024c027124200c448b8c3d0e9e23942cf8049124a227c33a860d13220d4c434886b05162d444228a3d096e059c485882b09da15fc03b8713085a09dc21985f68093009c4908031187a1d3c472804902ca05ac45c80f10dd62492078c341068a1a7c46783bb14ae03c4519416b8092059401389210062245c61e874f11ca242c276857f0af6249433a8a3d02d6207c3be835506ae27f443581e10e461e3c2ab878280930c2401389210062245c61e874f11ca15e448584ed0afe15ec4928049117205ac1a0834505560a04467416b8c1a19d42cf8725051621a443587930f1e2d4438988450f5e0fdc4008b55147a203c207820113c5012630686750526167c13f8ac31eb601241a080fd0f1a1c94145886910d61e4c5a888450f5e28f40b5872103f237347388382828317d46e68e64804f364c0188c3d11ae22e40a989230e9e0f0c31285eb11ca249444f866d06a62a84434886b0faa1f7c41a82db1c32375413881811b3e190c32381410b5a16bc0fd82bf02da009c3b587aa830305944918031187a1d3c1e1891711ca1c84236852f08de14d42ce85a10b5e247c4df85e3139a12ac00c81f902da1eac3b58027164900c6390803f0ec618dc5378031119e24ac7008a45113e08dc3ee8072806329bc4728721007e1d8c0ac81fd11720604490861d0de2227c1388e01006202520c0c03f1256239445c83950e421d8c0ac81fd1246002c2bc86bf1ab621cc4f7891f0c520704102818105022c8404985b5132a2952102ce0103c907f600585791a6e1b4c65480170d0e079c7e98fad117a198c2d18fcb0aa2120444f8d01155e00941c48869116a1f7c45c8a231ace01b43dd41e590ea075e3ef8072831f1dd40c741d18e6a30f42bc8c7303a106ce27781b318ee05da0e8cb39063902c645e8a80815f0c4c37a40478ac6220406680471a11028e15b874d0eae02c47a38363037615ac2b1811f03ce028c4dd805308a60cdc1f283e1015d028e20d84390b7e073c2858a2d07a6028c23041cf88862e3a058c1cf061a003c08c899d03ae047c0e885bf00a6114c05841d79102292450b41d18ad6047c51681d10a1602c420d845283a3014c21c8af48233017408c41cf8ac639d47fd888108f6285a0e6c98d088216344aa41bf85f205540cd8efc82e715b452740dd8ad606ec2b18ec701ba129a09cc42905f62c72098c42905f6209208fc56b0376158c0f28aca823b277c492411b8c72138c2344119861a1ca2015c71912b204640158506818f0bf484082d280571c6453089590056109400c805d027100ae485811b1252005c0fc871912b204644b0891f14c2003c25e889f12ae031c48b84ed0056248c6cd85a1023e04740988925195e184c206878913be0a5c14a83c4826316840078269042a05444728353157221a438982711b5a22e208ec9611b36248c0098017123e003c098826912c2247c490860f1246003c329882910aa1c6c16c82df05d239bc08e88b911ca06140e781731bc20ebc0df84b28263248430785a1124a32bc206878913be0a54292411f9246168430586390c4e249449088710ca620a4420885515e63d8481d8eb3085e089c12a883f0f96155c2ac87848057242c063891709da046c494871912b204644b0891f097a227c530802b0c1618e4313892512423c6c33a829910aa3acc38d88e505b20b7c45c813102e60ec45b78df1036e00948408ee5083616fc60d402b818e005c38c8a61001e047c7408cef0056119a08fc71912b204646d4871914c2003c4ac81190236047c0e8805303990746009801702de17047f888111796086465790591a0e17fc0e541cd8e32256409cc1190a11047e4b0800f1c42106c55280130b8207947f88811068e2f2c3728f1a818f005c08c871914c2003c51f811f018e30c45f640c78e3225645308119002e28fc08f811b007e24ac4948961097a227c128848302723c6c13486870a12014c0b790a9215623ac063837e82731c6451f800f0a120104029816f032a195c0e588b904ce0f9c472411f823e09442438b61080a33ba08fc00f1c42)) (q (ReplayFast.packedGroup 6 0xa2c28480930e9226742b581ad027d024e023833319520cc45fd803514de0484043828b0a1202247e580930aea11d440e86628127021c537804706660cc45fd8ca91f9600d404481210516024c38b85b915023dec78d40939796198c049848518f2127c28640938e9e06b2043c047066232a45fd8fcb011200d43ab8509109615d2023cca9008e29bc182808717f616fc197809307920a2c333840508fe146c7bd85988127021c5fd832f064616fc02389170712024c3a48c3d12561cec43987e9042a1544396866508d614e4276890a842b22040e5c01306fd024e0438bfb065e16fc18281cb008e29bc49480930cce1994356828b0cd20efc495859b10e628941e24093810e011c23c8401109d021e18281cb008e0e2453789bb0e0e2efc2ce85b9042a197419e8243068e021c5f783bf090a13343a780930aa20c921a3cbbf0b3a29bc3988325954a2a5a121c9bb177e085432e833d04863b1c398849d0a0d090e4dd8bbf042a197419e83050396011c0438bef077a30d4740851a842b2efc2dc859d0e0e26ec18281cb008e0e245378215077e0ef401287490e9e1d140498551154a116454b40938b3a024c7fa80530a3a2a5a049c9290b3a22e47da806d08b224940498acd081a090c4518c4b1141090e5a588e4842b0d1c5df89bb060a29bc0d680871f6e06ec10a8025024a3c0c02b899d11020c94331421584863f444de8662810f0c1453781ad177e16744dd81cb008e0e240438a9707920852043c9bb14de014c5528fb5075204941c38086868f2efc2ce83050396011c1c48a6f05160f240928f0300a62a5a182c30507561d5c13e8bfb0b7e11fc19786670cca0d1c36886d91e350c161d587570e0e2efc2dc875b1e35072e1408bfb03960d744da830483970a045fd8a6f19522c844da8fb5024a072c14583e1064a35aa1f0c73f0cc620741b3428b913634ea0e5c65d0e7e0d9c24f849d0a19011e537803f0016072c1e6804704861cfc1b3847b1d15072e13e90490902158475c854f1d96079c145833d0e2a3f9a023cca9001600fc1c48a6f035a0f3469d83e10a9215342418bbf154a16e46548047001600fc0e5824687c300fc4958ca9008e24a42a88eb91fa62efc4dc85b9068231b43938c3910c614fc507873b0092147422981ca876b004c07983b4870f04041c343df850e2fec6548068864f0c9c7da43c58e4a227c1a988e487271d3c495438d8b7e1954044833c840300e448b84ed16ba1fcc138820087072654177437f837608da1bac2e91a450886134822086a30d4414e42ef8a1a0bbc21585df212500be2e08df68003290413c802f00023102189c9950bb225ea178c05f1e790b7e2de8472859b16d434e42c184ee1dc215bcb9508a50ace1d08dc6855f0d741408301055904de2a8850707d5032613f82f1019228741f6808b026d03762b680dc828f051c586427b81e6001a084c27b021108de6d48236854f18cc35940e39b52038a14ac2870c0205ae0b5833e8517092c7d4406f989a34bc037898284fb0e9c49d427b8eee1ea2133c9a101c5065e2cf86c30f2104ce0158085082a29a208cc119032e0206099808082f318cc0bf8051216e05e212ac39312fd08966f5827b057505062cf8aad0282124c2c884da843b18cc5a4410782d60cda072c523005500a61a1827305d221d4439887b0faa1f943bf829d06363e441eb834f07aa039411281070052291a0d4c3bb050e1b6c50481a902460872129c919007e24da055c30d009e02aa128c33b143607ca11cc2cd1c51078e2db81e2846f141c284842500ae0062023c563008e26ec34540df84d61b3446c82830582037a023c563008e1cbc4d5422789ee1424283805300ba10ac2db8fb0843b2f9c6e582d68437062c1c882ba80a3014478a42178dce30d20bbc62f02ee1c7a108c1b90ae9083e38683ec840b0abc284820f0a15075e03388f90e422a0c49588e5052608440248205119e085c2a88aaf03ae21a210bc2930e421424283841b13760abc1c481e50e7508463908763150624ac47283530526026c0e5892b0e422a0c31d87630136122c4dd8211071206b41e482150ae62a542bc91250cd21acc6cd4215804a166428e8e9119f61424285858b1fa1072e24589bb0ec62a0c3478ca904223e840d683c9004a1b4c13181ed042a18ec7578d4b03961c3c22a845b1fee142a10acfcd1fa20f4c81b851c84230abc284850b15ae083e254857501ea2742106c5b716a508164958721062e08dc5418873181507f64b4870683f731a41f340098012114a0facd17155d038601480e10181019e03381fb03ea07f444f806709f200fc71e87511c1623944ec8d67040329bc45c41fda17a019a0fac7210fb1019e31d81fb123e13e439081f500ce248478d89171c7a13a453788b90ea207ec492860d0b3e19d447287231046392c434886b0822104c13d827d07ee2d4441588450ed6200c35b87ab09b61bfc129880e83eb07f427c8e3d03f6247c390820103ea15dc5fe41f583ea247c27c81fd1c7a245c27481fb124a19d445c8153124616846c990f5113d08060fd89250cea1c841ef87510e3e239416c81f500fe0c244ec886483fb07ec390803f07bd07ee3a787210eb62a0c31a871f03f60c2444f41fb8e9e24ac3ad88e511720a4c1f38dfb13b107be65888e483c30b7481f839b1a5e) (ReplayFast.packedGroup 6 0x335c4b0892e810f00cc1e588a080e700cc02187550cd201cc45289610c5e0fe2039c0430072245c2768027001629bc45c83950eaa3dc44398735187a0c5c016855112c20802023ca6f11720f44039887510e61f7c5128047010e291444f8aaf0aa207ea043c0431b36019c53788b9004e002c0ac88fd0946325444e80271c35011e1e8804700e7002c5378027008601244f3404790e628940338a6f11720e5439a800b004e010c391872501d60d54023815912ba23dc47f88f51ebe08fc2ab846f1b5e0fdc3c3404790e62894391855112c2247a013d0bf00e6018c494800b004e1d6c861874f03ad009e03980630016009c3778027008611340398063125229bc45c82710526366c47282db06a6011c69880410a1601cc03184591bf6106c7bd89bb040901ce47c80431246002c49080671252009c029c74914de22e403389290eae010c0ac891709d2002c5ae892b00a609c43f98873151e2392029c06700a624a2013c027018a24a403388f8804f382c01384230a1621342da8b211bc5009e0e08026808f29bc49588b9113e2a144724027804e3fd46414027804e26ec0218fb500ae2eb43178063008e00fc2b987d90d2e0a9a023c21112c1009e0e080351905002e6c9830f008e276c0218a6f00e6002c0138623011a30cc500848b0e2a112404a8503206e212c57d850907d23f42013c08f001701cc0238043004e00fc00580950ec617ec2d88d8d0e2e261c4dd4027810e227c53788b913b601cc4948043122e366c1e280c1030a21a440680270c4a09c448584ed0e261674302842f0126145a060c04314de22e44948d9b078a21a4068889f0fbe37b4049cc271215021e619804680e7011c4ed806300d729bc3a4892b00861d541e1803903ca166a023c8f900ce24a43a4892b11f2019c494875711ca23e403389290eae29bc45c80430eaa0f0c01983950e7221d43ef84d91bf601b450080728087011c4948067008623e2023c043008e030404980430e9224ac53780871952011c3ab80330eaa0db40678bbf0b7237ec4b788730fd221d40ac891700d602dc67388f880d71f7c4dd8a6f00d63ed403684d8819f3b1c2df847916061c5a049c163008e010c04980c18ade1cca049ca6f11721d5c0218159122e23941ca8033113e0b6c13885830b021d5449288f906823b1c24680930e7221d443d87d50efe31ac0e8409386da1d540494087808e1d5c01987550086056448b8a6f11721544472873306820db47638749091a24ac1ca80870e72024e3568c610b721c5c1948e9c810f23941ca887510f61f543ef877f11f2227c26c8e0d0aaa09c416d834f02120f5a016c27105b62a1c13689f915ca21d4439814d0faa1fa429d8539005a043c1fe87710f4603841a880c080a700cc44f4047995226f44ce808700a6024c137804302b21d2453787570d1226f43aa8651019e0f4c078898d008d03c602184f0819f1354269851b09e1024e65489bd133a1c5c043c7150719014e3448043177e1d5c3a4875502b229bc278871704de011c223890c808f245c49588b918c223e448f88e5124213a41ca859f19c1010e04380530d5a011c6548093008626ec5df80891f96033c32d889b066e03c42a88341125630f4080856b10f224a2080cec70ae903c66548093042a010e049804717f616fc19a80430cca10040788d77193103c60498bfb066a16fc0218665080211e42358ca901e202dc2838917010e014c35685510aea1d244958c3d0a7a1e5439b4043808e024c5fd83351b5235dc4ce84ad0cd2021c02986ad12521544021857515f2163a049c053008e0a2c04986510676087c63689bd0a0e107c21187010d55024e023805305162fec049813f0a16107c0808018827f011c029828b01262fec1408dfb1bc503c609f89ac8127011c02982430515021e02980471952021c12180890515021e0438ca900a6011c0498019109603c410b828b93762bac5df4217812600645fd841f08f2085a078c03517f616fc23c832c8127021c654804703ce024c283850901e2040638a89bb08023f1a049c047010e02841b581e7002e024c68089bb135a15d2049c047010e02841b581e7002e32a419580930ae902860f3833706761c544dd8fc7135a1014190408780a6011c326844f0ca2193c6a5871716422efc19d8087003226745e582190142040410bc43908ed04061ff851b0a820ea2050c5070a120ffc64d851f0a36029405082171959021e0098d77116d014e04381e700a61c544dd8101089e0064121c41b1099040632f897708f2118a029c04714e6021c0f38237008e090c19c808703ce040400c84a90a16021c0238a7303ce06ec4948243067215441a087170b722a045fd8a6f117201044da805308161d443ad8e57136609c42ae4243810e011c5398bfb03ce022401a801913d6011c5398bfb042b00d4284413f83da079c0058d371d7200942668d1520aa0cd45fd4087808e29cc04380930e2a42c44dd409397f63f2c19f4087808e29cc043809301e32fec01a833e8127024c38a89bb133e199a049c087008e35dc04980f1133a15d2078ca7314f619841b38ec71d961c542df80350815021e2848087012712b424f8662810f011c2848d770032021c5df8e9d047621242854087808e006438a8bc701e1011e537804706620ccc0908bfb19523f2c01a8089010e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e0c1ab8355102a19ec0268787107a041c13780af01e1041e307871b10a61f6c42d882d0fe6086c62d8189173e2dc425f86c881c31bdc031874b11320164060810707a200fc48b891f02022154429885d144a1f6c3bf8921021e038433e88cf04be22e4026834504f20b8c3e683d50436095a087c74b1251041e087810707a2040e0058102821f24a405f8855123e248444f860f05d21c6a084c25d0f69041e600803f05e609fc5fd8069136a3ed416882ad02423b6a081c10d12c903c63a388471ef5033e01f8917186a02bc0f68d390682198c05b872708d60bdc29e405980ae1b3c02c85b9007e238c54d861f183a31e474088d90362046a05fc8cf017e227a02bc03f0d0e033c02b87091226237c63b89f080af031400580cf0d0e1a14334874b1132018c367805701e2249c01f8103010a147c740866718ee10f421c8f6907c5040e1e8810110aa289433789288203247c45c81f7124103ce02e8c3681e3018c3a588990cd2033c00589271252247c490888701c2183c1768a2681a3097438d40578d9e22641e880cf0b8216fc06880570b261d1c32c80690a39034673085950a39015e00586550b7e17042ce80cf179619a43a5889900c61b3c01f8917004a03444a888db126a24fc30780f1118a09e47d5885510421fcc75e84e9081a241402b850a81a3009438587090caa1a145e5889900c61b3c06880f18782040a068c00b124e0f4406840e19b8a233a068c5bf0b82038402b80d101ea1422070c00b1b6a2ea44b240d18b8216fc38a866900ae3ed428484530aa201ac48f825d15ed033e5e586cf018a274c38584591ef600940678a7303da1c542df8089067d033e36789d3007e3dec012874703da13f43338405080213fa062c02b018102be61a87451771026e367822d008e30d2021c0431b4d024e086802a80d7002c76b88c3044623ba031c5b30d02018c0058b1d12c9018e00585b30d9e1a0432f806312b218ac01f806b0936130c03b848480d7003c2338469087a31e2031c6810271007e04983bb050e00fc031801f00d60b5c0cf824103460cdc19f87f101e60362035c0630046024c1dd8287007e0a5412081e91c260b6403580691aba2d4c20180c1026e24a41b2886901231dec0ce406b80c600fc01183bb052a091404d4063850e00fc1dd806301221754035409196f20244083406381260eec143803f05ae066c0c98b7900c624243f883b501b1018e14383bb01260b4417989f705ae064c06281af036e018c5f38c35035202bc12340c59a1a2f14893406393ee0a1c1dd82d105e60b5c0cd82d9012608b40318d9b078a21a43bd819d0181018e49a8063127d03060058926815f131c387409580162562049c0930129026e232822c812b002c14383bb05a2070c17e887f14c1024e1dd8287007e024c0b58336812708341dd8287007e0244122822d08ca01a42da8b5281232de40f9801314a101ae793806a810f002c4b24073807e245c48283eb19cd01ae19b827b067d019e2068de480c7002c356895105a20b5c16c90c880a7002c3b3404985da2252023c1ed076e040a021c96709520bc47048ec506ce3a8a01ec19b02aa16c4553403990421f4c1ed867119e62acc0b389a880172934005402d9b0e433421c802c80670a94567402d824e147a013ca9d0e2d002e536802d1252135c42180970612002c013802d1252018c3ff87d10fc61f6c5078755124a233c472889f068608a417f88b91256301c0f089c50a6e2e0a016c2ff004e002c03388f9005a1d3c04d892a805b002c4678309113e006c3f687dd05fe22e416c8033123e210c47289250cea2ac40168e0e8067009c42188e50016233c06286311252019c1a288f90e3e439c50a82d91172097c114889f00361f743f68c5d156224ac01f874f124a124443487d5053a00b604c8e4c804f00cc01687551252242c00588cf05fe0c2401380ae806732fc016ca6f005a242c42180970016097c37a87df10ea00cc7b8892a8067210c04b800b12161bd43ee908f0016233c00d90be805b00b43a4802d0e9e24a401681531246242c42180970016249433688d70dea1f745128d93134d00b64858843012e002c467892b005a24a402481ef10ea21cc3ef801b0dea227c6688762805b242c495800b119e23941c78843012e1d54492802d007a21d43ef88d70de900b63aa890b1256002c46788e5071e189442180970b720c0c26083c70dea02443ef88751ab22c6465889170d5a06cc2bc86030876065480c812b0a9203ec09e4027913e006c3ee400b80162934472400b8072002c02189228017009c0338929001600b42e28052804f23e4005c00b0726002c013875512520124021802d0b8a366c53788b9072a44945228353113d002e013890b005a00e4021844d124a011c48b83c300162d8c53788b9006624a452284ed0c1a0f441e2886910d62d444158713108a27ec5aa82710d6e0502018c03103b100ce1e88dfb0066009c0354047924a00b42e280431eea009c335890f00e6058a01cc00b124100b6016892b007e00e43a48177123d00e6016892b11f2019c847402d804e13c4013890b14de22e40238929010e009c02180390e6a30f448b831709da00b42a88093001625844964093862e29bc45c8043008e24a401c89170016009c1ca87551ee221cc39a8c3d09da021c016855104e2) (ReplayFast.packedGroup 6 0x4c0ee80370a3a33947fa800f14d202940b7819104b6071a0eec43915aa003c5fa40378e8230d412d88cb03d6077401b41eb986a1d143a081eb119600de01b87f0853700640dd850901fa1cca0ffcc59191207fc4b9429583c20852148cd8710c20032147c7150b8216fc548428d8aa61f1a106c0cd043a3094106421d83ae16fc32f418b87421b140c584ba826b006c72e40098c7205e40988019026a002201ac21d006909860e88c10849713a44c2841684931c542df820d067908ee0f686e70cc108be32f823b03a20062107c5cb0ba616941038be0816b01fc04a40838d4604d41b0820e8013003c4a18083016a009400480fd0f4d020e0418942844341f406041c383a208520c1c377030500266f7800882a301fc015414d851e18e4135824900fa1b5c0a840f7819a085a01acc33006a04843198c33001e0c2a01ac3cb0c6610a428385511d0a1c54641899503c616d401a8ff7085e10f47fa851d0af2053407b82fb0b3a070c11782211af609840f18c830c663a142da8ff50a3a30d47fb843d08520bec38a908504963c4481342619526253a125c1e3190618cc74285b51fea14747fb843d079610a417d85070aa201044cd8797210a30d411c8c2b04c212b40dc85e907da05941a082a2845f078c64186331d0a16d47fa851d1fee10f421482fb132a1c5428385510796266c04d807312561e5c8428c3504723c446158261095a06e408085e907da09c416e822e84430f2c3198e850b3a320c4ca842905f6078c2da8ff7085e070c28385510e2a00d421e8ff50a3a15e40a680f713360884453888f129e0bac3cb9085186a08e47888c2b04c212b40dc88c10bd20fb4138822f82ca0d0414d42218386248430885f3105220b4512885b11aa3eec58a897113ee0d7a0e1c0b7127e22ac44986af129a18441758d2a81ef24e439b887510e620ac51281c3016e251c49f80f71299070e43c88d5068209f419c414d8796078c64186331d0a16d47fa851d1fee10bc01a842905f6265438a85070082266c0a68633021e1e5c44f8c350472070c00b84ad17de01ac51085e91ca2059414f84190fae02dc4a3893f129a20b407b414d8796078c64186331d0a16d47fa851d132a00d438a80410852141c33480c1054e17a41c38165021e002c44f8a21186a070c728829f0fa621540a641f3841a08420efc5ab18b1074e0bf82b0815710740c18135015501de2d38735021e18b4136822f0af207645ce826310e620c40f9807703f607a4398801902fa077c11040778e66085c763846b00ee126c32589bb0e1e074c125833e83e707cc10687330b6a1084763422f8c5a09b411780cd041a16d403b85e1036e12a410a422f8c5a08440ac81fb03d201dc24389630032130c13484b4806308bc018428b8b6a108c2f0425d83f6097213dc2b70a3909b62db8b6884cb2584043425d83d200620f2c4f904b107660f281d90049096603f80868247048c06d42578a12096412b850684b308547f0821684af319c5b0904d0421091e62d8786848b2d4c28f8069080613fa121c715137610e4585418185e609fc399902f055a11140b8817b03760602120ca0100da020c15f8edd0c11061e21a87fb0ffa1db40c38778847b30d40458f8483630bac467801b112506862748d171a8d00f630f827f05a60b3c76081b1024a140c01282ad076e08f401e86990a9500f617988fb007a08f475080190d520dec1ce419983320682088c11104b106e631981b8847f005c7d741b1859206c2054c66d015108e62968574845b14b42cc40078a5a001a06cc52d01b1088e2968488843f14b424240db8a5a036a10bc54d122d08562a389168423152448b420d9f96245a065c0cb122d08162b089168403159448b41fb8ad2245a0fbc545122d07ce2a08916819b033448b40d381a6245a0f7c563122d07a62b3891683cb163448b41e18902245a0ecc589122d075e241891683a311ec48b41cf8f2e03820e6c9fd057100b61b7802c81bf18e406f41b9837225820dfc1cd18a1040e0818094836f18b416141b383e20bba0d8c2cb0471031e65980c6835f252417041a986d215c20adc63902b505463138150834b005c79541a3875a2a8a0cfc28d034906762df81ce832b189c0df4193849228e20bcc6331ff105de183817882d715ac52440dd851a03720b1c5bd140d041e16a80c081273b54083400b913e0ba417588830126002a0acc54f122d054e2da85b700d1053616a871a829305243e141418e1e0994067400b80160a4209fc00b12d504f600584708273002c23e413780163cc2095c00b1b6d049e0058f468243002c530411b801623ba087c00b0ec9041e00589448203002c46140f18016252a070c00b0eb9033e0058760816f002c4a840b18016240a04dc00b115101ce005889080c7002c49e4059801624ca02bc00b12b501360b89020807f002c493802b00ae1d2c36780e1009a02c402686cf00ae038404d80c100b222643a5806308b200fc1f5828113a63dec01287471a7215e405b80cf00e6204c3bd81008163274c017845901c602c4012404d80c61d2c44c80590dee1b3c06080e1013624a402688550201013600583d1052222e449083d1007e245c51283c50fa61cd431e80f10e4e15642ab891f113e19f43888271009a1e1c41e810681e328941e8803f122e1cd431e834106a6)) (q (ReplayFast.packedGroup 6 0x7cc0fd81e9003208bc76381e70491057650787db0297044c69940d782ee021a03bc0c1000a040c03b80d7000a021c04a892b12460c4447c84e911ca22e42598921072a1ce42d388750e2605dc55f4077800a040c002892b1246043c06b8087012a0c4437b8077119e17f447288b912422a3c0148177113d01de08780d70d2600140438095062212cc03b892081af035c06041238162079404a40d7800a23e429580d7016a221a06bc91f1242183c06b411f951e22ea08bc1e90385045647281071f56040c45c40d782060772062ca0f0fb602f42878a4113da0e5c80f82bb0f2606242f885ef0bda316c0e640bd941e1f6c4f68d210d8d02b600780ac817711046b440a18c162d0c02b409987b2080c1eb40658b72189c0cd8155154d01762d089a280b70b8c5b5403b94560334108403195a634d435884b7022a00c201bc68900c9005e1a78768800b0f2c002401584ea0b02002c0c1123e239401d82b5002a005c005805b006e227c3cb80050c7a00fc02b871b10ba1dfc42d882d10aa1f943e98229119e24844928375068626bc2cf89850a4e3ac40b384f518b61db43e087b703b6063405e83811419001627c8b5d113e1e5c11488cf12462484307871b10aa1f4c41889850fe626bc27a81670e960014492811d0ebe1fdc1f98c128077239402d80171ca200540058037113e1e5c01d863d007e015c38d885510a61f4c3f287db119e22e4490825f124a035c1a189af0436167c18d8eb10312338c62d87c08077016c00b8e51002a002c01b889f0f2e13e45ae88cf124622e4490825f0686183c4ee8b770e36059c42a885310ba1f943f98c570fb61dfc7c884f50ed60af455880bb0f3202648654015806e039402e801700b600dc71285b900561c5c00a803b140100564e185b90dbe1e5c0af8f4d1d3a199c00a84cb043d017600b805b006e00ac29180a100ba247a050c74b006d01762f5800b113e1e5c05084f509e6249402e896c81433944005809d92462494733896c80bb21543e988530fb62394467892301ae24941a181d50296063a02dc037018a05ac22c805b1d8e3dec654837f00261a44050405b82d63b1c22c874b0f2e01d41118243038d00de49580c111ca005c02d802b00ba045c0058229123e233c44f8037068632c443a887b0faa1dec3bf829d0e360f5c307809d124201fc4434117801615e44c6822911ca247c467889f006e2484307859f0e3621543f287f30a6e3e4202ec05d0af207bc28488e5002e010402d800b0452247c467889f006e0d0c65889dd0c2600a202ec02b03de142402d801704223d4c7198c9a80b724ac060802b00b6005c005891f00ba045c43a87df0ef61c6c4b6860f124a24840b18409140216ec036806909b1045e2bc816b1d8e1cec39b80e307120a1c5a98337179a0584116837f087a131c0f382452269017648f802b02d63b1c02d801700162634490860f0e36216c416805d021e1a0c14d81e7022e1b4c3818705035e24444dd411783ce05ac42f8ebb0b7e211c10f405d923e248430790451245016e00b81ef022e0174283805b0a11017652485091d8e01740c8411783de043c341873301b63b1a07ec77b12d900de01b88e481c7239454388b881b7074410b80a5841a034c369405f8a0e106c212805f1936029206ac507044e10ac2ed8ec8814b3b1c4dd80751a061cca030c50900bf326c02f80fd06d638441bf405f910226640e5405b99360182018c03113e500de495838f119d005e0d980c1002e029402f80370f2e016c0dd856b0e5a142c20d802b08b229a410f9022806f02941b7801700be0ac417a80c1006e07bc0dd856d0ad6043c0ba850b034a106c01584531f6a048c06d8521022e1142052c05b0376437c02d81bb014a005c02d872d023e00342df8121005a1c5a048c281063e226c42f405b81c6005a01bc0170e661a0c0874017802e1d2c06a803700be0dbc6fa805b037605d4285841b0e2e06a42e1405b86de017c0ae8733047e1a9201bc03700b6437c0dd4037806e005c06a874b012206ec052c45d005a0482048c7330a1a109420d81730d4900de00b80d50e96016c0dd90df006e048202dc01701aa1d2c399812100b6029200bc017012206ec285841b02e7361c22e4091802e1422030c21718ce084200bc017018a071408780c102f6018449580dd035a024443a40dd953a1022030c17300c205ac00c828101ba165c0de800d0c7210e448884e1004a2f3428d41c580c206420d6cfd9124506460c88732802f005c08741a585022f1c0f381a5035e06b406c821f0389077649588e509660c5445c415d80be0eca071d0991101016e13f816b08b21c5c3528f690a12038c109821900b605743a0824d1869071e22c872b1ef630d473e8850836705ac68540a58e9602920d4ca9d08b903560f881b3070606a40308a2b21261ccc21580d4802f1a4c0f8909303660e0c3998015002e0aa461441c58da63aea0c8ca4f021d05ee16c817b032206ec13f81c500c205ac00c41c5879e0ab20c8c37921bd05ee762806a82df0e4412a411d9246047448f40218042101a052c16b005a01d4685817b056200de01b805a80eb1a9414d403788b205ac272816b014a00dc685817b005a244421c8bf5038a0aaa02dc16b08b21d2c272898d0a3a146c21c8ff5014a05bc02d8d0b205e3a4c86a8074814b) (ReplayFast.packedGroup 6 0x3e02e8061000a003c04a8081051225cc13d843d0459003e110800f00ba018445c8923113e09c4015807f0139003e00985b30d12001403081790c66003c13685e101561074229802a81130974044403b8e5a00ea044c18317850186043805d8796004a018c16514ed004e4928005002601ec02e80050062004c1b98061000a055c0b8837321be123c13f81810e2e2dec35285c3089e3672030c6270739017600980750062004c043800502ae123c0b58f670065004e0098031000a013e104802a8073082404a4013810e247c02780130c26248c44391350ebe233c44f805d04520bac4b6811d058a215442983f50926283c01c83191a69004e018802b000a018465583af06fe10f40098ad51229018600282f9216637c40e58ad4809f00c40028363074a1fac64d80ef009e018416c8feb0376049c1d986a480c300c400287eb1936013c077861312da216c4228005074a0d8c17c8d651fd60fb449c81bb049e2f24093405d9246221c89a889f13e60bac07e8832809f0a1c00287eb074a0d8c4e08bc703762204286841b011100c6492804f000a01ec02e88bb006223441cd804f0442292c0a8892c80bb013c002807b0062013c04b82211ca225b442a8853141e1f6c45c88cf0056044c1cd89930a220002018c925123e013c002807b00c2088418b896d10aa2084418885b108a214c5078613124644d43af889f0ce227cc02e814300610186030891e80eb01ec0024061800a013c030807b0441018603088b880db076402f4061800a013c03d804f005625b442987db141e227c51b827110b620b442a8613000a144405188f900fe24842cf88070fe613ac36183fb030d013e027808680bf0a5410880d30049013e015891f01220884027892512da214c5078029000a05ac50b805f00ea15b40fc8ad513760c5c110806100ae24e4068885510b6249445c89230ebe24844188845105a2b64018404f80560244110891f00da03444298a0f0442013c45c88cf18c2264a048c00502d601de016828280db189c2dc81be80c328044c68cfb0af22b4419c405f80be1422027c061037615b456a89bb15522f1c49089250712292a014ca35119d005e2818508800b00a43a5800502060304027822100ee00a444f8797000a01b4728809511ca22e446780a101220d0c1c5892511f2041c08a892109d227745bb885510ba3ac402287d30efe005a050c095010e02842d884410c32325c30286e9181a064c4f2406d809e088403b8029113e0014043809500da028434485b3047630d47e240a1917209c43cb8923013b249447c892109d2349a048c07700521b7c64b407781820014081804f001600a444f8797000a01dc01f8087012a22e413888f909d2247c492896d10aa214c3f987db0b3e24842dc8441048101e64c28d550fe501de0148797000a01dc27488f880ef013c44f88b904e223940368b5d0fe62154065404f809e0302036c00500b702d4043404f805200140278077112e021a027c005010e05dc0028029009e239445c82e3007e0254043805b00ae3eac429885d0fb61dfc03c88cf07162b140368307001e32ec0598595025a09ec8668ecf07ad01e60148005009e0254043836905020c7c44d80af1d1e09ec01285c1133227d423a80910dda3cf202dc029009e00fc00288b911ca025436f871d0176028446781851f56269402d404f809e001406b404f80521e5c47288b905c6013c467827902c213a448f874b0139013e03b8005117201e4472808706d20a0402780571f562154410891f12421d7c4fd83071bb901e6002825880ef001404a404f8e9600a60ba8077005216cc0878683000a021c04a862b1452178420e826d036e013c05680f901f62f0a014c029021e01dc00280bd00f2030460a892b018a038e45c82e311c9031618b863d0dee025445c88e5018609e406580c510a502f6060892b017a025445c88e501862a1c43a877b019502f6110863d0dee15f447288f9123e22e444f890b09d209c405e80c3019502f61ca885510a61fcc2cf80bc80f30304467892b00f201dc38e80e310ea03de3bd83dc81970b1c7d54079925601dc1498029000a16042be858311ca23e448f88b909d20b8c1ca871d1242183c2cf871b03162154429885d12fe1e4c41084eb0fe61f6c3bf87ad0f3e0fdc2088ae91d7a173c03c820b1cca373a014c10f00ee05740148a8101ee16cc3418cb3043a075c8148703119900a603b815d0b66043c3418159029e00a404d8221023624ac08088cf068618b413688cd0bc228a40b2817d083a06dc5ad80cb0fa2045c507887c8053239408780770d0605740ac814f119e18b4466826d02fa16cc2f0841d145206dc06581170af217f449586f716fe00a444f414f8c56053a0aec15d0181056608780770d0605cc03b810f0d060294763899902b2057c52181ed04923dba0afcec70676079c0af873282b31a0c0528ec7022e05640f381d70c3505760ae8175800a040a07bc683014a03dc0b9c1e901b503de45a82871d8e0ce419e83b903ce009400c81e103f603da08bc1170422057e0fd801882bb01dc0878005012a24ac28880c311722394171839502be233c13c891f1242183c7d5818b02ba214a0afc8b912560e5403b8005021e0254061892b123e22e4490815f0c1e2c8a0b0c00511f1057e34187390e761ab42bc821d005e))) (q (q (ReplayFast.packedGroup 6 0x25d4284402183fa1c1c02080310599004e44f804f0442001449088cf028e2492004c081000b030401580c1000a004c0048086801710e421e83af21690026004800b01660882009c0090442056c0054005913e004c002800905d6221a002c0090016088416c808518b2353c0ff897309a20ebc6278cb301e600840ec8025000a09ac04c84568043002c20a8220801303040158063001200842d888ae804300ac0448023010e008c0108063001200fc03a80630012227c01f879711ca320c4b0899b06a6326c351800501620a9c04e805a80eb1e5c00f80bf10aa1c6c132860b19063a1422c80ff0e2a054c7b4800503720b42011c0891242008c0108009007e01d449185a711722394004889f04e21e5c1a981a111f101d6098806280b709bc5b381c11441008e08680218ea6002200dc3b91ac50026004802100b50026060892b00f2008404a8021003623e418b826b00c618b42958087001201d41d3807c801323e418b826b0c5a14ac0438075061a01f40a68083004602ac271800880370084490889f0112233c00d88550e3602b403088b88043030403c8021113d02ce31684290232266c64180b7151210f41d740218112018c05980b50056078c098862d1d0a25844cd8c830b6a1a8c6728ff7054e1474010801904fa08142f2822c816b2d9c0588349119d02ce03180b3016a00aa05bc62d0a1621343518ce51b76178205ac287074a0be43168d4f21662b1c6f88a8105162f1435183611e7e03bc19d40b3919e09cc1a480b199062584020855120c502be01f805280c70054060405d80ba018a056c01b0fba04d42f68e1c800b001411c40ab800a0502053c0052241007e002801e814b001488940a3800a26ca050c00511e102760028bee813700148064099800a0e12034c71b14222bdc42a852f20dd005648f803912420014494860f002a227c00984f90132249200ac005002a00fc307889f002613e438d88551252194c4914015800a038401c8921002a24ac00289290dee007447240158112027444f892b002a004a023c2050d0a036a00ac60f0e36216c4168853141e215400d859f1042289404b87db09f2194c46789230056005401d8197020a28dc36988b9074a0be402390b30136009200ac60f0e36215400d88cf0b3e2084512809710a6283c42d882d04e222e400a835b046a1ed401b8551116a01b200ac2711172006c46783a5199a183c0cb8787020a005436983ef14e601a44fb409d8072248204dc19d081a219c4bb40998b3e1c6c42a8a250a26208433a8857053228f4392849702ce03ac12380a6803b183c38d8853141e216c416823110aa33342cf8821144a025c42e877f003a042c1cc8dd30ede026200ec60f0b3e1b0c1188197003a0d5c3e680e70f69025e33e8725040e173202cc60f0e36214c507885b105a215402c834d15b50166512834b0c1e167c3618ccd0f2231146af4039923e00e444f87970e6a17ac00984f900b2184c4b6885510b6214c51288450fb6022478e867501220d6411a865311ca269c6b280971171014e002805280b3249401c86d5153e00aa01cc059000a00e204bc271012e125437d40978f1620f41198bbd09721b2a048c6770aae2bda03cc005019d01ce100806c80b30164492802b00c71884204898d08822804224819903b1016649580130112016438d860b00c6249401588e5018606fc03f8163131a280402e8d9b0e2a3bfc224857919f6098c7298afb119d018e02c871b0c16004c015892504d6017600280c3037e263450084490a0614242858ef5045a12a427082391a1a1c3a02cc089124a215451280130056012e061840914020d942818816802f102400b8a0080731bdc0704013800a017401c8059013603c403c812b00ae012c1108005016e02c43cb855300b2018c2cf86750e4621a45a88a3d052e04e4009811b05ce077c039404b81e2001405b80b10f2e154c031859f0cea026c4118723082221a4435886d16a220ac4228a3d02ce012c09e80970122046c09b85a91a6209dc35b8169130204bc05c80ec812f001405b810104e20a32048c2f9158e02540438c3518b101e6091803991f200e448f406589d201e201cc05d00ca0224048800b044200e45d04091800a02443cb8f1a80cb23e448f805d113e025c0058221033601940aa8de8812f0014044805d039e02462a98857124902260028928810300140704065800a0b6411082eb1aca06540aa819b00ca16f42dd8dc9018e0e2444a81b1111e2234743405d80ba030203ac8871a9e233a02ec05d00160884030c08702b6025202ec8f9123e001444f8061010e0254472892906a60174495879700fe154c084405d800a24a44728095010e01fc08189211172167c138805d07cd018644f805b12421d4c002859f0c1e24a404a808712561c6c42a885b10a628944168a0f0fb6056c2898c090d8622e4517879080bb140427d81f480770d6c3da80e913b900de0668bcb0149003e10a81d703e500160028759001d00a603d808680270824043400f818200143a6892b00c201d40098037001e01840028095010a316420a81d88027249402e8221006e003c0308013000a248c0bc825d0102214c50780290076049a040c971012a01fc490403b95a615e401d405d8026003c03085b3000a05e43198088806f003c0f78013006e018412b81ef01a9) (ReplayFast.packedGroup 6 0x6c01e802100d60092010c021006d00f65ae800b126e24bc79a804300d100de005800100aa00940208093007a01c4413402595ee1c6c2a8885500ce141a00dcb5d006a144400a84f90016006c7bb806b10aa214c57b8a0f000624b412988e7023e24ba001ca250e4a03ac41085cd012e125c03a8777000605143f9401b80020154010801b158e07644238024806300d400a800b000200a40188f7700d621544298af71042289450785570ab21c9401b892d126e239c67689ed072e04ea01bcaf70ab2155c2a8800999d2002201ac0150016000402a826b012201ec0478165008e2d7400e80331ed617343be80a310d6381a019caf70aa2028a00ec051074a025200ac00b003a1bdc01a801d0cea24b433c86f71b3619a40058001005200cc04d804b222a3d5452583950746239c01b86bb002900766cd801d0067000402a87170b7e027c04e80ae803b366c00e802b00160004023802900d500764908053006623940058fb3003a247a019cd9b00020244047803301390166077805880a7366c023807880530154010802916a60f7c2df80b305a2027c193404780020154028802d00f6027405980b1083e11e482f403780aa0144016807b013a02cc10280b104c23de402f841f183500c602a806f008e00dc03280191fa201ca017c0550b721b7c01780aa804f0e5452540138f0a01d40b782248017004c0298001001601540184005804e0012004c009041d02ce147800481630a4400240ad83a60012026c04d000902ae3468004806700cc00240a786260012051c2670009028606f8004813f26d4002409d855e001204cd0a1000902560648004812304a4002408f813e0012045c995000902164db80048107287c002400d801a001203fc1b5000901f60e4800480f70a0c00240778e86001203ac00917c101c66ef800480df429c002406586ce0012031cc2f000901865cb800480b72bf400240599036001202bc2b100090156140800480a30d74002402d86020012010c2f30009002e044802b00fe002c01f80130002007c3cb8021000a004c0008281005900866cd802101ee21a2018c005060e05fc0288030805300140b8819e8017004c03c4001800200a402a806b05b2002c015800504fe11647b48df11dc608f41684055800200a4071802902060014014827f005900a60098001005200ac002800b04fe000416c83b11be210dc11e8a64809f010405082ed0145002e00580808097026c17280a28093015400240458dae137c387404391120bb44734041809223ca01ec88b05da23a2005c00b00f100b6021800480170224005802a805322e417288868017233c005800500520004002826b05b201ec31c8859005a0a0c2718425089e244438785070a161ab42a8829106821e0445c402d805a0012005c00504fe18e400580610506138c212845e8003000404440359a3e14a2000c001006a020201dc00503360bcc01e4035806a00060008039811e00aa01ac079000a00a40008035002f00ac0028c330812030c06e8017009600b42ce8d9b0a1612a4434840d1f262d440b285d1123d00d61b8802a8003022401c80870076000401a40118c16004201dc039010e000402b871b10aa20844908925123e19d442b8a751d7900e60008053002701ec00240018112004c000862b0022021a018cf190009004e00281770003000401f8013058e1c6c42a8a2519a9008e6748c2c80271d4c000c07900020202008c4270009000600282a10056247c0088089007617f401180011282241c46e88f3118e167c307834504f2068438d885510a621746e98821144a1f9427587db0efe025c55c831b063a052461d400192420044044803b006217f401185110c1e1c6c42a885b10a620b450787db1f0e00040208039002622c2018c031119100e61cd8279141e1f6c6038d21148200e2020c8b3138e09e40a5403b800a008c01440398226161a009c3450e362c9c42a885310ba374c2ad8a25141e1dfc1a58cb11632299c11583d48023022401181031256247c4678921000a09fc0d1805900250006008805919da22ec711827907363874000898500dd008e044803900620b1c1a2802307a217f438d8b2710aa214c42e8dd3144a283c3bf8dc507aa0f5c10584990f0a360c4954039919e239401c891f125601644904039800a008c03b82051491008e044802311ca00c41638005068a1c6c3da88550aa2289428485071b8a106c4da8d9a8063029c46988dd11a21bdc00e4023800a09fc141800b0046109428f851b011608b426384ff0101008e002827f0346004e00581d90a3500261498005800a014c00480c080230e7c6af40098022004c0048221027e00e2010c7230aa623e2004c01101ca0022009c0110026088401c83110055005638d8853141e0acc3c788010f92216c04888450222136c37e40118112004401081ab002a171400280090f2e227c4908925020e22e44438971012209c442a885b10a6261401d8a250fa620b43ed83590f161e1c3c287b1004605b43538770804706245cf82bf00e20e02010c009002204841d88011216a0a14043401382660022008c0890012227c0278221002a00140098921124a041c45c827100761e5c048897110aa28941ac80110fee1e1c3e988090b8a008447c85530496011403240218382008c2a88af7162a19a401089228047)) (q (ReplayFast.packedGroup 4 0x142200bc0010006014402a802d00fe1c5a003c79700aa16e401786df015602945398085077e001a004c0150f2e000c005800100aa00fc36a87531b36007c7bb806b10aa214c57b8821144a20c4392891f12460d042d08dbd02ca0b7c310805700120df40064015810201e400580870056000c1b8801680270004028800b00aa1884016809100f601dc135807d00fe011413e805904a1000e001800f8016021a004c5590aae173404b8075028a050c3c684ed0a62192448740038056005400080030012003c0058001003e01ac02a87170b3a1e5c7bb8af710aa214c2a885570ab2208451288310fb6008c39288e51242247c49183550b9a1b04009400f8002015438b800b005216fc035809f102e2bda004c0550e2e1e5c028802d01221d4c03180830166170c48480d880070054005801b00062d74004804f004a24c44968937015224ba004c01b002a002c0008055012201ec004804b0065002604783a5003a069c04c40038036005400580010052026c0258af70aa200840018931125a24dc01388e68007000400a800b003600a40258af70aa21c6c42a8a250e4a0084075882109f2000c2ab80088007289439283410aa20004288805500da000c7e881ed0b3a1b74333804d03ee003a010c0550122028c03d401b802a002c01a803116ba) (ReplayFast.packedGroup 3 0xc1000e000402a8cf1000a000c48f8613124900160028007001604fa002c0070072002c0438007001200ec001860b001600ac02e808d04d20012004c0070142004a003c00f000e00440014007858e000a002c0030c16000402a8237000a019400c80f5109a3f4402d841b079a04940244005884a138c28589110019000e044800b010e00040048015003e0014005806b0002000c02a8717014e022c28680ad0aa2001a00ac005015e00260028078800f0d043da40058006018400040038112002c043800100aa000c00a8009000e366c00f800b002e01ac57b8551000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440093 : (runProg 6 (evenMask 217) (s2440093,get4 s2440093 0) p2440093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h84 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2440093 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u65 Z1673 65),(R Z2641 u123 123)⟩,⟨⟨Z506,Z4018,Z506,Z506⟩,(R u121 Z1249 121),Z1892,Z2780⟩,⟨⟨(R u70 Z679 70),Z4119,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1412 84),(R u44 Z2130 44),(R u128 Z2887 128)⟩,⟨Z889,Z1530,Z2396,Z3341⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1725,(R u84 Z2680 84)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R Z1294 u58 58),(R u70 Z1941 70),Z2800⟩,⟨⟨(R u71 Z726 71),(R (R Z4141 u48 48) u112 112),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),(R (R Z2221 u108 108) u123 123),Z3158⟩,⟨Z939,Z1552,(R u57 Z2493 57),Z3441⟩⟩,⟨⟨⟨Z421,Z3827,Z421,Z421⟩,(R u71 Z1148 71),(R u100 Z1780 100),Z2713⟩,⟨⟨(R Z601 u5 5),Z4073,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1347 u59 59),(R u7 Z1978 7),Z2818⟩,⟨⟨(R u1 Z795 1),Z4157,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2306,(R u128 Z3245 128)⟩,⟨(R u84 Z995 84),Z1578,(R u121 Z2532 121),Z3521⟩⟩,⟨⟨⟨Z466,Z3868,Z466,Z466⟩,(R u84 Z1194 84),(R (R u100 Z1847 100) u108 108),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4092,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u100 Z2043 100),Z2844⟩,⟨(R u65 Z837 65),Z1510,Z2360,(R u128 (R Z3313 u112 112) 128)⟩,⟨Z1034,(R u128 Z1620 128),(R Z2588 u122 122),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),(R u65 Z1685 65),(R Z2646 u123 123)⟩,⟨⟨Z516,Z4025,Z516,Z516⟩,(R u121 Z1257 121),(R Z1902 u69 69),Z2784⟩,⟨⟨(R u7 Z691 7),Z4123,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1416 84),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u128 Z2896 128)⟩,⟨Z913,Z1534,Z2419,Z3376⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R u100 Z1733 100),Z2684⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,Z1312,(R u70 Z1949 70),Z2804⟩,⟨⟨(R u71 Z732 71),(R (R Z4145 u48 48) u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R u44 Z2233 44),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u84 Z979 84),Z1563,(R u57 Z2502 57),Z3472⟩⟩,⟨⟨⟨Z437,Z3833,Z437,Z437⟩,(R u71 Z1155 71),Z1789,(R Z2725 u61 61)⟩,⟨⟨Z612,Z4077,Z612,Z612⟩,Z1354,(R u71 Z1994 71),Z2830⟩,⟨⟨(R u1 Z804 1),Z4161,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2325 u105 105) u125 125),(R u128 Z3291 128)⟩,⟨(R u84 Z999 84),Z1583,Z2548,Z3545⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3876,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u84 Z1202 84),(R (R u100 Z1851 100) u108 108),Z2753⟩,⟨⟨(R u6 Z651 6),Z4096,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1388,(R u57 Z2070 57),Z2849⟩,⟨Z863,Z1514,Z2365,Z3317⟩,⟨Z1041,(R u128 Z1629 128),(R Z2593 u122 122),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3735,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),Z1701,Z2652⟩,⟨⟨(R Z524 u67 67),Z4029,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1263,(R u6 Z1914 6),Z2788⟩,⟨⟨(R u7 Z700 7),Z4128,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,Z2170,(R u57 Z2927 57)⟩,⟨(R u84 Z925 84),Z1539,Z2424,Z3384⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3803,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1760,(R u84 Z2688 84)⟩,⟨⟨(R Z577 u108 108),Z4064,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1320 u122 122),Z1958,Z2808⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4149,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1466,Z2281,(R u128 Z3200 128)⟩,⟨(R u84 Z983 84),Z1567,(R u121 Z2516 121),Z3495⟩⟩,⟨⟨⟨Z450,Z3854,Z450,Z450⟩,Z1172,(R u100 Z1829 100),Z2730⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,(R Z1371 u123 123),(R u71 Z2002 71),Z2835⟩,⟨⟨(R u65 Z821 65),Z4165,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,Z2329,(R u128 Z3297 128)⟩,⟨(R u84 Z1003 84),Z1587,(R Z2566 u58 58),Z3563⟩⟩,⟨⟨⟨Z480,Z3881,Z480,Z480⟩,(R u57 Z1220 57),(R Z1874 u5 5),Z2760⟩,⟨⟨(R u70 Z664 70),Z4100,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u57 Z2080 57),Z2855⟩,⟨(R u84 Z873 84),Z1519,(R Z2377 u112 112),Z3321⟩,⟨(R Z1051 u69 69),(R u1 Z1644 1),Z2613,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3756,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R u100 Z1720 100),(R u100 Z2676 100)⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,Z1274,(R u6 Z1925 6),Z2793⟩,⟨⟨(R u71 Z717 71),Z4133,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2214,Z3052⟩,⟨(R u84 Z931 84),Z1544,(R Z2432 u112 112),Z3412⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u100 Z1774 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨Z584,(R (R Z4069 u48 48) u112 112),Z584,Z584⟩,Z1336,(R u7 Z1968 7),Z2813⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4153,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R Z1477 u125 125),(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u84 Z991 84),Z1572,(R u121 Z2525 121),Z3501⟩⟩,⟨⟨⟨Z457,Z3861,Z457,Z457⟩,(R (R Z1189 u8 8) u20 20),(R u100 Z1837 100),Z2738⟩,⟨⟨(R Z628 u69 69),Z4087,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,Z2011,Z2839⟩,⟨(R u65 Z830 65),Z1499,Z2339,(R u128 Z3305 128)⟩,⟨(R Z1025 u5 5),(R Z1612 u64 64),Z2577,Z3570⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3885,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1229 57),Z1884,Z2768⟩,⟨⟨(R u70 Z673 70),(R (R Z4115 u48 48) u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1406 84),Z2117,(R Z2880 u64 64)⟩,⟨Z880,Z1525,Z2382,Z3328⟩,⟨Z1057,(R u1 Z1653 1),Z2626,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),(R u65 Z1676 65),(R Z2642 u123 123)⟩,⟨⟨Z507,Z4019,Z507,Z507⟩,(R u121 Z1251 121),Z1895,Z2781⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,Z1413,(R Z2142 u58 58),(R u128 Z2890 128)⟩,⟨(R Z896 u66 66),Z1531,Z2398,Z3372⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1727,(R u100 Z2681 100)⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R Z1295 u58 58),(R u70 Z1944 70),Z2801⟩,⟨⟨(R u71 Z727 71),(R (R Z4142 u48 48) u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,(R (R Z2222 u105 105) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z942,Z1553,(R u57 Z2496 57),Z3445⟩⟩,⟨⟨⟨Z424,Z3828,Z424,Z424⟩,(R u71 Z1150 71),Z1783,(R Z2721 u61 61)⟩,⟨⟨(R Z602 u5 5),Z4074,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1350,(R u71 Z1988 71),Z2823⟩,⟨⟨(R u1 Z798 1),Z4158,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,Z2311,(R u128 Z3246 128)⟩,⟨(R u84 Z996 84),Z1579,Z2537,Z3522⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3873,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u84 Z1196 84),(R u100 Z1848 100),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4093,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1382,(R u100 Z2049 100),Z2845⟩,⟨Z840,Z1511,Z2361,(R u128 (R Z3314 u112 112) 128)⟩,⟨Z1035,(R u128 Z1622 128),(R Z2589 u122 122),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),(R Z1687 u105 105),Z2647⟩,⟨⟨Z519,Z4026,Z519,Z519⟩,(R u121 Z1258 121),(R Z1903 u69 69),Z2785⟩,⟨⟨(R u7 Z694 7),(R (R Z4124 u48 48) u112 112),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u128 Z2899 128)⟩,⟨Z916,Z1535,Z2420,Z3378⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3787,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),Z1736,(R u100 Z2685 100)⟩,⟨⟨Z574,Z4061,Z574,Z574⟩,(R Z1317 u122 122),(R u70 Z1950 70),Z2805⟩,⟨⟨Z735,(R (R Z4146 u48 48) u112 112),Z735,Z735⟩,Z1460,(R u44 Z2239 44),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u84 Z980 84),Z1564,(R u57 Z2503 57),Z3488⟩⟩,⟨⟨⟨Z440,Z3835,Z440,Z440⟩,(R u71 Z1156 71),(R Z1798 u67 67),(R Z2726 u61 61)⟩,⟨⟨Z613,Z4079,Z613,Z613⟩,Z1360,(R u71 Z1997 71),Z2832⟩,⟨⟨(R u1 Z806 1),Z4162,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R Z2326 u125 125),(R u128 Z3292 128)⟩,⟨(R u84 Z1000 84),Z1584,(R Z2562 u58 58),Z3546⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3877,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u84 Z1207 84),Z1852,Z2754⟩,⟨⟨(R u6 Z653 6),Z4097,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u57 Z2074 57),Z2850⟩,⟨(R (R Z866 u2 2) u20 20),Z1516,Z2372,Z3318⟩,⟨Z1043,(R u128 Z1633 128),Z2594,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3737,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1710,Z2658⟩,⟨⟨(R Z525 u67 67),Z4030,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1269,(R u6 Z1918 6),Z2790⟩,⟨⟨(R u7 Z704 7),Z4129,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1421 84),(R u44 Z2175 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u84 Z926 84),Z1540,Z2425,Z3385⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3805,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1763,(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R Z578 u108 108),Z4066,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1321 u122 122),(R u7 Z1962 7),Z2810⟩,⟨⟨Z771,Z4150,Z771,Z771⟩,Z1468,Z2283,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u84 Z984 84),Z1569,(R u121 Z2519 121),Z3496⟩⟩,⟨⟨⟨Z451,Z3858,Z451,Z451⟩,Z1178,(R u100 Z1831 100),Z2732⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,(R Z1372 u123 123),(R u71 Z2003 71),Z2836⟩,⟨⟨(R u65 Z824 65),Z4166,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,Z2335,(R u128 Z3299 128)⟩,⟨Z1004,Z1598,(R Z2567 u58 58),Z3564⟩⟩,⟨⟨⟨Z484,Z3882,Z484,Z484⟩,(R u57 Z1223 57),Z1880,Z2762⟩,⟨⟨(R u70 Z667 70),Z4101,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1403 84),(R u57 Z2081 57),Z2856⟩,⟨(R u84 Z875 84),Z1520,(R Z2378 u112 112),Z3323⟩,⟨(R Z1053 u69 69),(R u1 Z1647 1),(R Z2615 u59 59),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3757,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u100 Z1721 100),(R u84 Z2677 84)⟩,⟨⟨(R u44 Z531 44),Z4050,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1291 u58 58),(R u70 Z1935 70),Z2794⟩,⟨⟨(R u71 Z720 71),Z4137,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u84 Z933 84),Z1547,(R Z2433 u112 112),Z3415⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3823,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R u100 Z1775 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨Z590,Z4070,Z590,Z590⟩,(R Z1344 u59 59),(R u7 Z1971 7),Z2814⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4154,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,(R Z1478 u125 125),(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u84 Z992 84),Z1573,(R u121 Z2528 121),Z3505⟩⟩,⟨⟨⟨Z459,Z3862,Z459,Z459⟩,(R u84 Z1190 84),(R u100 Z1838 100),Z2739⟩,⟨⟨(R Z630 u69 69),Z4088,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1376,(R (R (R Z2033 u8 8) u36 36) u48 48),Z2840⟩,⟨(R u65 Z832 65),Z1500,Z2346,(R u128 Z3308 128)⟩,⟨(R Z1027 u5 5),(R Z1613 u64 64),Z2579,Z3572⟩⟩,⟨⟨⟨Z501,Z3886,Z501,Z501⟩,(R u57 Z1231 57),Z1886,Z2770⟩,⟨⟨(R u70 Z674 70),Z4116,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,(R u44 Z2121 44),(R Z2881 u64 64)⟩,⟨(R u84 Z882 84),Z1526,Z2393,Z3333⟩,⟨(R u6 Z1063 6),(R u1 Z1655 1),Z2627,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3696,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1073 6),(R u65 Z1679 65),(R Z2644 u123 123)⟩,⟨⟨Z510,Z4021,Z510,Z510⟩,(R u121 Z1252 121),(R Z1900 u69 69),Z2782⟩,⟨⟨Z686,Z4121,Z686,Z686⟩,Z1414,Z2161,(R u128 Z2893 128)⟩,⟨Z898,Z1532,Z2401,Z3373⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3780,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1113 7),(R u100 Z1730 100),(R u84 Z2682 84)⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,Z1303,(R u70 Z1946 70),Z2802⟩,⟨⟨(R u71 Z729 71),(R (R Z4143 u48 48) u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R u44 Z2226 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z950 u67 67),Z1561,(R u57 Z2497 57),Z3446⟩⟩,⟨⟨⟨Z431,Z3829,Z431,Z431⟩,(R u71 Z1152 71),Z1784,(R Z2722 u61 61)⟩,⟨⟨Z609,Z4075,Z609,Z609⟩,Z1351,(R u71 Z1991 71),Z2824⟩,⟨⟨(R u1 Z800 1),Z4159,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1485,Z2317,(R u128 Z3247 128)⟩,⟨(R u84 Z997 84),Z1581,Z2541,Z3524⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3874,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1198,(R (R u100 Z1849 100) u108 108),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),(R (R Z4094 u48 48) u112 112),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R (R Z2061 u72 72) u112 112),Z2846⟩,⟨Z845,Z1512,Z2362,(R u128 (R Z3315 u112 112) 128)⟩,⟨Z1037,(R u128 Z1623 128),(R Z2591 u122 122),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3719,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1086 70),Z1693,Z2648⟩,⟨⟨(R Z521 u67 67),Z4027,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1260 121),Z1905,Z2786⟩,⟨⟨(R u7 Z695 7),Z4125,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u84 Z1418 84),(R (R Z2168 u105 105) u122 122),(R u128 Z2900 128)⟩,⟨(R (R Z919 u3 3) u20 20),Z1536,Z2421,Z3380⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),(R Z1744 u66 66),(R u84 Z2686 84)⟩,⟨⟨(R Z575 u108 108),Z4062,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1318 u122 122),(R u70 Z1951 70),Z2806⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,Z1462,Z2276,(R u128 Z3198 128)⟩,⟨(R u84 Z981 84),Z1565,(R u57 Z2505 57),Z3489⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3837,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1158,(R u100 Z1826 100),Z2727⟩,⟨⟨Z616,Z4080,Z616,Z616⟩,Z1365,(R u71 Z1999 71),Z2833⟩,⟨⟨(R u1 Z808 1),Z4163,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R (R Z2327 u105 105) u125 125),(R u128 Z3294 128)⟩,⟨(R u84 Z1001 84),Z1585,(R Z2563 u58 58),Z3550⟩⟩,⟨⟨⟨Z474,Z3879,Z474,Z474⟩,(R Z1213 u72 72),Z1866,Z2755⟩,⟨⟨Z656,Z4098,Z656,Z656⟩,Z1394,(R u57 Z2076 57),Z2853⟩,⟨(R (R Z868 u2 2) u20 20),Z1517,Z2374,Z3319⟩,⟨Z1045,Z1634,Z2601,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3739,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R (R Z1715 u2 2) u36 36),Z2674⟩,⟨⟨(R Z526 u67 67),Z4031,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1270,(R u6 Z1920 6),Z2791⟩,⟨⟨(R u7 Z706 7),Z4131,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1424,(R u44 Z2177 44),(R u121 Z2943 121)⟩,⟨(R u84 Z928 84),Z1541,Z2427,Z3388⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3806,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R (R Z1768 u3 3) u36 36),(R u100 Z2690 100)⟩,⟨⟨(R Z579 u108 108),Z4067,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1322,(R u7 Z1965 7),Z2811⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,Z1471,Z2287,Z3211⟩,⟨(R u84 Z985 84),Z1570,(R u121 Z2522 121),Z3498⟩⟩,⟨⟨⟨Z453,Z3859,Z453,Z453⟩,(R (R Z1184 u8 8) u20 20),(R u100 Z1832 100),Z2733⟩,⟨⟨Z625,Z4085,Z625,Z625⟩,(R Z1373 u123 123),(R u71 Z2004 71),Z2837⟩,⟨⟨(R u65 Z826 65),Z4167,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1496,Z2336,(R u128 Z3301 128)⟩,⟨Z1019,(R Z1609 u64 64),Z2570,Z3566⟩⟩,⟨⟨⟨Z490,Z3883,Z490,Z490⟩,(R u57 Z1225 57),Z1881,Z2764⟩,⟨⟨(R u70 Z668 70),Z4113,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u57 Z2083 57),Z2857⟩,⟨Z876,Z1522,(R Z2379 u112 112),Z3325⟩,⟨(R Z1055 u69 69),(R u1 Z1649 1),(R Z2616 u59 59),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3763,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),(R u100 Z1722 100),Z2678⟩,⟨⟨(R u44 Z540 44),Z4052,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),(R u70 Z1938 70),Z2796⟩,⟨⟨(R u71 Z721 71),Z4139,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u128 Z3096 128)⟩,⟨Z935,Z1549,Z2488,Z3417⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3824,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u100 Z1777 100),Z2700⟩,⟨⟨Z596,Z4071,Z596,Z596⟩,(R Z1345 u59 59),(R u7 Z1976 7),Z2815⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4155,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,(R Z1479 u125 125),(R Z2300 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u84 Z993 84),Z1575,(R u121 Z2529 121),Z3517⟩⟩,⟨⟨⟨Z460,Z3864,Z460,Z460⟩,Z1191,(R u100 Z1841 100),Z2745⟩,⟨⟨(R Z631 u69 69),Z4089,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1378,(R u100 Z2038 100),Z2841⟩,⟨(R u65 Z834 65),Z1508,Z2348,(R u128 (R Z3311 u112 112) 128)⟩,⟨Z1031,Z1614,Z2583,Z3574⟩⟩,⟨⟨⟨Z503,Z4016,Z503,Z503⟩,(R u57 Z1232 57),Z1889,Z2771⟩,⟨⟨(R u70 Z676 70),Z4117,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1409 84),Z2124,(R Z2884 u64 64)⟩,⟨(R u84 Z884 84),Z1528,Z2394,Z3335⟩,⟨(R u6 Z1065 6),(R u1 Z1659 1),Z2633,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),(R u65 Z1682 65),(R Z2645 u123 123)⟩,⟨⟨Z513,(R (R Z4024 u48 48) u112 112),Z513,Z513⟩,(R u121 Z1255 121),(R Z1901 u69 69),Z2783⟩,⟨⟨(R u7 Z688 7),Z4122,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u84 Z1415 84),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u128 Z2894 128)⟩,⟨Z911,Z1533,(R Z2404 u48 48),Z3375⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R u100 Z1731 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z561,Z4059,Z561,Z561⟩,Z1307,(R u70 Z1947 70),Z2803⟩,⟨⟨(R u71 Z730 71),(R (R Z4144 u48 48) u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u44 Z2227 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u84 Z978 84),Z1562,(R u57 Z2499 57),Z3458⟩⟩,⟨⟨⟨Z433,Z3830,Z433,Z433⟩,(R u71 Z1153 71),Z1786,(R Z2724 u61 61)⟩,⟨⟨Z610,Z4076,Z610,Z610⟩,Z1353,(R u71 Z1993 71),Z2829⟩,⟨⟨(R u1 Z802 1),Z4160,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R (R Z2323 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u84 Z998 84),Z1582,Z2545,Z3539⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3875,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u84 Z1200 84),(R (R u100 Z1850 100) u108 108),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z648 6),Z4095,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u57 Z2067 57),Z2847⟩,⟨Z854,Z1513,Z2363,(R u128 (R Z3316 u112 112) 128)⟩,⟨Z1039,(R u128 Z1626 128),(R Z2592 u122 122),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3733,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u70 Z1089 70),Z1699,Z2649⟩,⟨⟨(R Z522 u67 67),Z4028,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1261 121),(R u6 Z1912 6),Z2787⟩,⟨⟨(R u7 Z697 7),Z4127,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1419 84),(R (R Z2169 u108 108) u122 122),Z2908⟩,⟨(R (R Z921 u3 3) u20 20),Z1538,Z2422,Z3382⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3801,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),Z1746,(R u100 Z2687 100)⟩,⟨⟨(R Z576 u108 108),Z4063,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1319 u122 122),Z1952,Z2807⟩,⟨⟨Z742,Z4148,Z742,Z742⟩,Z1465,Z2278,(R u128 Z3199 128)⟩,⟨(R u84 Z982 84),Z1566,(R u57 Z2506 57),Z3491⟩⟩,⟨⟨⟨Z448,Z3839,Z448,Z448⟩,Z1163,(R u100 Z1828 100),Z2729⟩,⟨⟨Z618,(R (R Z4082 u48 48) u112 112),Z618,Z618⟩,(R Z1370 u123 123),(R u71 Z2000 71),Z2834⟩,⟨⟨(R u1 Z811 1),Z4164,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,(R (R Z2328 u105 105) u125 125),(R u128 Z3295 128)⟩,⟨(R u84 Z1002 84),Z1586,(R Z2565 u58 58),Z3551⟩⟩,⟨⟨⟨Z477,Z3880,Z477,Z477⟩,Z1216,Z1869,Z2758⟩,⟨⟨(R u70 Z661 70),Z4099,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1400 u20 20),(R u57 Z2078 57),Z2854⟩,⟨(R u84 Z872 84),Z1518,(R Z2376 u112 112),Z3320⟩,⟨Z1048,Z1640,Z2607,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R (R Z1716 u2 2) u36 36),Z2675⟩,⟨⟨Z527,Z4048,Z527,Z527⟩,Z1271,(R u6 Z1923 6),Z2792⟩,⟨⟨(R u71 Z714 71),(R (R Z4132 u48 48) u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R Z2196 u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u84 Z929 84),Z1543,(R Z2430 u112 112),Z3390⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3816,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1132,(R u100 Z1773 100),(R u84 Z2691 84)⟩,⟨⟨Z580,Z4068,Z580,Z580⟩,Z1327,(R u7 Z1967 7),Z2812⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4152,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R Z1476 u125 125),Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u84 Z986 84),Z1571,(R u121 Z2523 121),Z3500⟩⟩,⟨⟨⟨Z454,Z3860,Z454,Z454⟩,(R (R Z1186 u8 8) u20 20),(R u100 Z1835 100),Z2736⟩,⟨⟨(R Z627 u69 69),Z4086,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1374 u123 123),Z2005,Z2838⟩,⟨(R u65 Z828 65),Z1497,Z2337,(R u128 Z3303 128)⟩,⟨Z1022,(R Z1610 u64 64),Z2574,Z3568⟩⟩,⟨⟨⟨Z493,Z3884,Z493,Z493⟩,(R u57 Z1226 57),Z1883,Z2767⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2086,Z2859⟩,⟨Z878,Z1523,(R Z2381 u112 112),Z3327⟩,⟨(R Z1056 u69 69),(R u1 Z1650 1),(R Z2618 u59 59),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1724,(R u100 Z2679 100)⟩,⟨⟨(R u44 Z543 44),(R (R Z4055 u48 48) u112 112),(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),(R u70 Z1940 70),Z2797⟩,⟨⟨(R u71 Z723 71),(R (R Z4140 u48 48) u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z937,Z1550,(R u57 Z2490 57),Z3425⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3826,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1146 71),(R u100 Z1778 100),Z2707⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,(R Z1346 u59 59),(R u7 Z1977 7),Z2817⟩,⟨⟨Z792,Z4156,Z792,Z792⟩,(R Z1480 u125 125),Z2304,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u84 Z994 84),Z1576,(R u121 Z2531 121),Z3519⟩⟩,⟨⟨⟨Z463,Z3866,Z463,Z463⟩,Z1193,(R (R u100 Z1846 100) u108 108),(R Z2747 u125 125)⟩,⟨⟨Z633,Z4091,Z633,Z633⟩,Z1379,Z2040,Z2843⟩,⟨(R u65 Z835 65),Z1509,(R Z2351 u48 48),(R u128 Z3312 128)⟩,⟨Z1032,(R u128 Z1617 128),Z2586,Z3575⟩⟩,⟨⟨⟨Z504,Z4017,Z504,Z504⟩,(R u121 Z1246 121),Z1890,Z2776⟩,⟨⟨(R u70 Z677 70),Z4118,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1410 84),(R u44 Z2128 44),(R Z2885 u64 64)⟩,⟨(R u84 Z886 84),Z1529,Z2395,Z3339⟩,⟨(R u6 Z1067 6),(R u65 Z1670 65),Z2639,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440093 ok2440093)
