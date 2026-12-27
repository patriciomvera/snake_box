import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127525053) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 116560715481146) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 14832787611)) (node (node (lf 47832447049751) (lf 3244303) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783085) (lf 138553901154406) (lf 106114751783085) (lf 106114751783085)) (lf 954875284611965122) (lf 53332690051161)) (node (node (lf 14832345237) (lf 3522881) (lf 14832345237) (lf 14832345237)) (lf 855784546461073558) (lf 7315628109) (lf 129757741613220)) (node (node (lf 55528894341157) (lf 3449251) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 51133264076821) (lf 139104127590605))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 10805764233) (lf 3277083) (lf 10805764233) (lf 10805764233)) (lf 3959840787) (lf 127007083520195) (lf 141302345490641)) (node (node (lf 12819112095) (lf 3227987) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 7449747535) (lf 127008761233574)) (node (node (lf 1026919682631073957) (lf 3441023) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557138589) (lf 52232775720983) (lf 140203773485287))) (node (node (node (lf 1812127763) (lf 1157564759124410560) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 123159530176596) (lf 15906250925) (lf 15906250925)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 972878685320429704) (lf 3195179) (lf 972878685320429704) (lf 972878685320429704)) (lf 33538930286613) (lf 5973286921) (lf 6778806307)) (node (node (lf 12953329823) (lf 3342687) (lf 12953329823) (lf 12953329823)) (lf 16711622825) (lf 8781650092566125297862) (lf 59930565173323)) (node (node (lf 100617059360931) (lf 136350717116456) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 66526426882133) (lf 811059))) (node (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 15101321423)) (node (node (lf 6241361947) (lf 3522871) (lf 6241361947) (lf 6241361947)) (lf 1499191) (lf 13893214411) (lf 8634112179769926238370)) (node (node (lf 11208532131) (lf 3457387) (lf 11208532131) (lf 11208532131)) (lf 855787295844221098) (lf 5839151171) (lf 1071986469458690218)) (node (node (lf 89462576903014139050622984) (lf 139650057355316) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117051) (lf 14564384969) (lf 140754200232120)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 126456320278586) (lf 129204361732267) (lf 129204361732267)) (lf 35738356228129) (lf 14966939803)) (node (node (lf 12282159251) (lf 3522835) (lf 12282159251) (lf 12282159251)) (node (lf 105564995961004) (lf 138554169589866) (lf 105564995961004) (lf 105564995961004)) (lf 1026937276964864197) (lf 53332555800657)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (lf 66524279136309) (lf 14832738507) (lf 7449927751)) (node (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 95507501207548606221221916) (lf 12544200348022960848916) (lf 1067481769849749676))) (node (node (node (lf 647199) (lf 140203706269886) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 139650862661696) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 15101305045)) (node (node (lf 14564139159) (lf 3244321) (lf 14564139159) (lf 14564139159)) (lf 12148170899) (lf 118211393151171) (lf 141302345441441)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (lf 12416639145) (lf 7449862223) (lf 6913040457)) (node (node (lf 56628003282983) (lf 98967321215016) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 12617969311018801217558) (lf 140203773485231))) (node (node (node (lf 10134659219) (lf 3162371) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 1736788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 10671595675) (lf 3178801) (lf 10671595675) (lf 10671595675)) (lf 11363464596172608782356) (lf 110514274869385) (lf 7181459523)) (node (node (lf 123708011454621) (lf 3490145) (lf 123708011454621) (lf 123708011454621)) (lf 94902964506261946789871642) (lf 114912858317001) (lf 109412288176133265261609034)) (node (node (lf 819750800968704162) (lf 102266661453876) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956079) (lf 53332287332425) (lf 1859763))) (node (node (node (lf 12147925139) (lf 3178761) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (lf 11953868503918762827842) (lf 140202833862871)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835947542) (lf 13893198019) (lf 59930162520133)) (node (node (lf 11476983971) (lf 3309935) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 1745107) (lf 1941613)) (node (node (lf 97318121824393) (lf 116560447045686) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117039) (lf 15101272277) (lf 8523833451)))) (node (node (node (node (lf 17717329929) (lf 1720444884832075870) (lf 17717329929) (lf 17717329929)) (node (lf 102816082649251) (lf 138550948364346) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 122060556288154)) (node (node (lf 14429905047) (lf 3277077) (lf 14429905047) (lf 14429905047)) (node (lf 3691421747) (lf 2080894) (lf 3691421747) (lf 3691421747)) (lf 56630687899719) (lf 12986944728738600452128)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (lf 35737953542185) (lf 15906513101) (lf 61029808365607)) (node (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 119311307415701) (lf 69826438324327))) (node (node (node (lf 1695903) (lf 141304358969569) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 125357748158536) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 14832804045)) (node (node (lf 12416360585) (lf 3391779) (lf 12416360585) (lf 12416360585)) (lf 12550824099) (lf 963883583378350274) (lf 9445746397716005191840)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953526453) (lf 14966989007) (lf 6912811049)) (node (node (lf 10847144907794660253730) (lf 109962437656616) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808194401697948) (lf 999917878962176198) (lf 1144045712696983726))) (node (node (node (lf 10403111059) (lf 3227907) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 14161600707) (lf 53332690001951)) (node (node (lf 10671579283) (lf 3391797) (lf 10671579283) (lf 10671579283)) (lf 99517816152213) (lf 7969930299079227113608) (lf 15772459235)) (node (node (lf 2617548835) (lf 3309923) (lf 2617548835) (lf 2617548835)) (lf 94905178124557991190806554) (lf 114912791199944) (lf 109412288176132714901618730)) (node (node (lf 1035927981531652258) (lf 117659824472116) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823216705567) (lf 123709622509781) (lf 8120901689))) (node (node (node (lf 117110136283283) (lf 3178765) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (lf 117111478853827) (lf 17114587351)) (node (node (lf 10805813403) (lf 3277117) (lf 10805813403) (lf 10805813403)) (lf 105015777091763) (lf 1679437) (lf 13134568224772871192612)) (node (node (lf 15235113123) (lf 3391859) (lf 15235113123) (lf 15235113123)) (lf 68723839311931) (lf 14430134467) (lf 68726792429645)) (node (node (lf 828759099802173604) (lf 126456051843126) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551866551) (lf 136904298930377) (lf 1711436586065690716)))) (node (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 117660629778496) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 53332555767885)) (node (node (lf 10805764245) (lf 3277079) (lf 10805764245) (lf 10805764245)) (lf 3959873587) (lf 12027736546106405347394) (lf 141302345490653)) (node (node (lf 6375596055) (lf 3457357) (lf 6375596055) (lf 6375596055)) (lf 11511308769138242404392) (lf 8707854109071898132676) (lf 127008828350631)) (node (node (lf 810742502202319010) (lf 3539325) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100906021045) (lf 972894631594852500) (lf 69826438291535))) (node (node (node (lf 1543675923) (lf 141304224751809) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 16980353181)) (node (node (lf 828750302433935496) (lf 3227943) (lf 828750302433935496) (lf 828750302433935496)) (lf 33538930286643) (lf 44535120453701) (lf 1859683)) (node (node (lf 1297071879269629980) (lf 3342685) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 16711622837) (lf 16040714443) (lf 8120770601)) (node (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 999917328870719638) (lf 1007715))) (node (node (node (lf 7748434236364146507923) (lf 3326211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 1753174) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 69825364418591)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 972891882211803272) (lf 15504007363)) (node (node (lf 3422871587) (lf 3424615) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 1728595) (lf 131407411962059)) (node (node (lf 3288670247) (lf 128654940913716) (lf 3288670247) (lf 3288670247)) (lf 96114251527134608588390430) (lf 123709622509769) (lf 17181909176))) (node (node (node (lf 117110136348821) (lf 3293453) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 139653278580836) (lf 35737416605737) (lf 35737416605737)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (lf 855785096552530086) (lf 6241787981) (lf 129757741859012)) (node (node (lf 29140078338083) (lf 3252619) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860077) (lf 1744981) (lf 130307900350669)) (node (node (lf 828759099802157192) (lf 138550679928886) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833759) (lf 9150593986187843240136) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548883) (lf 140754468831452) (lf 548883) (lf 548883)) (node (lf 10994520702001000833058) (lf 117660227125306) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 14832722075)) (node (node (lf 1252030385236402194) (lf 3260687) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106114751783081) (lf 139653412798566) (lf 106114751783081) (lf 106114751783081)) (lf 1026932878649893058) (lf 53332690051105)) (node (node (lf 14832607389) (lf 3547567) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 100344827939109294114947140) (lf 1892455)) (node (node (lf 10773348923201055662114) (lf 3473785) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311901) (lf 12544200349672429731908) (lf 139104127590573))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 1572928) (lf 3288703019) (lf 3288703019)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 14563942551) (lf 3440925) (lf 14563942551) (lf 14563942551)) (lf 12282405043) (lf 118211393167559) (lf 141302345490593)) (node (node (lf 14966595743) (lf 3277139) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 6375989323) (lf 130857387475110)) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 52232641470487) (lf 131407411994831))) (node (node (node (lf 5570224147) (lf 1157564759124213952) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 972878685320413320) (lf 3244331) (lf 972878685320413320) (lf 972878685320413320)) (lf 31339638464533) (lf 99135164195684672269221896) (lf 7181492323)) (node (node (lf 15100813471) (lf 3375457) (lf 15100813471) (lf 15100813471)) (lf 9150449853405433594024) (lf 53331750412365) (lf 59930565173291)) (node (node (lf 127005338427555) (lf 138549740404776) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 53332287348809) (lf 679987))) (node (node (node (lf 1243022086335799314) (lf 3514795) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 17114603743)) (node (node (lf 2214830101) (lf 3178809) (lf 2214830101) (lf 2214830101)) (lf 34638307680279) (lf 13758980291) (lf 1876069)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (lf 855787295844221082) (lf 5839151123) (lf 1071986469458493610)) (node (node (lf 97318121824421) (lf 102266795671606) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 16711885015) (lf 8523849851)))) (node (node (node (node (lf 1597587) (lf 1153060608667254972) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 128655343566906) (lf 102815948431523) (lf 102815948431523)) (lf 35738222010401) (lf 14161633435)) (node (node (lf 14429642899) (lf 3178773) (lf 14429642899) (lf 14429642899)) (node (lf 105564995961000) (lf 139653681234026) (lf 105564995961000) (lf 105564995961000)) (lf 1630279) (lf 53332555800609)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (lf 35737953558569) (lf 15906480331) (lf 7449927719)) (node (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 117112149942421) (lf 1135037413930401964))) (node (node (node (lf 647215) (lf 141304359002361) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 141300197630113) (lf 15101305037)) (node (node (lf 10805747849) (lf 3277089) (lf 10805747849) (lf 10805747849)) (lf 12550856883) (lf 127007486173379) (lf 141302345375905)) (node (node (lf 12819095703) (lf 3490133) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 100949364644900102929465414) (lf 6913040425)) (node (node (lf 56628540153895) (lf 100066832859176) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 12617996333166656798742) (lf 140203773452495))) (node (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 1826911)) (node (node (lf 10537361555) (lf 3211569) (lf 10537361555) (lf 10537361555)) (lf 11363446580124630417428) (lf 119311039013063) (lf 7181459491)) (node (node (lf 15101075617) (lf 3514795) (lf 15101075617) (lf 15101075617)) (lf 94905178124558541550665770) (lf 123709085573325) (lf 109412288176133265261609002)) (node (node (lf 1035923583082487970) (lf 105565196386356) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823350956063) (lf 66526963769429) (lf 1728691))) (node (node (node (lf 14295408787) (lf 3211529) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 138553498501216) (lf 16040452267) (lf 16040452267)) (lf 11953940561512800755778) (lf 123710025162911)) (node (node (lf 6241361941) (lf 3506491) (lf 6241361941) (lf 6241361941)) (lf 11437233557518980268054) (lf 15772278987) (lf 59930162520101)) (node (node (lf 12013854883) (lf 3342703) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 14295916739) (lf 68726792478821)) (node (node (lf 97318121808009) (lf 117659958689846) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117023) (lf 136903762026697) (lf 8523833403)))) (node (node (node (node (lf 13490266249) (lf 1720444884832075838) (lf 13490266249) (lf 13490266249)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 120960373571738)) (node (node (lf 118209782145171) (lf 3162391) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 47834057990211) (lf 12986944728738332016672)) (node (node (lf 4228112411) (lf 3342663) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 14832738501) (lf 13208364209366475784230)) (node (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 121510330671253) (lf 61030076833839))) (node (node (node (lf 1695919) (lf 141304358969537) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 126457259802696) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 16980353237)) (node (node (lf 14563844233) (lf 3178789) (lf 14563844233) (lf 14563844233)) (lf 12550824083) (lf 1035941177416278210) (lf 9445746397716005126304)) (node (node (lf 1318945) (lf 3539287) (lf 1318945) (lf 1318945)) (lf 136902151184565) (lf 16040730831) (lf 8121000009)) (node (node (lf 10847144912193109418018) (lf 116559507521576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9298023808194401632412) (lf 999917878962176150) (lf 1076488969238724782))) (node (node (node (lf 12013723795) (lf 3260675) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 12550660251) (lf 3424565) (lf 12550660251) (lf 12550660251)) (lf 103916265447589) (lf 936859236700815496) (lf 15369789635)) (node (node (lf 2885984291) (lf 3342691) (lf 2885984291) (lf 2885984291)) (lf 105016045559979) (lf 123159329751244) (lf 131407546245323)) (node (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 119311441764553) (lf 206716306915384))) (node (node (node (lf 12147990677) (lf 3195149) (lf 12147990677) (lf 12147990677)) (node (lf 8781505959783715651750) (lf 1867876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907571876035) (lf 14967038111)) (node (node (lf 10537361557) (lf 3309885) (lf 10537361557) (lf 10537361557)) (lf 101717107957911) (lf 6241755211) (lf 130307497681093)) (node (node (lf 8338730055520019054755) (lf 3424627) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 14430134419) (lf 68726792429613)) (node (node (lf 792726454291169416) (lf 128655075131446) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551866543) (lf 15101272265) (lf 1711436586065690684)))) (node (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 123158187999296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389105) (lf 68725987057749)) (node (node (lf 10134659209) (lf 3162395) (lf 10134659209) (lf 10134659209)) (lf 3691405347) (lf 12027736550504451858498) (lf 123710025179345)) (node (node (lf 6375858207) (lf 3490127) (lf 6375858207) (lf 6375858207)) (lf 106115288719541) (lf 1695823) (lf 131407143297191)) (node (node (lf 1026915284316102818) (lf 3359103) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100906021037) (lf 990909030104334484) (lf 69826438291503))) (node (node (node (lf 1812111379) (lf 141304224555201) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 123709890928845)) (node (node (lf 972865490509791368) (lf 3326247) (lf 972865490509791368) (lf 972865490509791368)) (lf 31339638579221) (lf 48933166964805) (lf 6913040483)) (node (node (lf 1297089471455674396) (lf 3162463) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12953526441) (lf 14966972615) (lf 1621361843396968520)) (node (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 1777753) (lf 1007699))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 12913153249393488019486)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (lf 828761849185206420) (lf 1663051) (lf 15504007331)) (node (node (lf 6644097059) (lf 3457383) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 5839167571) (lf 131407411765419)) (node (node (lf 3288670245) (lf 1474612) (lf 3288670245) (lf 3288670245)) (lf 106115691405495) (lf 136904298930391) (lf 140754200232120))) (node (node (node (lf 954862087519248530) (lf 3326221) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1369121227842879528) (lf 128658296356966) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 12684894365) (lf 3375425) (lf 12684894365) (lf 12684894365)) (lf 855785096552530070) (lf 7315529805) (lf 129757741858980)) (node (node (lf 55528894275619) (lf 3375481) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 48933972369429) (lf 130307900350637)) (node (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (lf 7084410014100092207262) (lf 14967087307) (lf 141304224653533))))) (node (node (node (node (node (lf 548899) (lf 140754468831420) (lf 548899) (lf 548899)) (node (lf 10994736874783114616866) (lf 123157785346106) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260921) (lf 14967005387)) (node (node (lf 1252047977422446610) (lf 3293455) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 106114751766697) (lf 1917034) (lf 106114751766697) (lf 106114751766697)) (lf 1026937276696404162) (lf 53332690018385)) (node (node (lf 8117414157133615939732) (lf 3391811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558581) (lf 14027432139) (lf 7449927779)) (node (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810925) (lf 12544200349672429731860) (lf 1135037413930598604))) (node (node (node (lf 13691617436) (lf 140754602934462) (lf 13691617436) (lf 13691617436)) (node (lf 3020251173) (lf 136352327729216) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 68725718556701)) (node (node (lf 12416376969) (lf 3178785) (lf 12416376969) (lf 12416376969)) (lf 12550840499) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 10671579287) (lf 3375445) (lf 10671579287) (lf 10671579287)) (lf 12953526455) (lf 6375989319) (lf 1071983720075411622)) (node (node (lf 30239321546787) (lf 3506559) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 12617996333166656897094) (lf 131407411994799))) (node (node (node (lf 5570256915) (lf 1157564758855778496) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 5570650179) (lf 139103053717709)) (node (node (lf 1269787) (lf 3260715) (lf 1269787) (lf 1269787)) (lf 33538661720085) (lf 114912455614661) (lf 6913024067)) (node (node (lf 12953329821) (lf 3408225) (lf 12953329821) (lf 12953329821)) (lf 1531963) (lf 53331750395977) (lf 61030076801067)) (node (node (lf 127005875298467) (lf 139649252048936) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 66526963769431) (lf 1666398938913718322))) (node (node (node (lf 1243039678521843730) (lf 3547567) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16040468655) (lf 128657893703776) (lf 16040468655) (lf 16040468655)) (lf 55531042054213) (lf 15101321375)) (node (node (lf 4093911069) (lf 3359035) (lf 4093911069) (lf 4093911069)) (lf 30239992635415) (lf 129206375243971) (lf 7315693667)) (node (node (lf 12013838499) (lf 3342701) (lf 12013838499) (lf 12013838499)) (lf 855787295844155546) (lf 12470386349580669698066) (lf 1062978719843958954)) (node (node (lf 101716168335525) (lf 105565330604086) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 123709622493385) (lf 8389615723)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1523770) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 122060556353738)) (node (node (lf 12282224791) (lf 3195157) (lf 12282224791) (lf 12282224791)) (node (lf 105564995944616) (lf 2031736) (lf 105564995944616) (lf 105564995944616)) (lf 47833655337027) (lf 12986944728738600517712)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (lf 66524816023607) (lf 14027432133) (lf 6912794663)) (node (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 121510599237829) (lf 1135037413527748780))) (node (node (node (lf 148439304618014) (lf 141304359002337) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315267629) (lf 117661166649416) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 16980386013)) (node (node (lf 12416458901) (lf 3293473) (lf 12416458901) (lf 12416458901)) (lf 12282388643) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (lf 16711622839) (lf 14027448523) (lf 8121016393)) (node (node (lf 56628540137507) (lf 102265856147496) (lf 56628540137507) (lf 56628540137507)) (lf 7084401006900703232156) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 12013707411) (lf 3195139) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 138552693194836) (lf 3288719403) (lf 3288719403)) (lf 15235326147) (lf 53332690001999)) (node (node (lf 12550643867) (lf 3260721) (lf 12550643867) (lf 12550643867)) (lf 11363464594523139899412) (lf 114912455614601) (lf 106993846205060452603936802)) (node (node (lf 1008911880453079196) (lf 3195235) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 94905178124558541550665754) (lf 123709085573321) (lf 109411845445267746617638954)) (node (node (lf 1035927981128999074) (lf 109963242962996) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 69823216705591) (lf 66526426865737) (lf 15168323762))) (node (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 139653010145376) (lf 12819226791) (lf 12819226791)) (lf 11953940565910847266882) (lf 140202833862815)) (node (node (lf 6241624093) (lf 3522875) (lf 6241624093) (lf 6241624093)) (lf 11437260579666835849238) (lf 15772246211) (lf 7315693605)) (node (node (lf 15235080355) (lf 3482023) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 14295916691) (lf 68726792478797)) (node (node (lf 101716168319113) (lf 123157516910646) (lf 101716168319113) (lf 101716168319113)) (lf 105015911309487) (lf 14564368585) (lf 8255266875)))) (node (node (node (node (lf 13423149193) (lf 1720444884831944766) (lf 13423149193) (lf 13423149193)) (node (lf 129205167055019) (lf 109964048269376) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 122059885199514)) (node (node (lf 118209782210711) (lf 3211543) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 56630687883331) (lf 12986944727638820388896)) (node (node (lf 6375596059) (lf 3424585) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 15906480325) (lf 131407143526599)) (node (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 990910679573217476) (lf 69826438324303))) (node (node (node (lf 13825851550) (lf 141304358772929) (lf 13825851550) (lf 13825851550)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 14832803997)) (node (node (lf 14564139157) (lf 3227941) (lf 14564139157) (lf 14564139157)) (lf 6863008549520194945170) (lf 1035945575865442498) (lf 9445746397715736690848)) (node (node (lf 53330676293663) (lf 3178845) (lf 53330676293663) (lf 53330676293663)) (lf 12416622761) (lf 13893198023) (lf 8120999977)) (node (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 972895731106496662) (lf 1144045712696787118))) (node (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 12550627475) (lf 3473717) (lf 12550627475) (lf 12550627475)) (lf 103915996881045) (lf 972888033719779464) (lf 15369789603)) (node (node (lf 6644080675) (lf 3391845) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 123159329751240) (lf 131407546245291)) (node (node (lf 26940786663461) (lf 125356405981236) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 136903762043093) (lf 141303956054201))) (node (node (node (lf 14295474325) (lf 3244301) (lf 14295474325) (lf 14295474325)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 17114587343)) (node (node (lf 12684861595) (lf 3162431) (lf 12684861595) (lf 12684861595)) (lf 105015777091751) (lf 7315497035) (lf 130307497681061)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 1728707) (lf 13429720636300764741676)) (node (node (lf 828755251310133384) (lf 1490998) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866527) (lf 16711950553) (lf 1711436586065559612)))) (node (node (node (node (lf 147339658756124) (lf 141304358756543) (lf 147339658756124) (lf 147339658756124)) (node (lf 1053944579064430763) (lf 125357211287616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 12416376981) (lf 3195163) (lf 12416376981) (lf 12416376981)) (lf 3691405331) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 5436465223) (lf 130857387704518)) (node (node (lf 1026919682362613922) (lf 3383707) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100906021021) (lf 990910679573102740) (lf 13503516619794991923246))) (node (node (node (lf 3422724115) (lf 141303956119745) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 139651399532616) (lf 11879686309) (lf 11879686309)) (lf 5570601027) (lf 139103322218709)) (node (node (lf 972878685320429716) (lf 3457321) (lf 972878685320429716) (lf 972878685320429716)) (lf 33538661834789) (lf 5436416071) (lf 7181475939)) (node (node (lf 106113677910173) (lf 3277151) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184553) (lf 16040714439) (lf 1925227)) (node (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 53332287348821) (lf 1007667))) (node (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 138552827412566) (lf 7449600047) (lf 7449600047)) (lf 46734143692867) (lf 12913288357932668928030)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 1486230763086635074) (lf 15772442819)) (node (node (lf 6644129827) (lf 3309929) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 5704933443) (lf 129207851638955)) (node (node (lf 3825541157) (lf 136351522422836) (lf 3825541157) (lf 3825541157)) (lf 106115691405487) (lf 15101272279) (lf 16711876792))) (node (node (node (lf 1237015) (lf 3162383) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430828) (lf 1884262) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 14832378013) (lf 3408193) (lf 14832378013) (lf 14832378013)) (lf 828762948696850582) (lf 6241755205) (lf 125909249589412)) (node (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 51132995624981) (lf 139104127639757)) (node (node (lf 58826892337187) (lf 105565599039546) (lf 58826892337187) (lf 58826892337187)) (lf 9371810785588751483038) (lf 14967087259) (lf 141304224653501))))) (node (node (node (node (node (lf 141841429446674) (lf 140754468700348) (lf 141841429446674) (lf 141841429446674)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 35738356260897) (lf 14967005339)) (node (node (lf 10671546515) (lf 3326223) (lf 10671546515) (lf 10671546515)) (node (lf 97318457409704) (lf 136355146301546) (lf 97318457409704) (lf 97318457409704)) (lf 1026937276964839618) (lf 53332690018337)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 13758980293) (lf 6913024071)) (node (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 12544182333624451366932) (lf 1135037413930598572))) (node (node (node (lf 385055) (lf 1153061708313116862) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 138551351017536) (lf 4094009387) (lf 4094009387)) (lf 141300197728433) (lf 12839366271999003951132)) (node (node (lf 14563860617) (lf 3211553) (lf 14563860617) (lf 14563860617)) (lf 12148170915) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (lf 136902151184567) (lf 7449731143) (lf 8121016421)) (node (node (lf 56627600613411) (lf 3539327) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 12617996333166656897046) (lf 140203773485263))) (node (node (node (lf 82814444134824463330082835) (lf 1157563659344150720) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 1270031589472165906) (lf 3309867) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11363464596172608782372) (lf 119310502125765) (lf 6913024035)) (node (node (lf 15100813469) (lf 3440993) (lf 15100813469) (lf 15100813469)) (lf 34638710399019) (lf 1513254010252525640) (lf 58830516477995)) (node (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 66526426882121) (lf 1859795))) (node (node (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 1835104) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 6241394717) (lf 3391803) (lf 6241394717) (lf 6241394717)) (lf 11437260579666835947558) (lf 15772262603) (lf 6778806309)) (node (node (lf 15235063971) (lf 3285391) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 14430150867) (lf 1071985919098699946)) (node (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117047) (lf 136904298930389) (lf 8389615675)))) (node (node (node (node (lf 13020446866) (lf 69826438225983) (lf 13020446866) (lf 13020446866)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 122060556353690)) (node (node (lf 14429708439) (lf 3227925) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 2064508) (lf 1466419) (lf 1466419)) (lf 47834058006599) (lf 12986944728738600517664)) (node (node (lf 6375612447) (lf 3162439) (lf 6375612447) (lf 6375612447)) (lf 66524279136297) (lf 14832771277) (lf 61029808365639)) (node (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 121510599237781) (lf 1957999))) (node (node (node (lf 1433759) (lf 141304359002305) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 123158724870216) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 15101304989)) (node (node (lf 14563942549) (lf 3359011) (lf 14563942549) (lf 14563942549)) (lf 12282388627) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 14027448519) (lf 8121016361)) (node (node (lf 56628540203047) (lf 105564391079976) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697964) (lf 122609976533143) (lf 1144045712696983758))) (node (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 102815008776339) (lf 3375413) (lf 102815008776339) (lf 102815008776339)) (lf 101716973740197) (lf 972891882211819716) (lf 15504023779)) (node (node (lf 1335331) (lf 3260771) (lf 1335331) (lf 1335331)) (lf 94905178115550791936065562) (lf 123709085556937) (lf 109412288176133265261412394)) (node (node (lf 1035927981531660455) (lf 116560312827956) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823216705583) (lf 66526963769417) (lf 2039929))) (node (node (node (lf 117108525670547) (lf 3293449) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (lf 112713432342723) (lf 14967038159)) (node (node (lf 85837127663781805736280084) (lf 3178813) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437260579116744491030) (lf 1053955576194228418) (lf 6778560549)) (node (node (lf 12013887651) (lf 3359091) (lf 12013887651) (lf 12013887651)) (lf 35738222026797) (lf 1761491) (lf 68726792478765)) (node (node (lf 6789194545579406164104) (lf 125356540198966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 16711885013) (lf 2072701)))) (node (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 116561118134336) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421857) (lf 1810525)) (node (node (lf 963870386419851410) (lf 3227927) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 56630687948871) (lf 123710025212121)) (node (node (lf 4228112407) (lf 3162443) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 15906611405) (lf 131407143526567)) (node (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 990910679573217428) (lf 69826438324271))) (node (node (node (lf 1204243) (lf 141304224751841) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 1638472) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 16980353229)) (node (node (lf 12416458889) (lf 3162407) (lf 12416458889) (lf 12416458889)) (lf 1482805) (lf 1646665) (lf 9445746396616225063072)) (node (node (lf 53330676293661) (lf 3277149) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280873) (lf 14966972619) (lf 6778593321)) (node (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 999917878962077846) (lf 1144045712428351662))) (node (node (node (lf 12013756563) (lf 3293443) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 128657222615126) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 69825364418639)) (node (node (lf 837756402579759250) (lf 3506485) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 972891882211819656) (lf 15772475619)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 123159329734856) (lf 130307900137643)) (node (node (lf 2751782949) (lf 126455917625396) (lf 2751782949) (lf 2751782949)) (lf 96111964126363120197550110) (lf 14564384981) (lf 17181909208))) (node (node (node (lf 14295670933) (lf 3260685) (lf 14295670933) (lf 14295670933)) (node (lf 35737416622121) (lf 138553766936676) (lf 35737416622121) (lf 35737416622121)) (lf 125908377182403) (lf 17114587295)) (node (node (lf 14832345243) (lf 3309887) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 5436448837) (lf 130307497435301)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 1728659) (lf 139104127639781)) (node (node (lf 828759099802173576) (lf 136351656640566) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551833775) (lf 16711885001) (lf 14020088513050138345532)))) (node (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 126456722931776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 14563860629) (lf 3244315) (lf 14563860629) (lf 14563860629)) (lf 3959840803) (lf 118210990497987) (lf 123710025179297)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (lf 12416639157) (lf 6376005711) (lf 130857387704486)) (node (node (lf 1026919682631049378) (lf 3408255) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115557138605) (lf 1761367) (lf 13503584176538449985582))) (node (node (node (lf 5570207763) (lf 1157564759124410592) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 123709890928797)) (node (node (lf 972878684649324680) (lf 3162411) (lf 972878684649324680) (lf 972878684649324680)) (lf 33538661834773) (lf 5436416069) (lf 6778806339)) (node (node (lf 123705863954589) (lf 3318163) (lf 123705863954589) (lf 123705863954589)) (lf 16711688377) (lf 16040845519) (lf 61030211084331)) (node (node (lf 127005875314855) (lf 1376296) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 48934106603593) (lf 811091))) (node (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 139652339056726) (lf 11879702699) (lf 11879702699)) (lf 46734412128323) (lf 15101321431)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 113813212455107) (lf 15772442787)) (node (node (lf 87650737709102135901454371) (lf 3391851) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 102816351084699) (lf 5704933395) (lf 1071986469458690250)) (node (node (lf 2751766537) (lf 138550545711156) (lf 2751766537) (lf 2751766537)) (lf 106115691405471) (lf 136903762043081) (lf 140754200232120))) (node (node (node (lf 47832446984211) (lf 3211535) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (lf 125908377247941) (lf 1843297)) (node (node (lf 12684861589) (lf 3440961) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 7315497029) (lf 1062975421309026468)) (node (node (lf 55528894308389) (lf 3424633) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588483047582) (lf 14832787659) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x323e19082a305ad323618d8436991715844244c8987760ba2643c55d0abe2bd2642c7e50ed61fca5b6c2e716da237a426c98b10992bf657e802c99070a441744c8186260a4c1b682c690e321c400e484b86fe0c4c42f87f49093212c4244c7f892216924bfc9851716161242fc99310be25fc3e94c7d86fe1fd25ddc56f177525a6016879d110a24fc4b44c7b808a031a48bc989122d0ec62258507090d0ebe1d8801f075d266e2b4860e90cf1f8c3fa898d10ce266c56f4c79864631de0df81f6971f0e9c5c74c758a22143437c4c7383861c82638c1c30e3d31be19182f898db144c2404c6b8a26121a634c9bf146e1cc46298a7c98bf317c5394c6598c21e043c18c6498cf1b3c37e4c65961e0094631c3a7100d31864018805074a2c3a62fca370e6e26fa62ec56f0c2a18342dc80510c72035a587c639161d316e1f3882498b30cec0a580c098af0e8c16c4c55894a1c72629c7ab00692e9e2eb8ba698a30c4c3e94c4f850607da626c1b503e9312e0db82fc95671b3c5594c49894616da623c7690df131160e282fc9887122c3924c418e3e0eec61fc1a305cd30f61e68bf898772e144be4c398486009261bc3c7102530d60d1871e98670ce43ec4c3186061f6a496c867125a1692617c7f1185b2df44c64c2b8bc61f5a614c64f184f0f1c40a4c258c9e2fe4611cb6f0b4924c64c0893098432c942d24c1f933a24b260ec3390fb9306e19c8c198bc61f722a5c54b0a312f9636887cc927b18cc404451f8a3e2f9249dc9891275221e141842c90b70a941c682d690ab00b442d88868cb7220c42a893d0cb5305e1bb834c982b035430a4be18ade2f82493c92713222512609c3030fb930461cc8808981f03541b44c0d8746201a605c7991021302619587dc980f16ec3ee4c0588fa1be2568cad111a5300e568892898030c0c3ec4bff87b62f1a5fec1bf0e3d2fee15583f106c52fe6327881497ef19e45fac7ab10412fce3678bf1894e1c725c6c1bf17192fbe5be894297db09b401a486392561fd44318996962f2c5c4cd4beb91a223f25f4c65317cf1a4c5f2c52110212f8e19987da91a326444684be18cbe16ca4aac99112a92db65b6881297bf11e42ca48db91b6267447d4bdd90be25fa44dc98911352f6e4bf898111fd2f662dd87d697af04bc1ff4bd5902a14a44094bd3854a0d8a44ec98b11392f361558bcc97a317ac3ee4bcf89da184a5e6c39306c52f2e2d2852710212f261cc8362978f0aac17d4bc585aa1bfa5e1c3210fb12f060ca86fa977f0a8c19082fa917b0dc43fa486190c222f25dec7c5119e26744b74bbb8cde13ac30a4bb98f0600925dbc33d0fb12ed64be8bb39322263a5d8c5db107a1f5a5d7c5d50fb52eb641987d8975720cc5d4c3330fb12e9e2b385b4974b177c3eb4ba395de233a5d0c8310fad2e7e32585b2973b0a8c18d82fa973719cc2dc4b938ad22e4a5ccc85d058d2e5e2768614972b20e43ec4b938c52183a46cc86511b12176468885d172325f43e94b8f874a00925c6c2a3063a0bf25c5c86312552e264958b879296235a5c2c991124d2e0e19b87dc97030cbc5bfc19503e12df64ce899a96f719c42dc4b799336219c4bd87d2917325e445c4b77864e1f625bac34b11cb219c4724b73864e1f6a5b4c4a716d1213e016884f10fd2dc63bb8804909f213c44e80c696df24c45b6c98113412dae253872096d3159c2e985b4966f2cdc4684b67914223164b388c496cb0a4c1bb82c696c7144c012459188fe16445b0c2dd16bf0e845aec39f00492d162848b4496b7159c2ea85b296b31bf437d851509012d5e29e8b4e96ab1eb429e803496a7085c3b34b518d7a1dac3a44b4f84e200d25a6c50b047600925a5cb1304220da25a4c50b0c252d1e19682f8968b142c4014b438f960d5c3074b4181a600d259fc20706c92cf61fa83f300692cee36d87cc96731b543e64b37932225f259ac08100fe2cca4adc96d12b52cce0d681af15ab2b540034b3180b61612597c3f50cf620a2596c56d0f992cae0078b2981aa183a593c3df06c52c9658b892c964712445174b218b7616c454d4b1f8cee2c7633a80349637217446882c896331b5c3e64b1790ce2492579c00703022bca58ac613162715dc588c575001d2c3e31b8024961b0e745734b0b85622c26159800e960f1d843b38247160b142c0124b03819a2b9a580c4e700492bfe06a800e95fb21fc57dc01d109e21ca424c849000d2be636e84ed0ec92bde36e86df001d2bd60038af3803a21244c4887095e325ec577c99d11b52bb6415882095d32ba443e4aeb8f5a2a8a574c98912392b9e3bf877d00492b9627586750c192b8e152838d06c52b863e48abc95bf0f344094add86fe1fca56dc4a70b612b6624e8ad789d2116256ac02d109a262c43f4ad390fe00b2568c85f13252b3e3e98acd861a288a565c32901812b262b88ac78ae6003a562c4a7158706e43904ac1812216d255fc4a7157b06fc3904abb88fa28ba55cc0770b312ade54d87d2956b0c343e94ab3832a1bf2558c31313c92abe4f28aad862e26aa555c5bb1536165423e8aa9955229442e78a2c955317142e38a2e954f2a944f28313138d2a96184830d13952a8e5468aa194e61c9c53e4a9f94a617145304a9b95362a7451f85c514812a762e585c114a12a6e5258a5b0b7a29a254cc0f30049) (ReplayFast.packedGroup 6 0x1fda48dc5bf196124661ed8bcc91f3097c6ed401d91f20072003c8f9000d22ee47c88ba805b24fc0164857927e215a456c93f115921be49f886e9113259c444487792ce21da42cc96710b1214e4b38852919b259c466488392f2220a428c97910a122d64bc88b4912f25e444b488f92f2223a436c97910d91b364c586cc9183262c460488d9316223247ac98911e922fe4c488be916f262445b48939312224a458c9811161240e4c88970888f2644223415f9322057a473c99111cd22be4ce88ae90f7267443d40479206011a476c90311d914ae4a5852a8a0725b428147c592ee1f12482c9750f8922c64b987c4915f25bc3e246cd929a1b32451c9530d9922264a786cc910b2544366456592461592441c9210ac914ae48d852a8a0724642814447920a111a0afc8b102bd21ee457815e81df228c07740479112011a016c885005921de441802c803b21ec00e487590ea007242cc8770039001e42c800690af215c003485390a6001a428c851000d2d4e36f8b529bd71b6437c4ab7956e29a2480c5771201337e2bb8cde95571f3c5554da78da2369a61ec7eb187937a61a087de9ab70ab46ad4d77868235da69fc3251a7d2f261528bc898e71b6c6394de78b8a314256fc7eb15bd379636d8ac29bc71f8c56e4de18fc6204a5a8c7e516a135f611b8d7c9b0320e46c04ddf8666216a6b5c32f1ad534862838d209bbb061c0c8821a9bb708d41444dd98556358a6ebc1030c92375601183b69ba7004c0604dd189d618326e7c4eb0ec9373625787249b9713ac3af4dc989d61b5c3d1875e9b8f1b5c3924dc589d615026e1c56f0b6125864b68960931f263c3e94dc183ce134a6dfc50b0c2136f600980c29b771d5437d4db99482292c51f8a9b1b6f2de468b4db58eae184a6d9c2c711a726044694db18d9e36be0c986fa92bf26444af4d9983c61c7a43fc52f0e3921ce3f18d9b0f2a00b443f898b10e636643b7876d003936b600981f69b5711cc22c4da988f61c026d3c7790ebe141c37c498f931e25f26d2c12906c5368e57388049b43083c1b0487d90fa00b26cfc23b043519a633488249b3b08c41634d9b8c420e1c3fa4d998fe61fc41c383850c3e00726cbc25d04b60b9a6cac3d51b27195440a4d9181d60b2232dc65b0059363e0b1836090f3007449f88789b1b04043574d8b976624ba6c4c5e30fb5361e3f187f2909b2134003490b92f2242a6c2c21506c1360e02d82c89213262c4844d81872620123efc5f70fbd35fe02580f300f535f60b1819e9af7004c05c4d7982d605a41b04d77802617dc0604d75802613624c7c991131e1fca6b9c5f70fb935c62a786ae9adf1e444084ae98a8e2ba40164d6d842e0d826b5c19510b533c61598cf09ad3127c2d84d678ce220a26b2c56f0f992c1e23d86f88f0f0da41b080f5160d1e163c280230f0d243e4c4890e9ac706fc17c4d6185320f341a64d5f95be204c6aec3c113c9356e0e283009ab3008400f87889aaf15a4319880713363556306824701ea2d140124d53825604bc5ad4d519326251c31087f501ca1a3a6a7c3d51a9b196440a4c998db632626a5c6470c8a0092320c6410c8600926a4c64d0d2614742d24d478846106417c4d458042008c1d64d43825e0ff26a0c5bd194534fe1f2808d05f534f65058371144134ee18582991a730eec173497192e21f1225dc4bb09721a3269bc1890df534d61f988229a670fe44124d31847e0eb2697c2930522278a696c5670baa165a695c729145934a609585b89a4f002c0068cee88ab183c308845509dd349635d86bd14f5348e07a861290fb262443e4d21889613ba65ac7c5196a169268fc82910420f844234d1d805a020c44189671131346e14982c69a331f943b587f09a2f1f8c64a4d158fc61fc25a3c1c5168d344e6018582925326044944d118f422082687c7d50171255e4c089569a1b24c42d24d0b8bee34261a08c5e9a070f1c681475d8eba1852681c29118fa0c14681491593022452670c5d319c1341e2dd8d05812216ca681c9931a03237c17448e192062382480c00b00a2240267fc7e9102533f63688aa299f706540f74cf980ae035a67bc2a30f9933d615587cc99e70cec2164cf180a20d8a677c2b50f9933b61dc82f899d7122c2d24c3b9876160a674c2a90f992e1e2b385b0925724ac5c382c899cf0f044094ce586da0a4c1644b3585d22cd41734881910200b25f7cbef0d1d338e4178c5a9293252c4a44ce18ace2b6a66fc00b01aa240266ecbb50ff10d7e3e584ed15f20d7c30a4cdb8b76336619687dc99af1da437d4cd58fce0ddc3fa48bd8fce22f2669c5ef0fad33462ea87d6999f1edc3af4ccd985a1fd2665c7f1185a2042664cbb31289331e14882c6998b0aac1b04cc380e20b72660c091174d101e203868e997f1b4437c4cbd8bbe1f7265dc3c7184e0b9c4d088df9302237a4acc98112b132e60488325018132de04880c08dc3002400586e0996b24bc4c8897099670cfc3ec4cb18ab6124423285a5164a160a657c2a3195b1b3c3e64cab86d61fd2654c6990fad30866108c9c994f307c4bd4ca588ca160a651c55b0b0532862bb80d6993f0cdc3ec4c9d8ab6161264dc1c50e4932660e28720992f18b4403490189de1852432c8651201325632788108fef156c30d858518061fda649c29903ae0b9a648c29905d1)) (q (ReplayFast.packedGroup 6 0x2e9470b4c638c72318a5d2cc6514a62e9462f4ebd8782288a70bc9a111a639b470b8a2283af26fc14988111342269c46988651d7a0f4475681d71a360dac4038617144623347168c6514a6362619f8d8883af0f444088ec302fe20444d088df03ad3b0e4d388651d5a288a75dcb771d753b064d0899f11ce269c4328eb714453afe50c85e31c8d3af64df88111342267c47389a710ca3adc74f8a22919b1b8c46641d783ae2ddc7078ebb98ca27ba75cc5df09b13ade4698e6d05260f041b6840d1a360b241a6834b04ee09e40bb805f018e231644f88a1118a08144288eb58aba1b244584eb38ade178c2d985b1011e022c06b86150a6a113c277800f1d532b9c36f820d0ec100ae4d38865133e239c4d088d306da0f0468d8ead1d5200aa758c3c100562052757c55b0b4d3ab61b68135081d3aa61b98293030208944dc834b18ca0f044d74e9f98ca233671c8c5e805726844698e6d134e21944cf88e705260f041b68e17081a0d34164802b04f700ec06388a1119a09ea736c29306ea01841644e17934e21944cf88e71342234c14983c106da0d341a582c9081a00ec063824d1c2d355e1a28d570fd61fb44e28a97149e2a2c3198d2310062a543bb873514f1355e7368d57152e2a4c4e18a4d1d52192c3278e9f14b93a4616480dd069913d627a86c91d2113d63a584f50ea13aa652689c3152615a418a8e7f12f62df4408878f1d5229dc3978739150228ec739c6cf08fa1c7c37e86f902c239ca460c89d118208141a7803b018d3aae368877b0dfd3aa639a8a929cff1f4c39a872f0e7216ec2e28a77150228ec73f8a5c9d3f1cbc39c8a8119c228ea74cc97d130e234447388651d3d355e1a28d57138a293c54a85690c66201c4018d55048e1cd453c8c650eee3a641d64d579aae292274fc29307820db474f4d57937e355c751c3151519355e4df863310063a8c754864b1aad3aa64df88150782288c5468ea78e6a3a966328a729d4718cc403836b0ad20a4c4d08e6111a63a6c5128d1b18ca05fc53a4e93874e2e3c5a285150c263a4c2cd4e9b91a62f7416487d300b616ec2cb4e6d9d36293454b8e6d0c9e334452e4e6d949a270c7518ea51cd93a8e1838ea29d4b29347308e43144d39864d38865133e239c4d088d305260f041b68e609d4739244fc4e9b9d362922750c257109d3a7e164834d081a103c01d80db04ee019444788809aab201c4018d550c1d3a7601d8e5e9c7b38c431b86391c793a6e1a28d238c66201c40182470ad2355c69187770f02009474cc0f501fe184c2cd8e978a6e348274ace8f0699348e31988071006091c2b48d571a4603fc0128b450c263a4e0258df09a47091c2b486330b2e166c2f58515090600942258d2292ff25fc3e94e918d96213456983cf0f2e204a747c8ed134d3a3630e861915f53a2e18a8e6f852639ba744c2af0f99321e0bb817d190d2e8e5d1894a9d0f15742af88489d0b024405e4e838e7228c20d4c5670bae34120d3c1a9034e2b52740c5d70b2939fe23e8b69094e166404d84d49cfb1cbc4df4e7b8a8a1a3273ccc8103b6103273bc3150fa539d637e86f91ce709140cc4e7181220bea737c37302fa0b1a716c5bd0ab626844d28929126238b44584e6d902a376c1e089f91cd72ddc513492d925a25ea734c8531131399e006816116b139967328a410b7e28ba732c5bd0b8628aa731ce4713d53986164834d081e036c01d81091cbf031c032888f113d39761e682e89cb71b0c3c889031cb3267c4084e578a7a12c272ac6cf0e39394e23e8a3c9ca317b42674e4f8d9e1be2726c3d1079e2bf2725c853112139262f78e47865a1f6a722c84d112a020a721c5ef1c69390644788749c7f38c432386451c7b2b9c5c788049c5b25242d284b90d19001e2358007121912e6221851d0b0a160c02f84b909ee38b271dc58308ca28b471cc5f70fad38de14989029c6b0cfc3ed4e33865a1f62718c803100e38be1d38ae69c5b11ac483890f10921b1c24c4e2b879e3472714c8971101389e15681ca9c4b376c711c903133d388609c88591155387e30c8e1d88ce160a70dc8a70271386645281389c2f22745694e158d1e2fa430c8afc9c27384c18b83131351384e4d7831513953846708830f062a271a708c9a9061226aa4a5c36d1295383e14c82e69c1b08243b14e0b8cf219ec01a4e098a6214ec26b4e07842e1e1a702c735136e17144da4e0380f20e8416c4e01936e173c4d84dff94f21cd44e24dfd84d609bc0b94dfb83861c926fcc9f7141e376c54a4df78ece248c10c4def8fce1f945054d5d9aba37ba6fac3c1079a27926aec8151bb635726f9ca8b0ed629e26f8c12901ad37be4fe8c2713c537b6542876b14e525de368895112ed376e1e68814996314fc3db8bcd805e19f2596c6df133b0a9c3e649918fce1f8c50944d188e213424c5c12d012d262636c871c93030a9c3e6816705ad25e616c82df054e066a4bbc5690da211dc276859b0ebe248c3098779153125d64f78953138d25ce2cc81010b2925c61548b2c92a318c44a8496f81260bea4a7c0090552253a4b6c9d313a217144ee49678ebe248c3c6492182c624824a9c17f16c925462fd8635124600924a7c071129b0b6c16c82430335252e149831102fe0b1a49fc4ed08b1248e3af823b0ecd248611b819891b7236c20647f78b7a) (q (ReplayFast.packedGroup 6 0x26144a4897b16fa1fac0bb8c871c2e0f441e7880f1c2909e62ad8a5d0f7e100c2e587d312fa23447378e6d130a25244bd8b7d0fd60a4c76983b907a20f341e783471c2a27e432983250122077c17f81a310f500ae6ab802b0fd61fb454589c504f22a541a28e391c7a15e451e873714f22dc43bb86d11a8a200c587823904862be424086fe84f31fac3f68a8b138a0c542e587d312fa234413c8a291296320453c8175119b1ddc36886fa84f31fac6328dfe805700ac4e28ed7152a09e418888cd145109e676d89c51dae2a542bc8293119a28a41b68c2b14be16f42ad8e3313f609e47368e6f1a360b240ba817700be235c76c894b14f13b6635c83451c722d64005800d0aea33ba46bc36d052622c445788e911fe24941a68ead1db109e62de836d0526233c46b88d115de23945c588fd05d20b9c1a68ead081e103403f81a501b609e476cced9018d3b7e2ad8a5e9dbb28a41dd89fa9db7271476b8a95119a28a41dd8e3313f524ae4958c9c919b31944668a789daf0a4c18a85cb0fa625f44c38b8511a2239c39a88651cda39bc53c8c6514520db464082c902ee017c76c8ed71d5a031c1a64ed7862a172c3e9897d11a20a4c39a8a7918ca28a41b682c900be32040bb8e6f1cda25ec60f83bb077a0efc76b81df14be19342ad85a70b4a020c2498e689db3227c450885110b2186422f4ed78ade1cd453c8c6514520eec4fd8ed5012223243978a829dab1ce451e402b805626fa768c0911191075e4dc864b0c9e26d42b780910b66178439989b0805700ac0eb8ea29d4b15bc27a85b916d719bc01a48c98bc2129c2da44f5895e00d20d3c5790b762a6c2e4856f01223b4451c402b83ae0a4c0158403137e3a9454685cb0fa625f44c1897b130a23444af886116fa25247368e6f1a360b2c02f87351da60f441e783471c2a194c327880f03be21f4569800510d2229446488711d1a04e427a86950a8a004413e81e10346069c6328a5314e229bc51886d716d538562e58e149da70a4c2e587d312fa2344165805f1cde39b44c2894912f62df44c1886111ce204c40a86550ca63b4c0ef887d15a621a445288c910e222747468139018e1a541a8854502ae004413e81e09da7094412b825b03c20d440638739113e21b40084ed185f616d4767c2ad055e3b3624f800e9d9300642a34ec7818a183a762c5e10b613b0612b8afc9d4b100c0bf817702fa3b042e587d312fa25ec4c288d116fa25247368e17190e203c1e883cf1c29077e2e587d312fa2e140ef4c878b961f4c4bd8b7d102a194c32a881312fa234473688e7170a05dc1498ea511ce2e140be817702fe0a4c30c8e8d190e21e456989030f2e1e6c12b8885087e0d2c16285869d4b3acc752855d0b063b0e21f89029d4b214c42888a11102031c7524ec198ca29d2752c25706a1385e2e587d312fa2344736897b16fa2e1440888130caa194c1e781df90fa220456988711d1a117c75988508057075c0158e171d4a192c32a86530c9e077c5128a190b9615bc75e880f0e6a3b043e9897d11a239b44738293100a200c1b58617069a0d2c7598ea09d7b172c3e9897d11a239bc73689851292204c6af83cf10fa2b4c45288711d1a04e404886950b6615142f08a149d67157c02f897e88bf157422f858283bf075c0158ea50c9e192c0ef8ec10aff1cd454644c397ba23a20efc3c106da075c0158ea503be346c46c88d1130e23f420786870afd077e0eb802b1d4a1954329864f0782385c40984c302ea192c401861703bd130e1b682930986233c57788e505d238a4020834c89870a4c73682c900be38a426188dc9c530ba46cb8e290109077e2bc81df0b762a6c2e5856f122b34144fb41df922a23644c387d303be27da48ac29307820db473682c900be077c4fb87d312fa130e47384c283bf077c46c89870aff1f4c54641df86da0f041498e6d0592017c0ef88e909870d34750834a83bf05fc494891517ba1f4c53a8a5b0ade02442dc85b30916178451c81df1162160c35c845b0dfd077e643857f0a8a077c2614ea59c2e20541e883cf078228942e587d312fa261446889491cda39bc70ace1502722294453887d1d1a3a7e28f868c9c2f26845ee8e17144a38ee2e587d29c2f268446989a710ca0f041b6840d03b6346a5d2ceb5040900ae14989c1135e172c1e0836d00561f4c409881512fa195432988d111ce39b4164834d0696017c75041d798023a7c4df81d7174a0a4c752864b0c9e203c75e8e171d8223a447f8eb3100e0dac68d834d11ae03145c5860f0ab215bc50c840f0d0e1a0c71d4eb38f1e0d1431b86391d662c3a75ec345100a200c6a28639075a1e3c7594ebb8dae1d82752c9bf174a385c4d08ebd1029385e4698d1b06da288a5d2c17f1d4a2e940bf8e170c96193c75d8ec194e61e0c5878d550ade296275dc345100a200c6a28639075a193c32588030c721e3c1a28eb296cf031c5b382049d673acc52c4e17868a38cc6ae4ba582fe3a9476083d11d85075e0eb864b0c9e385c5d2881315be0ee47628ebb0526318476488cf18c2318c5738ec71aaa15642b788af0d7a295a763c8011d8d3b2e19f842e9d93346c1b588071d8f0cfc2178241161d2e964d088d31a360db451188cd1749385e0eb864f137e05fc70b8adf1d763b1640983c11d7e357a70bc9bf02fe075c32786530caa) (ReplayFast.packedGroup 6 0x8b445c80c70002000c4368c0b110a228c43788bb03661302436c02d110222144368711098122e644f88a110da22e443b8c0b0982056c0d946e590f2258c372877491070a4c73782c910b200ec45080c68acb15bc66a8617079a0a4c1bb856507a20f3c1e08d9b11ee268447483770fe61da466a861f07720a4c0488dff1022075c3c7887315f639bc1148773119e23641a788af130e031c35c87d3006e292c5128a8714ea06a4192876112ee003c0b482fe800b335430f861706ee1fcc6cd83cd0526001463d856593ee27a43e985d712fa23446c18596800b26844748cd50c3e0ddc3f98d9b079e0f441498681102221cc441834f045221e442c88c7040a0004002856491070f3c1e683d1008a031c44f88a110da22e4441887710b20014605817d1cde08b40d988d510c213060f084c1002131ee47483c1079e0f4414988f71bfe075c57d822918f60d3a0ebc9a1128e229c0eb8ad29bff0f3c1e8864b0ca606a45698a4b15f6362642e8e8a91ef26844a388a1113621dc45283d98ca6075e28f81390d25069e149802b06ee0d144c881a714da271430d8cd5132626344cb8929126223944a481d7060e0c541888a951452362452f85bd0ab6350464e8319116210fc03083d9069a0d2c0ae8851113e031c32881090d1d0f662de83d90236043434743d98b7a32740308d41087e0c642ad829307b209541a780c7113e226c44b8851114a020c36081390b5212e434a43d987b223dc456802d027235220ebc61b19aa264c5ee88d312520a4c1bb8345132238ec68d8953152a05d453c8c2b14be156c6a08dff1161069e01583451322069c0eb8a669ddb0a4c1bb87970f36095c5328a6306961b5c47488ed11a6266468d89530fe605d466b8a609dcf0a4c4c9898d11a622c4472834d069605743a28205002e05f4063805f059930c6149837718622f544d0899f11a62ecc4738e6d1cde33541a686231db2226c4384c3185260ddc43b887d114230c466a87f30c4618944388b759cde08a45ba88ce98630a4c4c9898d11a6239476c834c83af0a4c1bb861b19aa264c4c688d311ca2df41a6834b1026205412b86550ca6075c77385bb10ee22846188ed89dd7245450c4ee98e8a0812773c61b19aa26345be88150ca619544098377052623941a58257069a264c4698929063221dc56988a1018e0184166858502a6385a731c061059924562b785e31a09075e32986550c96186c66a899317ba234c494829306ee24544e0887d15a6172c71d88b3113a0c6470880c703ae005c03086e3059a054c0c149158c3633544c988d30af20ddc73185bb1536172c2b78ad3113a3b6418389149db30a4c73682c900be031a731c61b19aa264c469892905260ddc569889d0632031c0308bcb859a16140bb8e168633157c02f8584834f0d140158991079a0f040d3831914362ddc4f648e38cae2f2a39bc6571846302a18cc3c1079e0f341e883770c3633544c9898d132e24a4469893116fa252439b89ab1cc63b643e78e9f10fa238c18c4e63878226bc1e689ab079e0f441498d1b1cda0b2402f8e631db316ec7234e6396fa3b9c0bd81811db11cde39b8e331be91cde1e687370b7a16ec73147378c3633541bb898d16fa265c4a48e9f132624c44698929079a0a4c773817f0e6e0b3402f8ee90c9e156c46b85a69dd3362473185f714593b9e773864f0ab61a342d284b9115d3afe7318ebf1be9398e6c48e629dcf2ddc6c489ea834f0f041e783cd07a20ee43f78345034e26dc4e089ab135e186c2e58cd5132626344cb8bdd16fa25243e983031dca2ade325864f136a15bc04882fb0b7216cc15682af0bc2003c4d884ad0e5a26ea0d3c3cf079a0f442bc81a713da29a418a8ee10fa62adc2e6872f0ade28bc7688a629dc30c54149837712fa25ec5d988d111ce33543f98e8b1a3639b4164850102ee017c2be887110ea2144457889b117e1b240638205069d069e1e083cf079a0f441dc87ef068a186c66a898d132e2df44a48ee106060c5451289f7034e3b8c772c68f10221a340998521086210d443e823f114a0ed406c81389dc70ee4325864f14b615bc04885b305f616e42f082ad055e003c51c84ad0e6229fa770c61b19aa265c4a4898d16fa264c5ee88d312520f041e783cd07a20ee414983771a3639b473782c902ee017c71d89f71db23b6e5128325034d3b6622f8e9f8ca63a7a22fc87d08be2b4a015c02b13b53a4e3198803100e15a47498d549daf201c4028eb78f062c3a22fc87108be2132735c4a70b7138ae36086bf1099355e3278eae805700ac53340db81b621f409dc8a5027509e6714811905d100ae6ab802b04f22a5a70bc55d0abe21326ffc6b9190f116c37e4b9f90fa2b4c440885110e23a3422f4b7182d2086246bc3d11c5509e64e18279062a2a4c18389f9062239aa13cc7eb138609e454988d7144e0f046158a5d17f226844cf89a711ce21947568eb691af270c13c8cb3152521ee46e899f05d2205403e8b9e84f31fac2e587d312fa234413c8a27078221a66438c8084f3172c3e9897d11a2100c1a38d1b0b961f4c4be88d11cde1fac20183471da60f3c1e8897b16fa26144a48e6d1c2a194c5698e8d10fa21c443481df079a27e419283b9130621845c2829306d609e4481842f02b609d40f0858308c600421a3c5cb0fa625f44688e6f1cda)))) (q (q (ReplayFast.packedGroup 6 0x1cec24d89f68a57147c29544bd897a147e14983770a3d14ae1498377097a264c4c688d311ca2df4164834d102a00ec32a8e5e897b0a4c1bb8cd50fe6187c01f84bd102a26844cf88d311ce0b241a688590076224403244418aca019406382cd022205dc2d585a70882214228fcd9b1326263446988e51d2113061498377098220544d0899f11a6237c5d988e705d233541a681110c3e220a260c2930c9e12f451f8bb30ade178c43d44bd8ca61954149837719aa1fcc30f803f15f621e45698963097a204c4d0899f11a6239c441834c897b0a4c1bb879704ae0d2c3ba88e911a6254a01fc29316e900160d38345005626441e683c1000a26ac4d7803f16ee270213ec61f1cf500fe1e689ab13660ee428f83030e8226cc1e689ab0e8a15a41e089af079e0f441dc87ef068a00fc4c9898d132e24c45be894910223b9430b861f0c42075c4da827d17d2149c09c85ab0b4a22942b18893010509f61e083cf079a0f4443b88551156247c09c86930a8e12f42d585a50086235a01fc9b313561d142b4829306ee33546cd87f30c2e187c01f88111342269446989311292075c4da827d111a2bec11886e484fb22544538ad3027214aa0ebc5d704f900fe3b48d9b13561d143c78873137a00fc4da81d715f61dcc26089b883af22540eb8ad31262149c3a3c5ab0b4a010c04147458c96193c0d489b48a3f0f344d583c1079e0f441dc89af064a147c3a0ce010b8a26d40488ba71d9e0bea28fc3770fa625f44bd8985176623445be894919aa366c3f98d1b0c3e08c43484005834e0d140158991000a300428f473b8bde1f82372c2cd00ca1b3601c85630b4d1a4657d844515a514ae3498d490a3a158c04185aa8a3f00ac1a28991034e3a8c00245038a8e1a42236c17d059907760ee82cc84fb024417d8ba7055a0abc2ca8449001d00fe0d480910ce619bc17d82ff0f921d8413380348023023401a4005800a2f6400888d306ee0a4c16487cf07820f3413e8997129200fc31080e30d1e192c327805d0bde3afa01fc27d132e25244c68b7d11ca234c73783c1079e0f4401f84458ca63a7c28f861f1c421a4a01fc37711a6346c0bb895305260b247378877005a2b4c44888ab12ba2bec46080650272187c01f869511621514361873a84fb0ddc4698d1b02ee0a4c1648e6f07820f3c1e88cd51b361fcc30f888310e22bec42c88bf114e224409c8065007e21f4458865304fa0d3c47588ed1292269c5f3427d8e860812008c011119e264c66a861f0c2e0ddc3f98d9b134223a41e083cf07a223dc13e81d71022335430f83770fe6366c1e783d105262bec43982290ee60d3c06380450002000c45787050d9909f61e783cd07a20a4c1bb864b0ca6193c569827d00bb27a448a8a3e8023264c008400586ee0a4c002899311a60b2402d8d1b02ee05d44a98e6f132e25244c68b7d11ca26544b08bdd12620f041e783cd07a214ac281846d0032188402e80e301ba0d3c2e784450d22150e28f8ae8888b17142dd864b0ca6203c0168881118e214410286c91162156422287490ed2150c4fa81a91552294c342c47d0e01150e4f48d051b71140e2dd8a4b13ee289453a85690b3211f400a8a390b860c9452d8091017d11b61bb899311a6346c0bb895305260b247378997129226345be88e5132a0f3c1e8846d0c3e1a044418afb10e220441a78ad3117e1e54102446d87820f3c1e8846d15f6229c56981390ca6147c348446d87820f3c1e8829306ee11b440885030a861e5434888c11c35140e43b8ad311222304032803f007622c43a2834e88db173c1e783d105260ddc329868510ee21545698891121a2304032876d000600fc01d846d11620d3c3a385028a570ddc14982c907820f343e989f7144a14ac31080e30d1e1a261928ee28a571f4c52583771a3605dc4a98293059239bc29586170c3e1b92295c3cd13ee0f3c1e8829306ee3a7c0168ad312ba2bec460849b0d1a20442a287910e75126e325864f0352296a002c3cf07a20a4c1bb8cd51b361fcc30b861f000a234c4988bdd1a3639bc164895302ee2bec43c885900b6244444886e50b761a04344852b00ca000c01f88b109362b4a295ca4b0ad2165a24dc5c50b9e1cbc24d888510e61d04408852b13491b961498e6f10b222441bb82c900b62bec1e783d10fa6292c2b48ad30ca6165c5258065007e00e42eb85a714b51306368876112421bea13ecafb04520d3c062899a802326844748cd50c3e366c1e783d105260ddc68d8e6f110605dc57d8879069e2b4c4638653040a21cc4084005802200120f0c3c1079e0f4426040119342345c3c7864f0b3e335430f861706ee1fcc6cd83c1079e0f4443986e50b762a6c2e285c30ad22a1c51c88a314ea05fc4a9877311aa2bec430886b11962b4c008827d1816078453f81a30dae1c7a451c47d0b2921be68d8e6f10db05dc57a46e58c9e23a41e083cf07a20a4c47b81d715f639bc11488cf069e307c06385658ac601042d3400599aa187c30b8d9b07820f3c1e88005147e296c2b4873514a62aac260c7d312fa23447378afb15a6194c0eb41b388ee1652002c56f134223a466a861f06ee1fcc6cd83cf07a20a4c00285650d02204443981b3069e08a443c88c712c608143ba815d177a254a0d9c811079e0f341e8829306ee220c46a88cf10c222bc372817d0ee6) (q (ReplayFast.packedGroup 6 0x26fc18a8e7712fa26144a4897b15de239c45f864f0ca6195432585790fd60a4c74c890d10260d341a8837504ae2b4c43b8afb115604e434a854511ab235452c8a371c1e338449ac1ab14f9243632788f78c9623ae1e688d491af27940d48a1891ab27d40d48a5881df03bc533468985260b241a6834b00be0454750434788c61262077c00501de0d1c34489be91831ddc40446898d122922407c3751b211a2630e8a8d0fd620541e083cf07a2172c45f8688868f185c149864b0c9e0d1c4e089b3136a15bc306860f018a35fc32789b50d02194c32a864b0fd6230440988d511d22f743e98e13101e384246ac351069a089c12b8e8d15a523061e688c1135521a62808afa868f0d1c524480f8ade02442d985b90bc2113c29a8015101e12ca1a3c3471519203e04883250172108446a43478d02194c45f8e8d111a0d1a077c7eb068a03bc4348ddb1bf226ac4f485cb101d21a614986550ca6193c43489c1136626ac2e58e110fa60f3456f8eb312f62bbc714486994922a3446b8347862a172c73b897d11a21fac434834691af0f344fa40ef81de26fa460c3b9078226bc1928ab681df03bc52487eb102a0f041dc88c1101e2a3246ac56f01220bec17f8d5b055e071c0078ea5095a2e6a465c1fb0ec1203e3f5881507820f3c1e888bf101e1a2673b898512923852077c64b0c9e03bc5258a3f0ade02442d985e10e7228aa077c64b0fd6001446580ef0d12204a465c5bb153622e62b78d048d131a245ee8e7715191a263c7864f0c961fac14988e90d120dd4407834b069a2a4c52d81fb018a15bc048860f0c2a16cc2dc87fb0c6e113c29a85e109663aec277468991fe23a432986550fd60a4c344836d062210341a6827715a622740638ed917120c62344ca8d068f0c543f583471da503be1dc83c111821a2407788b88d132f7473b8689144923062e58eda81df193c40780ef14b5203e18a87d3166e39b2077c56f00c20dd41dc864b012216cc2f08015101e15bc04885b901b20bec15682af00f602e409980ef018a185445dc44f001d22e64a3864f0fd622e400d88bb14b62a7418a81e09177192c2b78d07078222fc5128325117522fe18a8d8891773a8c00d87eb03c23b8a45cc64f14b2192c2b78d071171203e1818325101e0f0432986550c961fac75e8a2491730f041e786530caa192c446887d15f6229409c86950a8a15bc04885b30bc228da114c3790fe608a41a5488d87a20f3c569488985323972002c00513b522162f688a290d70ba403e85b290c315bc76847458a4e235a24dc6cf1809069e74f868f10fa038c70c40dd8ace1662015c0fd018500160d38005138a293c0158307062a27ec7248a948057069c0028a4f0ad22714536829300560ddc1a2899101ba147c24d8a950e8a233c46c8aef11ca26641a6834b19aa1fcc114861f10b2228442782e91c9227ea427c1110082031a3a2ca4f09362a541a289910a3e0a4c1bb82c90e8a264c4c688df11ca0d3401d8a4f00ca17bc723888b13f6226c1748111018d1d161bb82930592016c66a8617109d126e527873514f21d1446c8999130e33543e9861709351d1652783770e6a29e414982c900b6218466a899317ba1d143e9486186ee0a4c1648e6f149e0d144c8851f0c2e187c74d887511d2223c430834c81bb069c0028a6d0056293c4e2856901ba2a544358a4e9107046c3268ad290d717bc72389fb077638d4514484f8bde165a06eca4f05260ddc39a8a7901ba264c4698bdd05921f4c02d87458b76173c729859881bb1cd453c8a4f19aa185c06e88d9130e1f4c24dc5bb0b9e228c51e40dd86ee293c39a8a7905260b2402d859b08fa3b52002c1a7068a00ac4c88005136e29042b4849b01ba0c541888a691c86286a06ec29306ee1d044c9898d11a623945be82c9069a204c40a8bd501ba00ec7768115109d1d06149837719aa1fcc280803f0dda0384075834d0592234c474449b94820f0450d849b062a390c534449b8782286c1e689ed07a2126c5bb8a688ddb189c42c89368937290414983770e6a298424d899311a62f7416487d300b616ec39c8abb0b31126e52083770e6a29841498cd50fe6185c74d88e9088203ac16488d9130e1f4c2dd8739114628ba220c50105260ddc3138935127224dc44d801d1cde08a43b788cf069e031c0008003008a1cbc44488ae800b069c149802b06ee0d144c88005088226cc24d8741102a26844cf88d31766239c66a8d9b0fe60d341a5861f045221d444788b504521d1403282cd02a61bb23a2c00100760b34376c6ed03051d06181864f136a14ac5d789c08a571d14708449b85260ddc28f849b102a26844cf88d31766239c68d82c919aa0d341a5822502a600ec30f887510f2216445a88c71142060c0638c85004e081224dc51f05260ddc32a86530936264c4c688d311ca2df4164834d0696204c01d8ea08937193c4da86530caa147c1bb8cd50fe6187c340849b0fa633444e0449b852625f44bd88d111ce2df468d834b102608c4760444185260ddc1a28991149214ac1818307062a0c4424d88151342267c469893111ce0d341a58bb305260ddc1a2899119aa366c3f986170c3e08a439d856913ee289443a8859111e22843a08a5b088216ec2e18a39114629d40bf82cd10c300ec03247418ad206a40eb86730cde1b961f180348937) (ReplayFast.packedGroup 6 0x27d2668c5c119a22922675ca8d062a25f44c388d1153b219454e4cdb8bca3346314856911452b6e2ec8ada99931fac66488151342269c4698865151e20ec5468315153b2a3454e8a2299930f045118c7b90762a3a1bdc62106f61fd2475c2ad11d5301e11887f28f3b0f3c1e887eb10aa39344b583790f3a1dbc3f945038a06276a5e5c44b0a0e120a568c6d5031a1bea46bc48d10f521ae23e851f8ace174c2ca4503800a2a42260c03901090dce2eb859684ef15a4319859681df15a431988a2800b0014533405d91a60b2200bc55b19d500164df800501de09dc00b87eb06ee0dcc32a865300ba186c66a898d16fa204c149898d11ca0d2c12b834d1326234c016887715a6231c4508ee70abe385c06381771cc501761b9864f0c961fac02e83070a3e13021b9c7eb102a267c5d9886a834f2b4466a401786ee1fac14983d1079e0f0400b8a171bea186c66a8993131a265c49488d316fa252466d8e9f111a2f2c0d3864b0c9e3baa00bc017079a192c32789f5122a29620eecad10591005e19f88d710d6265c4a487eb131a2df4408899311a60f041e783cd07a2077400b801b06e612f40d38a490b7a1724222885506ea247c28144458f3227d451b8a5910c229f20eec86b132e25244c68b7d05260ddc4c988d3097a2924222806103b911163f583c1079e0f44603844518270dd434748d790d6265c4a4898d16fa264c1bb829311a60b243f583c1079e0f443ee85bb097a069a435ccd5097b186c5244277800a0ddc07787eb052615e413b8c130c961954327886b11ae147c25e8993131a234c47282c91d3a0d3246bc311060e235a435c3c110d5304e2bc87eb18f620544cf8bb30bde304c25e4c7b974e37d261ac47d0b3121ee2b085a488873354664868c84ef2ebc077415d8bde1f72002c0ef0fd60a4c0028277138620e44d783c106da30d44d9815d0c96194c32789b50ade178c48a85b3135601f4182887b05d2234447388e11cda1a244d3881282bb20e44d787eb07822054149836d133e239c1a5834d134205744da84430bc60c0c18289ab122a02444628673002a02fc06080f90299110e149836d0fd60f0440a899f11ce0d2c4d388651342234c68d8ead044a3ac20aec93111a60db414985bd0ab616942b28eaf1162110c088815d109a214444a889f01060c1476c4c3581de09dc4e18345186a192c32789b50ad218cc2ea8b5b0c1e165c092805100ea035a61ac277000a03bc4e18839135e0f043f588150bde0a4c3f5836d0782267c473834d018a15e42b486331cc2184c30785970b2a0c14225853700d634844d5846d92ba003a13bc0ef000a11b413b8a8e98030cb460c4be9867e35ca5f3c55b0b4909de41c8be71342267c4d388e710ca09da462c32d1ae509de46987eb0526292451183c106da0c44756840d0592346c1a6834b1cde09dc01d8177118a3b625f3c7eb0526292451183c106da0c4440a8bf910262f543258a590ade24542f189f510f623444738e6d0d112f6615782ad001d2ef61e0881488db11b45474baf8bde0cfc3ee4a7f986a0b9a236cbaf01de15e43f58005107211b453f881288db001407788390af21fac1a2878f08da29fe53f8a2288db15a431988150c9617bc306899b0b2e1654283844b00ea01ac54c80d70062003c7548d2086e70a4c1b9846c975f00140778a8f078220e45114ba78bde33625bac5eb11452ce629a84ee8a5714ac30640ef800a03bc3f7883e956f186c71d8bb519a903be0778a6692ef24843b240ef81de25dc55b8a8c95d312b40074ab793422f7455b89be957715dc7444ab79cee2aae2e58a48953b0db473c497781de26845ee856912ee270c54983151cfd25de0778977151929fe3f583111cc125de4df89a117ba15a43198e770b76173c39a8595146e11f453940ef81de299a4aec2ad11ab1b7c3e648ab855a2ce2077ca8d000a03bc41f47478346310a077c0ef137d14ae094861283c3071c38f40ef81de14ac0f088d486eb04e443b88aa83c31fac6ed89f5068a15a431981e10b7617142e785950b2e296451b847100ea01ac337800f1be20ab430987cd0dbe34820f0c7eb102a0f0418a83cf07a2376c73b897d12f626145ee88d1183e25241ba81e10e8e21dc455813912731a4c27c868e8e8f27d4408851b0a4e2fa409c88a511261d1c52c86730f1e302c3ca8a8514fa1b5c3e682af055a003c2568035121b071c39248d58a56235407748eb83820be246ac3150fd62054149834511d617143e9897d11a224342f6854486eb1fac40a83c1079e0f441498375101e069c164452b8a562a322a2c739146d14ae327864b01de15142e7852b1386297451d8ce10e5e2a02295c5cf0b76193c3258293068a235429589b51c0224340d48ce1119e26ac4dd8aef079a2b7c38582e691ab192c18a88eb05260d1448688cf15de2352486c5690c6616542cb899b0c1a016c079804b01ae112c28382c900620dac27788f795ce20222a2c0ef000a20fc2a2861711ee192c4cd80c50ad2183432787eb068a14ac4da87d30352175c4be89ab0b2a165c4738d610896141c03a806b06d6035c404803115ce13ba47bc3151cee25ec577864b0c9e23dc39c88d490d728640d48df4901f0a4c40745458c9e192c14985690a8a270c52e83151cee06a42eb897b13f22bbc1e6886a8a8b192c319899b018a))) (q (ReplayFast.packedGroup 6 0x240a789c03915e938563f28e1486fb0df4163822b84561032788c1bd0e45011e02f80469e1f186c66a40dd8bae0372786c5cd0fa53c2e13883fe9e1308541f98368974317d45d04f0786fe0f1c14883051342269c46988df10ca0b1c17381d51e0b0dfc206486d85220c141e2808105d105f60be886c97b71f4c5ed840e891f195c24785a48cb7196c40a4bb5976a2ad2781c26b06d13c060ee87f297171e5443e490587aa0ba408c881491b31f4c65385a88ddf24143e28b8b11b2161c37782ca9dff18cc77ec5690b353bee2e087d29df31aec65a4ef7867a306277ac2db082a0b72779c309156d3bc65da8e3a9ddf02042d3438990b223c41c44eed915e25ea6c9c7eb07a2364a775c5c119393b9e416882089f313dc27c8ca29dcb3b8c20780e701c63272771c0ed01d23272770c5e10b653b6e14182729db3198c4124ed59076201a769c377131d3b460dd83e305fd3b3e1e98d9710253b0610a87608cb72f5432d4ebf878e0b9a673c7eb19cd1ba65d987f1170a240c37485829d7b1f8c63e4ebb8c92183275ac12b01713ac635f86c110913ab62f18ea986821f6a753c62315e92f8e41e85f517c53a962fa87dc9d47030c05f811f02993a861f0883310493a76457898c9d371e8c2224e998a6e184a748c12707f53a2e4c580b91d13048c0a64ceb8ba233aa742c77b0ef2009273fc07f10a139ee19c8e7380ee0b62737c4510a5e12d2724c495092e2b526fcc3a9075600925b1c80510060ea41d58b629bef201440186fb020630e2691c39b073a352c0128515100533466918633100e200c1cd839d0a2a0092649c0cd0c2531ee22484b4986308ec1b34b1b85d22c6c46e425386c608e41b4420384a6055c1014ba597a60d9c1348d9e96e71f041634b5d87e20d82579c6c1052a22c254ec17b15e5254e1c287730fe522fe19082f891730b245c485848f3b0cc442d47418cf21eac414473f85d2096417545819c062d72261c01309a911163e48df6888311e428f4307807e26fa13cc5c11d5d08960a982250409095e24c85a882ab05540c141158b82156c2d38ca70fa500fe63d850304f2160422285f5060e11041bb87eb052600fc4c9898d11a623945be8b65059239bc1a5834d10262f540bb805f022a095c440802d10a2231c5d2403f86ee1fac1498cd50fe6188c312803f10f22bec4b184c30eea254c46788e516fa0d2c1a6881317aa045412b8ad289871fac14984c311a63ad4164805f10dd130e3f588e91342130a183ca490e7e0c441838a2313ea20f4724473f94920ddc149867f0e7e264c4698e7a8e7f1fac3a044458bea11122c0c5f506ee1fac149867f088a20544d0899f1766239c66a87f304520d342c0844186220c1c220458181c2140443c896310ea234c1bb829312a62d94164877502ee00ec4288eb50dd911161e683c1088327d4511883d16e509e663d8503088a0ddc3f582930cfe2a3418a873504f216ec73b88bf12fa25ec5d988d111ce2df466a87f3101e140443c89630eea1104261c34b0e7e204a220c97d176633543f583770fe6234418a880f11ce1cd41e883cf1dc2110213cca8d062a0ddc3f582930cfe1e7413c88cf11b223945be899906960d344098257022a30c43a04279951a1e7418a83770c960a4c164805b1cbe292454e8a5904f222e44fa4279862a0ddc14982c719260ddc54e831505260b2402f87eb10262f542618cd51326237c13c44c3862a39b414983770592160473b84c30d112a7618a8e6d0fd6195c2e08e7712fa25ec4738b7d0d12204a3cec73514e6192c1e689f50f3a23644c38e770e721cbc51b8a7d19a2296425385b70b6232640498df88f3b0f0451183cd13ea0f3c1e8831506ee1fac14982c900b62a74524814b1cfe29642e0879c953b0c5414983771cf5111663d8a9d088a16ec1bb87eb151a0c5439a8e77117e25f44bd8bb311a22df466a87f3102a204440785011c9a21e43ca89630ee923b60a58e7e8f3b3b8473b444598f61114281474591da2662222c7eb151a1d1452c8e7314923a1446788d916fa266440a8ddb1022335431286230e721cbc222879c9d0b0c541bb87eb05262d94164805b029639fc4fa83cd1bb6324e4d088df192539fe1928e849ce70c541bb873514e60a4c2b38e730592016c2cc847d0a891d1618a83770fd60a4c73f8a490b82156c73b897d12f6234460f8b7d05923abc36685a5102a376c3a288109cff0c541bb873514e60a4c73d8e738fd6233c5be88110f1e1ce43978a371ce629f273dc2c900b6397a73ccb8b120931ee63d8503151e398e2fa8e469cc3091c1d64e5d9cba2b4a72fc5690c52165a72ece2b115d394e22785350961391e41b87d69c6b1b2c4284e1b907a32ca70cc83d1b1317c43eb4c7b98f626fa6c1ce310c86386a63dcc7b1b112ee63c08bb899d7159c2cb4c7b8a0631ec6758a9d9b061fac51183c1102a26844d388d3153931ee63d8e189c43052c3584e1b9c62368c320c3a50c8138665468ea7151d385636189029c031cac53e4dff803a247a6fcc571001d37c62ce8db98f021e0c03a80249b231cd45394c7b98f636262a28a8c9993139c2a84c7b8a06332463d8cea9b070c541888a2499d717cc546831514461cd453983c10c961fac149872f19d629f473b86cf19a229645f884a70f1e16dc409807d0122341e4d08d019a02) (q (ReplayFast.packedGroup 6 0x18fc0124f158f7a3c5283fc5c318fd41f61e38816a0ef2a3c3f18a909ebf41dc7af42198eca1d7c1358218a0f71d7c3b186df20f309a410c50778c6e18e46fc8da29ebf3d7c401507582020b62839c8391c7941c623e88a30df21bf44b9851720df0914012506d8df21c0426c86d500260662835c4e7004a18bc064860ea0d3024c1805067831237f2832c7ad1051418e35886b30bb2154281cc1252071418609781270c1d392e0668366916f392c03148b3916e22ca82fc08111b137fe0fd8248934b04ac02c44678c36193c48d85bd0ab61f8c4d0899f134a24a44988bb31292328c64e85a51a2a1fd47a0846701d2125c3b98dfea0bb03446ad800e99971f8c665505b837631ba82ccce7185a3e6a82bc1b903e941562ed85b0a0a72df46734edb82c23b6c0d050519f36413e6168bbca09b0a64821504b93920a644e350498a1213ba823c305191141162ad90439d3a1fc2820ca0702fe26b24bac975135540fe09583faa07b185430680f701ad40ee00f8648a073014406b5037904a405441050358e5228da819c72b137d40c626484cd0a3140be81586150c1a03dc816c50f0c9140ae29685050aa540a61d886150c1a03dc2898648a04f06ec17c5025829a03e400980bea04703fc1db50218ab616f465a87c5092e12544708b34a0370fdc80d501f8cf240763d38820a0371ea4411501984e21eca80bc4d509ae1434243501582562d5a7bbc01303f125be13780348ff302542d942c5858a1fe225cc7bf09710f5e1bf83d6807f074c01f4307901a0c1a002c2b70009137e36e84de8f630abc4b747af8f5e00cc3d846918fc61a4278ac7c11e290f5e1c383d6807f203401f4307856e0c1a114c7e70451001640680049cb71fa472d44df89be3dda6afc7eb1abd2ef63f58bbc86f71f9c1bd41d78ace075a7f5c7e71fd537ee36d8dfa9bb71fac6ed4d618fd635827b8c6df1ee13ee63d08dc69da30c8c7684b5d85562d725b8c26716e13e2e29a8fb88de71bcc7c54f4382c63d0a809c4d50a5e136262acc55006940461c98806a01f1b244374b9d902a0ee45ce500d879a383a805c05b05b1402630d8d40a00f0ce46b95005867232f2801c37f198f0c14663500185621f327ffc4b10e413ff615583f105f13fee00580d69ff3178426c4ef18c363bc468a4ff78fc630a27fac33905ad3fce03e8d569da71f9c7694ff18fce0ddc7804fef80ee3fb619a82da9fd70ddc3f94fe9832a3f9e19782d69fcb17bc7db4fe385661f327f0c3c71ea93f7e0b581c89c8720cc7214fdd86821f627edc16303353f662f685969faf01dc2cd4fd5842e1d825bdc56f16f53f4e0db82f89fa3002403d4fcf80a2183a7e6c3350bda01dc6de4fcb85220baa7e4c2b106c13f1e66688129f8b186c68a46958c9e156c30d85a51b163452209c22d0466104a27dc50109f61a527e1c31f05ad3f062fb8b829f7f0a8c45f4fbd855635926abc5bd1aad3eee4d089311d5d3ee622784b29f6f0d043ee4fb5809a1f327d9c0e7081d3ec614882c89f5f205408b85a69f5b0e0c7d5c6250fe9118e31184630b05389e17d8e2705fd2f1e1f88bc69f5301f45df4fa78aea1f327d2c46b10a200f42c34fa38646358a471cc1f16fa238a594c57716513e860c782dc9bc31e6c6f04f9f9342267c4948bb31efe160a623c45b188d3e7615287cc9f371f9c1b887f29f3313b43064f9788a612ca7cac45309693e4e41688069f2303541b34dff9bfe151a7c7c0d50c253e3622684829f1711347a74f89867a07da7c3cd7903913e162b581b29f0712c438e4f818186030402480969eff116c62387f09efb151c3494f7b80ee165a7bcc1b903e531ee26b8c7b09b13dde3bc84750ebe14f422c4f7586e2278a7b9c399194b0a941b049658f76173465247f98fca2ecc5c287bb0c36160c18c806112ca1fe20e5c2fd03960bea7b8c2170ec93dae16d82d701fe3daa7b7c2a505ae0e5e1ca839700493db615386d505b60b5c37d86fd01fe14547b5c24700493da642a896a9ecf0e4406681049ecb09c420080310f693d8e28b810300493d861528e729ebf2b9c1d5880691eb06f438f43d786ee0e141eb88f510e13d761f588249eb720bc343c7ad07d2208a341c6870fea1a06341868117b51a1e4c9899917ba21943e98687081d3d664098bd5021a09445694f578e3e1c7425081c5001d3c5678a829b10a125961188a9d09fe007600e89650ee93a662b48e991335249e2de80611ea6249c64e4ef985223be27aac291060a0b9a7a9c1370c3a1a3a737c4d91cde135243dc43b10f53d4608180f706c93d3e28a84829e9b11e47a5c5ed0b293d262f680ba9e8f08fc1444f4581ea035a7a1c237043133ee1978cfa9e83193c3464f3f905a200a79ec37f0ff12a762338461153914962d485250b4d360e41d8d829e770c8c1ed8dd89e7305ec14a82ca9e6f0f9c5b2c32305fd069e0d38b649d831b5c3d28ec09e6b1e844114f338b52068c03e83009817195c6054f319076325a797c62d10053cb63c787609e571e845514f2987962bf2793c61b19453c96306853f0ebd043e3d3867510510436086810f10293c8e13182889e430c940488bfe9e3f024478ec5dd17c1072e13681ca9e371f9c3f94f198fca1fd212cc6171a29093e12c824e82b305640a882c6849f093c2064f178fca263a78ac29d0abe) (ReplayFast.packedGroup 6 0x470e59491a70c19470601a85371f1f15dc7c751bf96be330e1548cc2a37b12f43fa51bb8bc616c28dcc5c70b8228aa8dbc507089612028daca0f152a0c1c4ee51b3941e2774149834ca363284454b830713bd46be501830713a146b6149836d069946ae4ed8307141946a601983faa34f112c00751a585460b6a820d0411391468e4fd830913c146863b5898ea33f1124258519d866a0b628cdc19d049117262e48a5095632ac44fb830514492ac65528ab0a3330a8c62b51978cea4656589860ca327464c3f587e91415464e50987ed15152aa60258aa8a32337bc50887ed1511463e0288aa9018546366f687f2a31729e451e87291505462651a85cd148d461e2d684b0a30b28ec3968a80a30704bc093899aa30337b4547517f856209b48bec21102e545ee1fa8034a2e7452c8b9517993221fac5085177a29e20528bac27104d21d828b9d15b152d45c609781270c2145be2818a0c955303cc06b4a39955228e452d85c314d1305e1498c16a2db1c940b587cca2d702fc06080f900f545a6524855b14b1459e52386c3148945961f38f58a2c72e3c404516196be0c6c16b515f9406156c500513fa27e290a8aec6750c21456e3f187e9151145661988e72a2af0cdc869515594ee2a0439589c2a2a72a5c52e864f14d545068a08a52a2a3298c3278a54a29f2a4452c864f14cd453653e8491146d34966928a710d8629ba8a4d14914bd452e3f187e5151545265369009149d451e52d864f14d115fe4df857f14e52a7e54f8a74a28b202440183931089450e0db8172a283193c530513f8c36298289ec33505ad44ee30d8a1aa2730e74012423384662bf2725c3971c9544de0928051012d34b631a8d2c876b008401183b49f3315d47cc5135832a0cbc16f4f978f8e1b3c2da85b30a763e5a899c28307c610d274cc5691d323484309485d8b36165402d85bb10ba0b22898c6330ad23b5c4018777177203d407f8e990c2634842cd512f88de134c2828458881300945af8408a25b061c82b512b8a262d7a894c0130be6030a893c2a1115d44963d08828a2472e2c3e651218552003a88fc7c905b54476367911b83122d6288cc19105bd445e03b80dca22b1b3c38f51138762134a888d0a50e4944363678c54a20b1b3c83850ed811a356a705c12905560da46d2823904352fde33890ed1c162fda876c57321da0fdc1fc84f4a1db15cc15788290e3641a2705d0ed1052419487f8d5b15d2382c00750ed87ee0fe440d90ed09ea003c36c910505ee1c925fbcbf7221a20923a2c7450699443e048832505fd44361fb910b87f200d2884c59b013e165234cc69d0d31441e2508ae0a2070ca488146998d32165233dc28303dd19e62b9867b0cf1441601a84a91c1542c63d590b0a2070fe4880c08d05fd43fe04a906a8cf315cc33c8034a1fb25bc3904abd8d9e2af287dc4ad0e4943e61918406a1ef40547d14b4f8a7e04bc5a74573812615cc2dc46e587ca1b9287ac7a50f4600d2879c8b510e92b1e33d809507f200bc6ad871b1c162b1c2dc50f189da0862877c2a3063a358a876c1c50db600d43d58dcc9d8f22f41a686171d8d43ae0fb81f5047a0a22874c2a3063a409a873c02508fe1652872c23d050d438e2f4863f0b2d43860c782daa1bf071c1fb82f8a0d71eac3d680349eb3211c4104f13832e3dac37f4e0b9c1615c42dc46a9802a02fc05c86a90bf13c161f888289d9719948354b8b855223fe153800e9167156c65a486984c20a1a388c8391d96145c12080251ea2097c143440b8f2e2e2a204c07305b1101e0df82fc880b171432787e30c3610243fa84051df625ec4c28b7d1292101c5fc44058c9e10142058bef17f1102630d87e30c9e264c4c6899717ba2df44a48efb17f2102434741d583aa183a127c5691336075630680cd160106c61bf824f081a0b1c1be81d5036222cc0c1422d8fc60f1c38886c51e25039e1bf87e311fe264c4d08f05081e378c63e822d1eb2039c43450dd8f8e1d9c4918b7097d710345f582c6a1b717545c34da1873636827c9c63d1f2543662f58c089e270dfc1828291102626844cf89a711a6237c5d9886505ce0ba463e8add06fa0b240ac80eb0a023c4a79bc1bf07ce3cdc637808d0f922b845aa8bfca1af062437e50d5907238fa869c18705ad395e38f8e570e4143461098034a19f1eb441150cd97722022865c391071e0092864c809218f0e741cd8024a18b201c40190c3873a2ee2860c7c716a61d8458682470a161e3285fc3db05f142f64098bd512d108ae117822aa177208c412826b0a7e00d285cc35d20f142de0358fd8a16b42d44dc872f14dd42d63938735137542ce53b873513850e2611983889ddb156c7768efaa16312943914cb7865232da857c6350c620092856c7cb0ad615b416d90ab830e003a2c0c0770b0142a6121819ea14f0ca473850a58db6428e36c800ea1431b4c36a800ea13f091416e509d9a961e2a84dc5150a2e166a84cc19517821bf428a8f6aa12f2a441e38a228d6b1ac435a850f0aa1160673982db0b02090c84ac1030765424e123824505bd25e6039833112f1424630d8d18a11f17dc267508d95ce1d82845c39d07360d540128b0f09ce184280ac2fd0e42405438f50898a72421e2b7861516f61834842c0f7207136960978da4a1071f243908989210309bc0e4463f8c76))))) (q (q (q (ReplayFast.packedGroup 6 0x204c0fd8f2ca6ab0ddc149834aa4fb15a4314927ca6a726b418789e290cf0ddc433535183aa18443e5875706cd4d3e83b92cca69b4834409534b871e08ec1b05349a15e266a9a1d34314754d1e2778f8ea68b03341db53439456186c5175341a61e465a99fc35b09d21852977c6d1048647ec97788c0a67b0e6c587533b87de0fb401a533985620da41398b409f230acc7c8533798224cd60cb8b0ea66713b422c875f0a7a4a72998c4eb0ec209bc3db532f985e204a996d0af0b354c3615280d5261a2ca2995c49f08b14ca62ba860f0c1a03342718024a64f185c26d860ca64b0354594825306c6185485791f10206142432453238ad242bc7a54ad995b2003a990c38f1af24ada98fc33108114c763e58368a6373d443244d85a2ea36128f8c62b23e14c667c585b8a62f18a42ca53158ede2bd2989c19723894c4612990aea61f13a400752d389d200d281dc02320754b2e96985cb25954c3630a8509072e2f4e5e9836704d2086a985c3810ede263a984c243076d4c1e2b7861501aa082c103800f09524c0a982c19116be0922981c575260300d40698614a5ff17742d852fd9bea3b7297dc7cb0c02094a97cc397054a3fd297bc7f513b60dfc51152f5936606ac4f452f391a6400a978c19105b54bbe903860325c62c2412952ed8c2a4b8c12982b3234d4bae8658364a5d320e463052e784d6099c39252e58cea19dc8678034967f0e6c59f52e38562082c1b452e1a55e4a1296fc66f0ce600d296ec53f0f694b6e33092d98cca00d296bc9ed0c3627a2953d2a714c94b561b0825f085d412e7a2904aa5a728ac2e78a40a41f483c50352d18c36413a90ad215102146268c48a34a59f0d5c3e652cda5662052965c5cd145d46265238a7b14ae4624964c55b18fd2abe557830d061e26ba792c5750a563c949248034a58f3dc430492ac9adb0ac46b652c586b21d92956c2b125594b0e9068810a58327cc1e38a20a57f034c1b452bd8db6400295dc53b0a7e1c9295cc2b10db645f40e18034a56f082c0b952b5852227d24e2ca83138a1cc451e52b3a12e27d2958ca1f078e27c2957d29514914aa63e587c725514ab610b8368a5570a941c69158a55300d40da917ca54f186c52352a5806a07048be52a38c0e0da2950c0d30cca18428bed17d00694a7e7b8800ea53b1d7c92487b6a53749744fb4bcd80662f3294cc1c705f146962b481291d323484732c0311551333e9248f25199d059e1518321234a1f340b3894c8b93399451685c9147d4a5e9268a44a4ab495452e5295951e4a4e30d8a66a49b493454052918f964a3e309852b19f13b664188ed8a51b0ea47e14b61a37e23fc5b0504fa09e22f2945c9910fe94a264c887f523b2284c4e48ebd13f934ee0d58d3aa50f1fd48ec89c918fa27f2942ca0d117a288a7e1c2a31f854a0e2b7865f0c194a065ec87cca4ff2ef4511527d8bd23dea90ac815242a1e4493a527b80a2003a93cc317131d3b7676e8a12973715bc5cd52779422281430d8a00a4eb28241e08a1ea4e70f1c4fe5271a28e2a52937c1250b713b7e76f8a4ea3ef19949378610992b32546738a1123ee2812937c11d0d6549b603a85969e4b13ac792526b940a193c501526985460c7416b52678e1e2042932c0f519f1498e27592618cc2183212ac60f0c2619d46904205869e0d3412a8204a45f1f9c917525f806a032c1048024a4bb279c39689f0a4b71f2c6fe8b12a4b3329c757525780da2d8292aca510c3628fa929ca23077627d2927d24f13d1494601a8dfb001d493e1dd8a16a49b186c531524b865e0b6a924c75f04d61d92923c9f51bb62832922ca091bb627c2921c9f513b60c241645241a456003a91fcb7d187948f601787b684131ea41048760a4770344007416f850a05bc0c2816b0492108c0f75239905248cc306523783220b5a5c3c65f170d48d67f589d2a46714e4690523193fa0f1c4f1522f86ee0d3a916c5b500930124007522b8dbe43443b052298dbe08343b252278112003a64aca291432286c8bc8c94825318340948612a0972aa416e4d2f9a5e412a912c31f05f1488e52b8a65242a2fe2910c2f9001e070401a521f9d3209dc094c129155148760e38300a43728441e689f8a43317445f05217940e0f0450e44839796120c289860ca42b282c1e08a20a42718cc635521180623482907c3bb143947568ea87f51a3234f2906ca7d0f222a12905c6610a81305660a800ea41327bc18489d4a40f083c3b24b6b96d633828e6c12f2399481658587cca4070ac400752018f921b7c8eb51ff8ce247f45ab8820a3fb19c46e151c5854a47128fdd175041e1d843b284eb0f6d46be8d78a5ea3f317ec3af853f0f6d47de68b8a02a39f15d48e751f58f9a2cb489051cf801613b48e751f3907231928f8c62f004947be50691ed99aa276a8f5c31d234947a65af9134a3cf09c44105161854645828f2ca01149e0c1c4e751e3905e31928f0c31f23493bd61548ef4a3bf193c66551dd841a00d436f8dcea3b70abc02c51d986ee0dc44e551d780b2003a8eaca07117a28728e3c51309122f2c24185690c6a185400591c6a3a72d7c16c51d183222d7c16f51cfa39218528e6c031024e348430a51cb9bf233ba8e4c0f7238f049c06b51c5872e0b72783c9f5137e288c78389daa0f7049c00785770c1d38361388e0d20f5) (ReplayFast.packedGroup 6 0x350269dc9bf13ea500451188dd1a75246e539880d14b2292494a8a37229e246a45fc80d117e48864218c32917f22fc5398c95901a29645248a67229e516c4fa48bf992a15d42bb82a3066634fc91084eb14e60a8c406917914b22924533846722ee345c1dc878f21ba22faa31c5d524455186317807aa8bf05840074c2589223092a2dc4671bb5488615186e52441488e2b7945b0b6532561908b2d0546059c3e681cb0dba01223c8d2230f223252a2ec5db0ade2f84a2dc5b11f164212a2cca5f0f22295aa2bc5c1149151562b486331aa9514e410945310494eee3c093baa8a7422480c5429a50650a4842c60d210a1852914cb0f0bfe1dfc914523b9f3248ec3074a9d80c22a7258dc07f00be2c6a822c61b20891d1614c87e706e23e6c1dd8744a8a31e0c0c686fea89f2c3c3fd81970dfd508e53e9169150a508c4ed544d8a7213ba5e2cefd265a2ee45e28808a89729f4a24ca2313ea34ec4df49f394f628844f98d3b1379511e5dc88090dfe090c1d65445832a47aaa21c63327ad3d16416862d1dce50c4a228577192e20947a2944320315116316882d1aa9510e29c8610a883288418689f2a35300c48d4543f87ee20a2a1ec031001613a406b86149e7f1d4c79f4b67881a103c126810916cd50ee4178e3ca8734dc4273875e9bff275435d89d692471f1c58785ff124509d61498c8106da4e5c0ba834b04ea37faa1bcb0f0ffe0644934543594460db44ed54338a7a14e422c800ea86300c401787b2a85f20d462d542d906a3d72a12ce850ea618bca12542b8c2a48a491d54298d4a2f826e5c7a71b95509e8f88ecb0c1950960648610a8471b0c9cf542197664abc8f750898a7a4222480c05112021854284860ea83f1f345ec8f99283b40ec9b1541b846e2be29b1c4ed1f324d8c878541983263aaaa0bc6c50d8e213472488830b49497e915925f001d50560c7800ea82718d48578e851d5608dc3b0541189d6248aa07d165105150360788ca0a81713ac4b35409824204ac06054078fea501650683711445500e197818705bd4eb604093aca3a70cbc8e95401a2d24f8c4fa53ff8f6620a29fec3eb00694fee142842ca7f328347cd8a22a7ef28445268a5d13f2156c14c88aea7eb1fc454753f38042145c65053f187ea003c9bbc57726ed4e1e522924d270d4fbe08e8034a7db065c8578fd6876703d41d953eb8a12185297aca0125ea383c4f453558fce4d529f4c99b1dfa049c55453e78da245d43b08f430dfd4f961599310849f13ac12748cb86e21f9c5d988e71f360d2c3b488caa73f1fb49cf53e38532240a9f0c29110b94f7e9ef8a30a62317f498852a7a54e2a229efca6f14864b245294c7f9412280c4ff915f18fd33be005800d08ae33ba9eeca1d1f36281a848d19123aa49dc89f92a70ed63e6c50b9091143510d619d8434a7b70fcc9ecce07001d3c6e8ec8f1aa7af15a43078aa90b353c9636e84ed1e491d763e380d50eba3e42996c01f2659285651d934314294f563388820927f15d449f53d394ba495450c88bd14054f4633b907aa79f022c00753cd943622f450253cb903a42e430a4a9d80be2a72749d0111d254f263198569278f201c40183991bf2145428593c582523bf29e1cae70c724f065868806878b0c341e28b34a77f211440153bd841e3e4272cc7eb1cb238de3f58e369e9715a47a553bb8c6e200a9dcc4ed001d3f662b48fd8a76f193c83e53b589ce431a9d9c0751cbd4ec650f831313ad4ebe29c87b691d31fac1e0836d052623a26dac0cd1b6a392a895c07315cd093e491824ea22f445c8958471171544ae88b8f7b2256456233dcb5f085906d60da867aa75b0c2464153ab842e05ca9d4c0f901f60b629d3cd6917153dee2f68f7aa24f3a1c8938848a56f0ac495b53a586960d3c1df80c6a7470ac41b353a184d20d8a9cfc293115d32863068ca10c211b863708fe2a73b28cc51a8d6f8fd235ba9cdcb0f0bf617f41cd820f240e1f241b35399818a46b29cbc36d062610327e9c2ad1fa54e5615583db2727432c7d953918c3e1dc468a538f8ad216529c6c7f11fd649da878c00d0dba43c20c2c185041a09229c5c33b029610da9c4c6dd09da248a9c3ca09117a287a50ac9ff117a28529c2c0cd23e24d4407d86b2a64b139c7b849a585664c944d280349c970a947258024a7071f1c2ff9206a703083c587537f81a6094c9a4537d8ade0354159932517760da49bdc673042a00d2703c6df0562381a9bccf711ada139c865537785664c929bac7e31326039c794c3c91e51093e857824ea6571b74276932aa6e73c844e451399f66368489c53719bf22022349c87d0a8f1a4c48e85469f670d8c1b080cd1f651dce3b983811b0d24fe36e893e9f67083c0124383930e21944be8bb307063ecc3fa5327961e07527d5c3871f554c5e2b485e5262d3f6e11b8fda9e533eb47944ee38c4a3b8c3fa4d1992be2ecc68c932716a12cde59b8c80a6df01c477e536da6da065c58788c0a6db090c3bb86d1031e37e42738218a6d7065c9b4cb0f10114d9e5068adf13e94d96018866508a94d8e30a80f71d092ae62f68ab8a6c316ec55c8a9aa6bf01cc16f535d93ea0c3c4df4ab98ad22ae24e6c9cd0612279a9adc56f19ed4d662bb8ce8a65b15a49965357962633a4007532d80f24cb2796c0cb0c1d23a647489a10696)) (q (ReplayFast.packedGroup 6 0x1bf42398b8a91cb144c37c4867951e29644ed822b0fb6219c5bb883d106623145488a0d14fa29244c882e10dc6344c36888e4911b0a4c2ad8cd51f3e264c8bb8c0b125222c444683190d8a1b1c42648e586ee0a4c53392af146e335447289929a270a4c4c8920d14ce4abc8a78e2d1a2d219e1158e1b151e29643ed86e31bea219c3688991152229245338c7f8b7a156c30d864f1f3e491a433c9911a5e219c63f8a0890cf344c4338a549a273aa452292971a26298a754ca490ab62a449068ea9133e2ecc70a92a723d93aa668b8adf13d937d61158d3b906632ca689c9d7150627c43278e2d187931fe5028a0322be284c505864f1cb5219e92a89eb13a2297ca2c8866845708ac5474c698bea3aa2115c22b1fda283451187db045631a4689899120b231fc5488a7d1bea1b4469d907519ce268446f94489a771f0469d50758f1e232ca034c7f866e31fc2f88b82a0b345a453e899115224834673905913421da44fa8299116227cc35c8bc09a2720c45e18d129fdb17d466c4f27952239141834c6998d251cc1158e458bea3eda634c22b0fb63b6441888210fb21f5c13885f11a260fe41958c689a2720c43eb85f11db22084138946b07f61b44a1286f90df646dca4c4977a36e25da643c8c5147531fe36894a6845708ac54748e58b7a24a47228c871a811e4649488df1a82117459a422b94fa283453387db284208ac63f8843178623943c88d129133226404147918c3626443e486d10da61b543c887f5001e0ce41b58e1980d20b6263fc22b1086508463f8fdd0a0531fe2e48a0524ee280c50992890c9e264c4988c7e91cb26442e48a41147e293c515924f184a1564a4743b3a36e1be2115d4210fb608ac472832105463c9c3e386d11c3241d455491e105b2065c1d94f2799ee39a62bb8575282a2d62472ca0d11ca299a722c4910ab6234c49888b1059a4b242d486c50d8e017c08c8e4491cb1f9c3ed94210456292430d92871326239435c8a5913b6156c14988b091cb1f9c30d9287132624c449482e10b923fb47348a1913a2507c2ac85770aea23940078b59062206244da4e699e4e116c37c87690ab63c9c30d87e713b628dc8a6829306324b2422e85a9208a194404186c71cd13fb63f3861b250e508c4c6422b84562924a1087db0672299c68987c70f921b4470c907528de2aa40ca8fec9a27172430d8a59250a51bc4c9819512521bf422d8f268457283452494210fb64b8436885c90456299a472c7e71a2508ae39e91d90fce186c9438993131a266449488d311be239443294ad13d628644e8830507760c646638e6d0456383c8d69355035a2d9aa56c7e70c364a1c4c989291e4e116c37e817514461f9c943899311a6276c8ec94ab998e27d2970c7e71a5e2964970855b132622c43618a8493e7237c45886c313e552a60c78b58a94f065484c8bc116b21f2c3bd9362a94b46dca50d24929333d0c3b25075a0ea183a3c8c98d29322df414c879113f552664c9898d16fa1e4476f8a8b0d8622c2a47ca41147e523c30b9498a843508450654798da233daa10c8c50bee1f7419c83412841344e0d38d13190f05d46434d139a264a1aa10d421280f2374a245047a35220a270cc031286220a409391cd0c1e185481d85090f1613bc36986f893ff0d046b947db951e1f6c70c8bb113fe2832695c56f0bb616cc82a8831206d27fe70c856f0fb6176c2d9807d13fe20c46958a91144627d49299047183a276a823c299060a411a4ffce1913fe1f6a70cca7314fa40d43ed8e1914e6283453e903514fa1f6c2f88cd90fb617c47db94069a571f74195832128e527fe2ed87d68fb727fc19f87db175a27fe54789ff067234aaa03c6bb0fce34ea695ca730fba178c2fb8a4914fa501c69550758c2a40ec284909520ea19224ffc9ff068251e24ffc9ff197a51924ffca6714fa52843f38a070e5235cc4ff54a1a942528e35d8a72a9432924a508a0d0526276aa50c61b250e264c458855b14a635cc69553198ade177c01a812702564c6430a47db8fb60ce4a4fc34128e51f6e53e949f0fba177c3ed549f952235cc48d549d9162039a823c0e711be411a02ec05d01cd526e71b899ea927524c53b54998c1e03144c8861b25ae293c50b924f05323fdc1b88e94a92f1f742dd9490a92b178c7db54938e5228eaa48c28f0f862cc416c548d93a2277ca4689caa91f29345278a3f142e5236327904ea9171f6c53e548990562bb440187530c2150aea1587c70ec92e8e4df8a0d14fa29cc4ed8a2317465122a43c00b0aee513430a54858c6e2c3c6fc82451009520e07a80fb08aa184429686b2a3ef3b5c9dd8df89943325c3168c63171e2d1428891f7194139e673c8582a90320dc3168c97100637e4285851123ee4fcaa3fd171194151f641c8c32a8f729e48a089ef0fd60a640d5830b19753ea61dc8fa891b7236c7aa46b5907a17d40a5833f0d6a00c47c0547994e651de50689bf255e276c511817f0622069aa03ca0d0fce501aa3ac56f0c1a3e2c8dd5473a3562a423edd03514e51a9e2fa80bd0d4e1f6a91ec031247951c628b878ca8df26fc3988a36933b1b544ce546d832e447c84986fea5e34dbc154807125e242baa35c825104246a480c546981ee33e2a33cc2d1f8951962f192229d4b0ce4752545b80922532a03ca37255e299c23294071806) (q (ReplayFast.packedGroup 6 0x28343318f26845b08b475f488d8fb62c8c53e8a2b2912283452c87b928ca1aec15b850314921ae432594811b162a3c53385c91522186c4464d8b8b9229dc89f93df06ee362c9454a2b941a51945e686c30d761ae43258cb11456413c5298a5714ba51763bb88cd1e861d82515d465056e140c36186bb14565204539941f150928ae15b85030f721efc515864b1086520471992fd14ce1aec3df87b928ba2a5c6128a3a9457280450b8a3f1482293c28183c12902309451554658cea19dca359464a91347cc8398d24a8d720cc361803507d2208c3d48a84a8cb51aca3254838eee1ea48ba8822a8cb29243258a0d14b22a3c35d8a6728bb1efc3dc82b70b7a186c9438443132624a449884b90b492c8e53e87db28ba29645068a490ab634ec32582b705262c8c83991931162240c4d0892f2592192c28192c3290228f2591c64b056e140ca4085c905262c8c54b94651475517650687db1492192ca2e8a590ab651ec54854818bee004c704867d025a048c6bb547ba93649faa2ed45d151e51ae4158e391fba51baa32c4910fd622caa2eca0d149229642ad92e114cd5166005800d0569413e3f7925514be413c50c4b238fce0a4c2ad92e1164632d2a28c28503260efa91dcf99001e15dc91d544f90e221d442488b500be0b241668311030550b6030861d0b0950ae8f18aa2a82f1efca0b48738f2e21ca09ac5c50269495e40691769db73b6c0cf4bc5a4ae2f128b6c63322d9200609788008e231c446c04979874225e28d2c2a92349480636e9200808f0a5c0235069855e41a2a12c7a127a950863d088310cc62082344c5290d113ca63f18f28a397431c8e54db59b6a00929f6c56927d94e1640692cc934b03544d248db860a236a612c5c31849475600f93849bdf37bc8ea4edb9afa3b6a39bc4970e6d4a262de92889d1f1fac74753218c663d2a96ac3dd25a92f4e1528bd2a43f0ac4990518f824a463a8b6d21f24c9430636d916c9c17085c8604801805e382a388c8010e2125e600f8978924f18744934ba5854a2e9201fc2b7007d504e3329424a7b71b44a095257a89e47da56ccb1315b1469601092568b27164c8d2507b825e41ea900c7c724014a9615692a4a2fb0ac48be511d801a4472841c00d2105421e33890869fe30a4c7f840478abe011a9d3c7cb274d4ece2f493b2a22f159c88b52c98b7e4b22995c7a927b519b6336942ca45f15d49954b87852648ba2e8c5d1170d47068e08b28a39f473c7cc4c178fce305a8abc2a722ad42de2b690b699371b6c64d5133864644ca476c5dd11d9427628b909ca0cf1b548334c659076319297ec34525f934ae32f8d2aa71f1b54a284ee78cc63b9a932c633271d2ac615b8ab0a4b71f1c92d5199863646628c3c53b230d438615390e086af0d5c9325179901a45e27b1c2471ec54b86149861b0fce3a7466a43bf86763dda09ac3bf026a2f6a944c0610c3a24aa802c651026a1a3a3edc0f51519077e1be81de8eb320443878eec85e7193c6b7403b80760812115ce9d250d03d611587db01ea1d64179900528c90bce11587db01ea1d64a32856f01ea177c2d987dd210a40ac17983b1014a3ae2179c6d10eee1bec6b2805305e6059415a40f5a0e620dc3169481192e200c6a28ae701ea03ec3eb86110d6617c427585508eb308ac3ed907325c21d642e48a0d14fa1fac944541f8da21ddc37c94a50df5501e1958c5e8eb3401c3ac89ff28e54c661b68cc6a5c31d64548501f8da21ddc9b686fa8fb71d6411587db106e407c60c929786820ce48b7501f84561f6c41b88390eb2407c19687dd0b7617dc5488a7d23264a265338a0d22d229645118a3707823092747c3c119ce3a3c8d652238aee15d483a8189001d407e80f8a7c9ed741d430691b70dfa1c043e487811ed541d63e3857516b1407e3ac9193152248345068a8526ce1b0c6504da98ffa36a46fc4d139a16202407a83ac9a17142c3c44ca1a802267a3edc22b0fb6219e3169481192e200c1238ca11a8a520c1d647db8eb230cc7ee916e8fab2874a3d89b88eb308ac4158e33045620ac3eb87d915da209413887d520e60fec09394890c6e18e458791cf1b462b9c11c942b0eb237dc68547d5845620ac3ec833f28d508ae3ed822b0ade1f542ed8d2b17621f742d9830300fa219c1908d130da251749d387cc9a272a449068a0d1abe268446f888913e9340685087cc90cf08ac3ea85db0fba34aca4f47d58456219c3ea8333067a51cc41987d71042514c412901f0f524c623eac7d50672219a3eac8670456340468987d52445344e615822a9a03219c181822b0ade1f6c2ef87d70b6616c403e84a3093e210c8428d130da21f3414782f300a6003c0b286fb0ed21d4c41483b9151e283478d8d011325344e4808d2109de428478947318e6226fa5f1cf6d032a07e40fa828303a1219e60c822b8456219c5f18d129e27142c37c4d13951e29643ed822b10ce29241998bad1a2641d4462840923da299a204c2a30f1e483436894791b4e15d420484811e2547b63ee85bb0ab6264430d8d171f3e26844cf86b9125222c45d9949706d64a2a83acd130fb608ac4338a4906662eb4754ca0d1d5229f282cc19524d1322e2b18c8a9edb063c7b64ea98ab6264453389f5229e31fc14c8e5b1beb1b445424d138456219c1998bad1521302e0ca909916ef) (ReplayFast.packedGroup 6 0x1b443bb82ab157644e46239325001d1e4622e8731149205dc4d089931f521e4451d8959276e0dfc30d8f3d1e321da454586d113cd28ee4d08bc31a2e28d23c8c17713421f3c3c8822a897f41b437c8701048608dc9c786d31f22003a22ec9db1f5205dc4d08993128e29243e7822b08ba12dc25f904f14764a545478c7d0fca2a1436889e70ed23cf24f3c37f0df6279c37c4a3ba09e4a5454789f518fa0aac91187e517ca2a1225fc791097e256430d8ebd1521279e22d817520122e2466344bf896e156c4f3907f164a12fa4f3c64f22a627ec30d82ab244631f45f2914a897f12dc2de89e70c36402425f868c93cf2a5c4fc881122b60aac9118be48f232a448a782f3102e3684542445d82ee264c7d487cf04561e447d48177134211743e7822b1786193c51d89ff13cd28ee15588c524462f949ce4a35990e27e222ed3b708b9256654b915320f91e4682789ff14764d0c1bf8f3d1e321da451a86d11bfe372c37d803503123aa20bbc177144511764ff8a3c82ef276c0bb8a4914ce24c446f855b0b7a3e9a0bbca491f521f3c115904f13b611745478a67125216f44ed895911be234c1bf861b20120c6422d89bf28de23144fa886d198e06ac0ba81771eaa1bf41e186b91c921c4a22ec9311252156c1a089ff0b92299c5479295229a28dc80485a908ba01f43c88bc713e91e46498855b0b4a19342d4811912520c644ac8291060a2ccc3c88d430e2547b60668368845b0a44182822d19293e9e548914f20fe169451b8497092a23147d389f4a27719dc1fa8824a1d32ecc79e504f905640d676b93bb218d3ea65398a7d1f5240ca6d0c3b925660aac6d09139188e2c3c3be84e7264a408e7c7800e9f5329f44ff90349f4f0a441e3830516693dfe4018f53a67a2012784c3f51c493be61ae8edf967a389401a8dff9bfe0acc06a8f089d5300bc33b8e2327e13896017867701a64ddc956800f1c4713b49814dff8f52085499586dd1be713b43b3435d8cea043c27587a716a62c4c8cb8615207651c41ae87629a870f0ca0b4d25a07651c268cc2b31b4a094c81180589943205440883b90f1e381a64ac7e305220f1c182949c98ff193c2ad85bd0e123be2623c6dd1f4d309654e82c6978727ec4628a3c975745cc5278a6d1dbe2a5c4fd8df30c360a448214b239a32267a541c02f01a6183c30a85091bae40ec32483670202269453184ef001a086a531c4ed042e003a52acea513b528be3f387eb152d27ce3f582991c49246e30d8b8517663dfc80448bf832a22de7b68408845708ac54647d5961e183a204c1f903ea09840e8422b911a03d4325822b0faa1ee435c87bf0f8252244ed83330812298c5228a55249a2a042de8bad150622dc5c28bb30dd240247e28c4714dd22de497899f1aae49147d48814881308ac44687d529122a3c446822b0faa276c5d588b70812283245bcbab0d761ae43dc88bf1406280450288b7140d22fe5d586b90f72528c52c8a4901ea192c45b8a6d13da376c4d089312592401c51748b798fe2a423eaca7d13b62834a3e8bab0faa2a3c204ca59149222dc5488a67200e0ccc20491ec916f29243f3947d01ea192c5338a911236520445f92c32302519a3ead47d151e29645d587d514923aa454847d58fce299c5488c95149227bc2ad82991c4630f2115c22b14f90cde3608eb110a221c444f836f109e3582115ca0d04561b0c35d87c10f7e1ee407a864b111a34945e68d43164622dc3ea901f22ce295c5328a8b242a26844988d5700fa2efc19b89f28fab2f346a1864b1486294c53c9217143a29845de8c25134228c44988d5700fa2efca4087d4916f03d465886bb0d721ee432588431492328445b8bc31bfe286c5148c7f144d37fe36187c10d724bf48278a6d14ca29ac5de88cb133d2c8e07a89cf1646140c6ff89d92902507a692c0f50c9619d433b8f5321d220ac7af91f71a4943a607a864b14b229245118a67209f2a3c003c5bd0d8e1b1435d87b906e2186c3fa8993132e24a44988949201232749648eaf0d1a00e427c80069ea71b0c35c89d1139e274c4e58dff13b200d41258f5313be20aca414f538b7a1b1c3df87b906e2186c3fa8993132e24a44988949193a3abc2d2900500723922650d04f14b922de53b8a79143a4b44530422b81ea192c446822b14c6291452a8a09143e275c2ad88b7179a2a0c6a187eb177a26844cf89311aae01f45df93e313e122de5228a63143e282407a864b14aa275c45b8a81105630ca115ca0d111a29246508a59045603d45e68d4313b6288c5338a91177e1fac1e08bf900fa26844988d56866f0cdc07a8bcd032a3db40e881f11e8e0a2416b82410f922f02650c88d01ea2924115864b15221fac65092cc942b0ce43ef422b942a08aa793c3f721d128564158c3313b508ae54780f50c96285452c80f50cee19d4325822b14ce0c842ad87e70c3616f401a83f7177e01f42d3892f19572e145d989031956524245bc5bd0c36156c3f388bd1326265c4948931116225248048c9d10f60a8414f8f53116d08ae2ad87e713a6272c01a91d90c3616f412587f50456264c4cb82a1053e24c44a485a5200a392250aca8f1b16172452c87e70ab6285414c89f4942b22bc65a898d092228526c5d00713b52c8e4f089d313be186ca464a2b8fce3e6c89d87f0911b2a343edc7db111a)))) (q (q (ReplayFast.packedGroup 6 0x2ee46d743b382ee15bc1d982a5165a2f943e68c47178e003c9be80d517862eec339933b006a3c2c10a8f91072e0e542738b490ec50ece524817708ce1fbc533861b07661b7436f800f26fa03545dd933b152228d43ae8dd7165128d606a8bbb0c9619cc665803506d608547c843b38766119c3f7817715ee28d4007856f20012e2612181a0946b05dc51a85df0766119c3f78a670ade2e2424f87690b621a546864af785662fba51ac1770bc60ecc5d684670fde210c53381770fc2350c6158a350ed2349457b8d850cde19cc9528245034136162b785b11f16183257bca9115ee51d26a1c3b308ce1fbc5338b890ed234941968f991a1b2a4457bc64b15ed2fbe2b7937d01aa2eec5f780d5177615bc5948a831bae34946c2803499971fbc3f18ccd269d31fe13281f69897091c1db4c2b8ade003c9be80d5177612cc2d88bef8ce600d410a91751f22091c5a44bad88ce1fbc4218ead02ed2bde3f78fc5131a2df49a74a35842e15bc7b8876109d63e2c3db8271258e16c24f3c0911895245628a848888cf0ecc0bb879f08ce455234ac2ab122a0cb4738866f2675119e23387710f922bdc06a869517760d9c9bd875c88cf1dc42b787cd08ce2c2a3cfd49502ed1dc69e18f7e8d2b1ffc86384e71f1d13c65f682fc88cf13b42338ae70ff6324a233cf2527360d7a1d9c3b3108630ac0bb43b38e1e1b443bb90c7076620221ebc2c5240d05de0bb8a5883bb07743fa43899bba3f6a0bbc17707ae0ccc5d6869502ee0f5ca3e8a4914ce16f419987cf04560a941c682d900b60adc201834508ce186c64e8929132629cc83b87f10ee2453c4c9861b0fea1fc42de8d510711119e0bb83d728fa2a3a1ebc1771a761a541eb8d4314ce29240bb87cf045620e480892e9161e09041eb8a91067e16f441c90110c2e0e4c2178437077204cc3278bef1a190f5e34a81770f9e08ac8398ef90d2a05dc8398a6714922a3c3e7822b07ae2a4453e87e313ea29cc4ed846718fe345a1ebca6708060d1417083db05560c9c5ff939300fa13c4548861b0b7a1f8c3278d57125e24c45d98947134235447e287f50d1e345c5fc8389021a09741eb469582ee1a541998bad149205dc8f987cf04561a546ef819706660a941c682d90f3e2a3c8b9805b14ce16f430d8c9d124a2df4548864f25851e7e152870f263d1a560bb8d3b14fa29240bb91f30d2a1e7c53348db9f7635ba3cfd173152216f42ad86e3241a193c40889a1133e24a44988bb320fe1e7c30d91bd13b6327415f8e2c8f3f193c2ad89df1512396c1488a348d2b05dc8f987cf0456279c5248a7d15221a54533470f9d521e7a34acf3d1c9605dc36887cf04563e7c1dc869526f23da4956469582ee1b447258f3d1f3e0ee43e7822b0f3e432c7d9828f05661a543b488db001d1a56327861b0b7a411434a870f19953e7e30d85bd0ab63e7c92b4f69819a3a123cfcb130f3d3cf60bb91f320ed3aa63bc93249c9705dc8f98a8e91b713b41af8cb10ebd05de52c817711b637d6539903314f936d61f88fd282ef05dc46d8fc12915368614e88509a87299c524917315224604906864f1022267c5d98fc5151d34363278c86999f16f45334c87a41a205a5e1c0d50f8e1d745e186149843156c6104bc787322f1c9de800e978f2c3c608877d1b692f0e273839696931e34a388b48971315d42768ccf266649248fc9028947b19dc9f848db971228f446d8a48947b05dc850833900d2447a46dcb890daa1f1c3e7822b02ee236c51e87312142299c2de81970f9e08ac15280d5261a2f4c325836b05aa016403e8eaf125e2ecc54792af1e322a125c4c7cf045605dc15287cd1626063c5994b2580422c92599c6fb0dfa145497c4b25803e1e2a51ec73113cd28ee1528be50aee25ae623800e92570e5c01280cd17a5236e0bb87cf04561cc4910479f8da21de42739249253a333c8fc84df0c2a035494f4799854a0e5c7b782d9032e01cc0124731854a47dc1cc904f0a421cc43cc87fb266e3fd23ccc39918222ee43c08783019a392c5e48ba504220ffc097803108a91cc62908399054a0c847b682d7266e2ee40668ba48a431b443bb93370df505de0bb8a5887672c3c107920723f60b16301836482ef29f45338a230f9e08ac7d4817707661e3c524855b0e622034547861b13b60dfc3cc82910a420b14326865110aa25ac3cf86c30fca3a7478c452184a2097412d88da858b0a441bf861b0b7a0c14495880d0ab628ec46988df1262331c43685a50e1e22c43f28521058a251251dc80d128e264c8028f190a411e661bf861b0b7a156c3cc864b0cea19dc01a8dff13ea2a144628f19229a34344c947999e0a27d2290c68d0a423da43cf4731949205dc3988a910f321e6c4ed87e30c9e186c2de8ebd132626344cb892912622df44a483191aae309c8028d1c8e631f3c1158fa902ee2a3c1d9c78f209e2a4490686d10eee1cc41d9875e82ef05dc51149e78da21e4459e86750f4e5044275882116a625663b38b1327951e466ff810f1c4a00d2398c7770da2413c46686f908e611ec97790c726d105de0bb8a6688bb094c10d417793b6117439887cf04563ea43c8904f02ee264c5248959151e0dfc30d8f3d1e321da46fa89e692b328dc46289f48f2305dc4d08fa90f9e08ac3c889e10c9e345c1798817276e277c4ec83b9138e) (q (ReplayFast.packedGroup 6 0x1edc4ed8a2315ba0a441bf899311a6237c4588cc7206e1aec0bf89ba8f6f1da48ba86b9144632544ed41dd8c96156c54887e307fe00c4069812b0f6e3e9c30b91f1041e077468a89db1446264c1488d0313520dfc49488d311be3c0416385a119462a7481b41dd8fc61da43b087c924020d9c02d8a2306d607744ed41cfa04e07341dc80a520da49cc5478a910fc6073c617470f88f6133a0e7c6d10772073c138826922ea1d9c3b4877b1d0a13b48f880cd1b8a0dac9228d870c96264c0ea88d3162645fc4ed8a2302ea52aa0e7c70f0da20ffc0e780310cca034c71287b714c61da43bd91f1284e3da49a8907b0f961d5c1b581731b0e05d44c988d313b652ac5115273814a41f481386ab039947ee9a6899f17664bda6e2cd431f22480a5f7c02f00662c4c0c492a894c719948fd91f114c51aae2f88013068250241ff80330d551e1e5489181241a40cc8aa41cd97de00bc01990270f0e41f405281cd0d56455454892b30fc647b43258dc5185d47b68aa8f07269d40de50e8a6f045a27526e2c2150fc64ddc6e28d6d06c2003c3e484ed1f320d7c3b386170ed21e3c9974dc5a6ee08546e291f11ec64bec57c929e9b8b4ddc7cc8b43001e47b436f8dfd1c0d1aae2f8801318d20d0463d86ab1f0107365f78033204e1e1c052907d0be220dc316880710061dc46f4839b218e1ebc685828d0a9e14549398273039a003425a84ce97df409c3c3907d014a4b0496381cf22aa2a4495987e317de30be783934c97df0a2c5f780350cc24ddc61782b11ada085c36f91ed02e530be2a686610fc6003c0ce849d0dba3e646e290370c2e47c43c7820f0492204c3b48c2ea58f02942f88fb6a5834b6c0bb529f91aa003a8becc0f001d45ae69b8fc098972c946254fc1a54a2b625f7c6651efd1e1e052906d20fa17c48b58bef253e00cc3c38fc100160acc06a8d4304a60da41db802123e213bc9394fc1a1424b04158821106c20da48f680cd1f811e1e01986d1042a1e1c137917d2582303e1598c0ea2fb45f46b652c19cea4a96239800e8f0f0854368878705664a928bec2b123da45f2952c2150da2381c3b391a71ce94a7e94f8e38a0db18b4836529f918a073c2f8883717de00d43309377253e13ac7b4862f227e47c294fd0a1254a4b047e4847308f61bdc94f800e9f931bf473a89211f914b0637c86fb08e624845858360a54b4a9437e86f9164a4c22952c47308f62c2c00791ed0df64a7e95b878aa3db24848f6930897df19940698f7f02864ddc5f790a123e24bec9768fa8a2d7231405285f1002631a41a08837251600bc7c086a326ee025c8b5528ba1d607440c48d791e8e07e2939c21106b22c526dfc39706aa3d8c6df524d86d649163f18815242b30b46c34a6381a62ca495093650c1e298c3e38760a3f3524c5404fc78fc63f1a8f9d14d263a183a8e5c02f006609ac4b7836906c207cc0669308a2b7003473a514d965208441039329001d1f6e3ed8a54a2971b445af839f09ce1de410c513f8da2083c7428764a0ff20dc3b8507d814a17d4839cfb7175941b641b90c4960b3ea458286f8a09f1f8c9974f699f322ca494f8f690c2141268f881d4a06f13b47cc91f11ec6481a819c7e31026267c5d989db15ba288a813cfed014940161558c4711aa003c06a93770c2a13ac99d4fc198961bea7ddc10d081d3ea637e82450df130de9068c3697df034c5f792a09f4f38940698b2922e2183c83d8a630f96382c1b34cc9824200c48b88cc90d5d0776148830503b93dfe71280d326ee4ab40074e25805e00c47114bef8d5e14149b24177906e18b464b8f7f218e14442fa86ac814b05dc2b78ea90ce203d45f785df23fa16cc251849f206e20ac8178e25006a0fcc9bb800f1b5e40a43ee80a509b13e7e1f088249c4b00c459783f51c4a50c27cbc03115053cf62118d429d533aa45f483b29d533aa45d64ef9a5a6185277bc5170f153ae60e881f69d5b00c401780d3001e4c0c10d850925d53aa60bb8ef707651c4641c8711202113c6048832d09e239c2725c1bb03ed37769c38a809b5f1b548004d43a7420d9a686c5b30b62022c24f90a12002003a683c453190d332e04a8034997b1fd46c392a70ed644fa643c56f2375235615888d4990727e463e89c69857135c26a850d0aa51e7ea258a0c87670ecc5f7879f200e51ca5f7c79f17592f1e174888924e52eb6a378a7c9693086c1b243b382ee178c1d94af78c2a412430743b38766210c3eb45578c1a150431b855694f71354226901687db0aac1f6902687670ecc3cf8df4937b29ec39589bc93530c1418589a88e630c1464144bf87fe0d821d9c3b302ee12fc39885e302ed28d631c8b0f18da2ee40c987008e631b4c2b786d5001e0354398866f0ce600d43e4808b1f2e016465e8e39016228d47c78d2120563ae251acb0f0ffe081c7c849c5990e4ac46438d6f25811cc62b785b10b66240429a8614897f05dc2f1817707661e7c398856f0f9a0ac41598a350cde2bdc31c8bb90c6e154c00789c508e612fa57bc56f0f9a0acc158800f0e621d745dc80cd0c26348473a49c58f3e00540bb856f0f9a0acc158873119ea28d496f864b051e0ecc31b8639161e472c2fe807b1d12081c1b287dd01760ee4181807d1a0e321c4e24a358ade003c2d884491ce91d7637c880908ea431a233c639161e) (ReplayFast.packedGroup 6 0x4ddc4f7800d18d6423a4f7cb1320522b623edc487014a0b4c01980311e261dc44808639161e1f6c0a692fb1846185489b8d76890f0b4c052803300623c4c62a85330f461dc40d18901094a0b145948f870c1a2c2c0078559168e379484784870a2a27bc608922093df2a444ea89f5150a1af43f489ef14e30a444ed49ef9206288c46e89a91d7d27564f789d5143a450453889a90fd232ea789c2d3058a029478986171f92155c9bb917323022a445478d15131a2df47fa84ab001e2c2c59d860106c60da46eb81691f7e3da27fac2c50aae02949bb803300623fd42ba92d3205211627facfa7001d155e0528033006218dc587848925f61f3415882b3161650cc25592d30aad3f266e483d71a493c4e1698f871e253e9e6f28c5e9f0f00cc018857525a61832789c0a505a62ca41628f01001d27564ea829113dd3c063b881b918bd2c8e59487a31f324f62169c0a516464ddc8528b2326ee0b1405282d31a4a3c046e28dd909422c2c0078f038f9a30bc3008f030f693c061628b2305a6349430b8f0122e646045488a8f1a2a26345be8f13096215d467a8f69a29e4e12789cdd901493c060528dc59efe30e6760803485a72c8c9bb8843014a371461c87d91bb21284585800f0f9a30bc3da925b23e64534066836105a64c226ecc7210e3a09bc3da4c39987212c422785750c1930e62aa8b23058a37143c29377014a2ec42ba8cf50f9a183c0698035210606f43904bb1814a2c2c00784850f9a2ec43da91f3229a496c066860b06c2146461c4dc5a6ee02947bf8f99001e34066808e069a0743f49284d018f4a00d2591c0a51646325636b8b2d0c6e30de66f90a4965b029459490a496472cb40528b23161e4bec67a87cd161630dc643c4a1210530de1628b2d18bd2c8e59682c5014a2ca45a18b230f9615d40078c2f0f6a453492d836107363dcc0d04c2f8e3e070c0b492bf00692ec6392925102d24afa596c0a517622cb25e1cb29001d2cb659680a5185e2c3c97d87cd07ae2c2c2508bc30e4206f498143d78c6e431c587863915ce083c1eb4c2f814a2cb45948b43164615d400781b90e3e1ed413281dc9667193c5994b238f9a18343078b2316152d0e5a187cb22721df42738809258a18425a1c7cd264e2d0c3bf880898470cac6ec4b2d814a2cb45d8c6d7214a337c31b8b28965b02941628b2d0c7218dc587848925f633d43e682b10566003c1af8bb117872c3c22786030e3a2cfc3da4bb1814a4c0c22c81bd09161c7c3c78a230b9229648b48a67229e2a444fa8b3398464eda529ca4314a629e48a08be686bf2b9c1af4b2d965226f42ba860d0c1e2c8e22780d314c71c844b7871c937b12c46f2800e858b029436782c50ade36bc3e682b315d2321a162c0a50d9e0b1442189bd00661dc44808e390fb21edc19c8fdd1c66375c7c349bd858a210c9bb8e390f0d26ee3679415166525de2508473127d1e1e05287d90d9e0ce47ee8e330dc200342ba8e750f9a11d43c346e18d9e12c43708b58858b029436782c5006200cc3b8890112ee1294886853313761f6c8478b2908f63f048638d7893771b3c23381b9232925de01986cf01ea1f6c3db49018a7214d438e47db8c6e2c3c86392fb19ea3e1a3dbcb290c1a15d4a2f90748ee31c7c29e87208bb73f2486186f8858b029436785db0f6e1dc429082c48ee31b3c3ae8b0f1f524bec23992048ebb1aac0668bb90df21a5440442c58ee21ddc466875d0ffe248416287648f6f1b3c233875d0d56034c066803517722fbc37c8daf23851d763bb88c10df21a5623d90c68bb7029436785db0f6e1d7429086948f6f02943678637161e4bec67a87cd1f521e1e240919f21051d763678b290d5603345dc86fb0df21d748cf86e1a8be1c82355c61108aa141c78946958eee23344bb86f88bb7029407ac6cf223a119c594800f26521e0c3ae40a5814a2e8407a44538c2a03541ad8d00847f14e46d7861501aa4284a1941dd868236b20e6c535099d05b6011862b03a903d605281cd176202940e6865f01ea15bc2ed85b320aa05dc0b682a50f9a114c11f84a317061a5435589f522aa1b848b98a9114e648340ee8b2313791b8615287cd165a2f0c00746ab8f9a2f9448090a0847f029432f80f5054a15bc82a85db1b0a3e2c31591f10c2a0e5c06a81719fea062c007416d814a073432f80f502ee15bc2ed85b320aa1aac3db84a3093e1f6c3d786e1001e0ac43e6817102da08fc1dc94950f0d08fe158933906c20da411f93448fb715bc46a93ce8f6f02940e6865f01ea05dc35585db1b0a185c3db91730fb60ee48fc91fb23151f6e0e680a50cbe03d40bb856f20aa1aac2ed8d850c2e1edc4dd8f8b0c2a03543ed8bac937745cc8fc918b256647ea3edcfbd06563f4c229800e8f6f02940e6865f01ea15bc82a8f8b0c2a03542ed8d8523e24c1c0bb86ab11aa40140078d0715f21d9c3b4878f23f2462c95990328d5715bc32f85db1a1a15bc6d7865f20aa176c6c28f8b23e2185406a800f214211247d441cd814a1f3c3ed80a5039a20f46c4907c83bb30dc51141cd839a401c83e41cf94fa2a14361874a839b41f405281cd0772409c0e786ab03ba1e1c41b862d100e200c960839b218e0d5428581a10c261f1c8bf8b1283bb029483e81cd204e1aac0e7907f13ea29245478a9114b21f8c2ad91ed03ba))) (q (ReplayFast.packedGroup 6 0x12942a687dd202e02dc35746a7976207b2317c4af20a90fbe2a68b4683db067c052816d16263e7401980310ee22404306861501aa35fc31781ed19ea07220f6c1bf012e1a9a0c6cb2309d61e8ca088b1323e218320b6c19f014a05b41f7800d14f215bc0c6883d1bb21f5c2f884b0831b0fbc158816d014a06340f692b9005e034c3da836702d21c7a0f6c2b102c2058c38f871106c1063653c80a5033e15bc1f7800d02da376425885f10fba05dc0c6833923020dac0068dd909620ac4004917303da2e2495c802f0f6a30bc38f8f570772068c54787f313b6264c46f89f51eaa288a0f6c2b103721c7c3da82651bfa1c440f691ca831b067c2f8800d001205dc05289bb18961bec37c818d261213148f880fb0d5d29e65d883ee8c5f2ba482a43ef82da067c0bb80a5162637647ce850915d2003c1628449089e18bc8f893030c2a01ec01788bb14f23ea40cf81770f0a029438f826523e2081c5898f9d07de0d8412482ab033a44dc353c3410d4d0fbe01783ee94f3081c0178f9d04c206f473a8785033a09241f7c3570f9905b6052819f02ee05b45458217056229e42b788bb07de0f7c0698367186e1e3c6418dbf264a0e5a641c0a51176048409583b9001a00246418d77151e2a443f18f071025320e090812b014a26f400a85f51992518405d4c37842e0ac40bb8a8b1176034c1b381210ade00345a9871d0e3e382c2ff84b102c2319c2f88bab898a1aba545cf7f1a0129e65d8816d833e05dc0528b1302da412453c88bb26ee3714007877b09da00d43d2896694f32c4c71285df9fc6003a284c0d50bbe2ca222acdd708aa0d6e0108dd483ab27845458a790d7a2eaa0cfc0a503aa00cc1ad87c70db21b6c36b800f01aa2ca430a8509033e308e81d86490436040c7c8419f83aa0d6c3e380a50db61b6400780d50c2a14d429c902b0d9e2ca463585090dae00cc018819f218e3e446cf8d8116070ffc39181bf211e317a1adc1d506b62c0c61180a50ee206e40b08c3717d2317a61bcbe920e92c8e2758b2298470d6c5d8c2b116760292596c7f1132624a42c18465146d2c8e3d18b529607067c1ad80a503aa00cc01883ff150707143b849d58a7214d464d49a584160d9a1adc19f03aa2c4c1af87cd267e003a0eac0a506b61f1c36b81d5165a03542efd3eb19bd0d6e0cf85df056200341ad80a511760f7c42189a50ade1f5c4ea8b031bb1275605288bb01a60f7c99d82b10772085c1b389d522e23d8c3b249d5908602943ec83030fae15bc00684e7072e2754705878f15062c0e2fb84b095071c840d18a9120ee204c4d0899f11be2ecc5418a7105cd2a0e4f289f925ae320a4eac00d001238e437049a59f3a2a0a2efc19f014a177c1ef88ba8bbf0d6c0cf80a51176177c6ec8b1301a63e747cb8615089e2c2a2efc0d31c4a003c2bb85de9177298c5f68b570e3d177e7ce860f0c2a375c28484ed0c92003c08082b3090f350c4d2435b814a32540cf80a506b60ac459d84870e221c7c5f683df01a6177a388c2710f69177e052819f06b60ac46b28b3b090e3764245933b034606e40b483670732431c31b86ab152229244ea8a850fd21af44fa89db052229648a78ccf1165121e158908b2452085c4048b0306cd0d6e1ad835f8aee3f8a1adc00f0aea1f34162835b0c7218541af85de858b183430780d31176298a0d0cdd706c9067e05282c50aaa067c9bb81d50ade121a0cfc0a5058a15549bb81d50342067c3888b230ee200346358d790372432c2878c5f168f12948474b2383aa0294589800f20522b5e2558ad68e2300cc81d87710e223bdc37d86f902c2144c10d931a8e231e8c7038e550956003a0cfc1a10e22067c1588f030149067e38880a5058a15549bb81a120763bdc43f800f1d5a15d401a8f9d1bb212840cf8c5f067a06f414181f090ff1bec37c8dd90892144c585800f2196363a388c1a1014a0b142aa87111a4a3712388c5551b8a1de47429393019a3d443e587570c2915563888839176d068616280a516520b4c59681a1006200cc5918f8722e6003c5858555120218342ac887f18aa1dc45a3878f28be35e46ef836b152246045d88a8f14e632f435e899311624ad44ed4bb194ca295c54492a723bd21fe1698785090a1ede3b88d7921961464299887e8aab3e1c59480a50ee22404a2f8d790f6e1bf423d90ca83ab429405241a1858a0b4c59480a503aa1f2c2ba8c23001e30dc3c285551bb230bc38d87b504ca496c13591f306c2182c1c690cb071e40c47c481a08aab0b141698c23186e1e140ea8575165215542588bb0986f02940ea857516520b145f486e09847075416282d3165202947bf8d011621075659480a50c1a07542ef8b0b13df2cec00745df889e37620eac2c516523e640ea838f0aaf35b400742d390724042162c0a5058a0b4c2b789ef0aae4ddc6929029214a308c6e485de98470294169856f0aae4ddc85282c5205227bc6928dc50bbf400481d800f15d2116428486491ea24b9c10d4557814a0b4c4f7856f058a18dc8638c23095e16c42dc85df19e242942ab4c238c6e308c36b8c36984718dc1eb8d6519be0ac45748dd893df15bc59490a5090d1f6e36d800e890f1f341588ae923750b4e05282d30f921b6436d800f01aa4ddc5948253161d0b4e169803300620b140528f13094a315429984870fb6) (q (ReplayFast.packedGroup 6 0xa94307845520762d220cfc16d014a1a6c0cf81a105560fc434f833d001603542aa8c0f06c619d485d80351056437c6ff832103d91a7e36d81c520d61c7a19ec69b034205b4052833d0cea00d43d6800f038e1b6438f469b82da029441983e11d42433c58e435f801a00d425887ad1bf506860b6835f0cea19c40cf80a50d2e068400582b301aa00d46a187ad07e637fc8678c0f1056099c0f68723200e12c234bc6db056200d459e87ad185d18260de8e74834305b41af8675014a0684415835b806a0fcc86741a1833e05b41af86710c12025c33a80a5006a1eb41f98b13001e262441186d9089e1c7c20a8f9d037a00541ad81a10c250d6e0668d7f06b63a24687460982da0d7c33a80a5006a16b63d6800f094226221afc19f02da0294298835f0aab02940b68531001215dc06a8b29006a18543d584eb09c22bb4611453187e641921afc0a5067a1b6c0b680350f561dc4480882918aa05841af907508a50d7e19e8035014a1b6c0b687ab18aa3c021adc0cd1afe053405d433d82da0294851800f064e22ec8328034864f1eac255871c833f2e840b6c0a5016e067c36c86db0dae05b4069812f03d107b61ad8dd7268d05b6052819f0dae1b6c36c87c903da05b41ed83272532003c06a83ee82db07b4052819f0dae1b6c36c87c9016e05b4337835f001e16b427a80d50fae3cf43ee416d8a6207b4052819f0dae1b6c36c87c9016e19f45e6800f0a7614fc06a91c10e460fbc0e4833d176e2e5420c903b02d914c670d81ec890b237c3984475961e375a0f6c0a5033e1b3c05b81ed08ea14ec33e84a70b5a34243ee4475814a067c36786d70db61b643e480b706be00cc298853f001e03548e083ef18d62c0a0f6c0a5033e1b5c36d86d9016e197c33081ed09620d7e1af8bed0e221c8a1afc35f006a1c8c007845d84ce303a1afd2dd04d645f20f6c0a5016e067c0f686610dae1b6c36c87c90be21f5c3ee8837001e00d406a8f8f1a8613bc19c835a83d300bc22e419f816e067c069812f06be4ab458980b7033a067c67a812f01a60d7c9568ae3024604b433280a5090a2f94159800f09da14ac0f484490dfa1be473a8e851ec60cf47a8842d0eaa36620f4c5550e42420c22c833d08ea432c324842d020207a405c4485816e067c339819d06be04bc2aa86650062192c2428697091612c4227852b207651c43af878f0c111a5e05b819f090a067409780d306be4ab405285550c961c743c78697001e0acc6078da50eb60dac2958617151e18bc548469789da1164244852a8c5f1f8c66688108c1317245488a8f0fc618bc40844898a261222242cbe903390d7e05b819f025e034c01780a5090a0fbc3e5835e890b00bc01887b5056230ba1afc0b7033e19cc052802f025e034c1f78b0b056606742aa9173006219946ec84a1089e17242958a490c2e40ec77b887f23022a3c53991691659075630484e325d5067e05b80a502ee00d445d8415033e1f2c951419f814a4af405280b702ee22ec01a8415181e0984531819d001e0964227883d033e10cc34f87d6833f0674865862b259e184a0cec0b7014a067c0ce82b11676181c242419d86be2c440ce835f033e02dc0ea80d3025e003c34b83d7179d1a5e0ce8cf5016e067c0ea86730cca02941af800f0c96376424584a115221a5c3f48a848d2f17249c2862f934224c42a5ca5922d216920eac0a50f9a0d7c05b800f04b2298c41b862d089e325c1ab8612833b067c05b80a5033a1f2c30381d5090b1214017812f06d24ab40b487b50e3d121601a821111760da20eacb13033b029495e819f016e02940ce884303aa1f34159800f04b219cc3c384a108e624fc6ec42598cfa2ba453141d5833a067c05b80a503aa096433e8a6311764df4574425983aa06747ce80b701a604bc242800f09da14ac6eb83630556029442187d904b212846844259814a09648414485825a04bc68c42598ce613b449f852b0a26520424441d5833a067c05b80a51bb207540178bcd082a22ec6078ae883ab45cc7ce819f016e192c01a867301a6200409781d5270a267c5d9825908bb2c2c1f7c45d06d109668c0844f151e0964295419d814a3e740cf80b70cca298c45d92d907de10540ce8c0f001e11247228e7487df1e9410a8767181e4ee20cec0a5033e02dc33288bb14c63e7401a8415181e003c224844f04c20fbc0ce8cf50f0a46048b980b70c96121454787f1231a185c1b5861304920334012854b0a31098613282610e3d152e34d86a10fad12164c68b7d270a2a4220ac26704d61c7a1f7c0b718d21a747db41ed8d2e32a20cfc0b7014a05de29d853f0e3905b610d8f90816f067c05280b70dae1b3c36d86d90f8e05b441e8bb7031a05dc052862f001e4ddc59483db18d60fbc00a86b482db029405b86d70db61b643e3816d031b1424007416d833e05dc05280b70db61b643e380310066003c06a9377165218541ff85390a6a1c8c17a87d90d4a1f7205bc0a5033e05b40c6817703da1a9c20a80b688374bec8f84415907a0ac400680a50ee21f643eb816102d217c483a84850f0a1edc20a841b04920d9c8f880cd0a9600923dbc77102c2240490f91f10f6d152e270854a816f1a9c0f682b1001a0024052819f02da0634019803102ee1dc40dc81c502c205a41ff83691af2180405b89bb18961bea05bcc5f0be2) (ReplayFast.packedGroup 6 0x107420f8ad7006a30dc4a7903d001e1b6c480494f8012253c4334c37986e24043e49237139930de2b4903d25e2273654681e5951e47bc4c98bdd03ca1f4a059cc5f015e2d0404e85690c1a2f2c7eb8c370c1e4fa4412884727ae034485280b283cb27343999208816b0a1421681e5049102ce2b48efd0b2a1f3405a8f3701660ad40b2816b03e930de2b4860d1796183ca2a882f1dfe510c689804b0062008c277800d0db2113c3e682b515c2317a617c00d02ca513428586fe983b15a43078fd727ae0324a234bb78ad21834019802f1a424f5a5d8c7ad20ca2e8e41083e9108d2e868c091911766257c547918d1a7a2d449ee4b5b905a51525a0c67503322cee62f8b1f163b1eb40de871f163a1c8a0ccc6750cee0d7c367819908ee308a127d235140902be12780ae95af1b6456b803492af0fcc9f2800e8bbf42bc31886330bfa081c9758846815f15a405785df12ae2c222efc6cf08ee36bc2ef4b098a62120c5e58bb692af02bc33a86771d2e1a5c8cf8a630db21b3c5d8902286af1834594835a864f1b6419340af815e26c44ab8356936314c478283f105561eac9bf803492af14c42b4862912ae2e4a4bac5690d9e36bc37c8fa90f9a42749948b0886af02bc298856906ae18cc30789578c1a2ca4069881f806a0d6e48086db26810d5e057809d06ae15a468f87ab0a620d6c2f5cb410c1d0d6e1f08569015e027468f87ab0a6242bc318838f006a034c9758af70c2a094c11a844f210605046794357813a347c3d58531108e44ec01a40af8cea19dc34b8199015d0bd65438a750ed62a4a167c7330e6a26c20ccc6770cea1b3c7d486fd14c64fb40cc8b1f16aa03760de9114815f037416783e10cea19dc34b85690cee3bf42ca80b5015e01ac58f800f0db211543e682610c260d5c21642cf87c242bc31885fd25d6081c58f40dd813a037431986750cee1a5c2b4859b00d60b3c5d0881f25c90b3e40c8035001e1b6438f81bd18bd063639a89b681bb19d433b8663108e0d6a04ec18d0bd602742b480dd0dae1e8458c871d0e3e1284252816b001e013402985990b2e13244a8912517da048405d40dd859e02740c68bd11c86255c06e87ab165a42c417a882881bb255c0c6809d0ad217ac3eb82cf10622f447218b5b08e2164c57b8ba71676034401a80dd0f5a41945f689750e452cee2f5856917a22d6c2c9847115ee2e9c690881d207a1b6c59d816b023a1c844bac4c90175255e0c6809d0ad217ac3eb882b059e20c45e88e430cea19dc40c8b5b08e2255c00786db167605ac38f49578bd615a45e88b5b0b26165c2fe80dd065a17ac2cb861708b644148c08bd106062e8c35c87c900b201f48038fb7151e47bc4c9895711a6237c5118c1d12ea278a60ecd2f05d20eec90790410de12e8e3e68a6300a613247a44b5b8bd615a42ca85990c62154c05884d8859f06342f5809d0fae20c42b492bd17460b3c2988b5b0f5642c47828fb703912d6e2b48509103b2074238800e903b15a42ca8631001e154c25084ce859f2e8c2b4809d257a06342f587d70cea19dc40e80350b5a0acc06a93111d3216520c6c09d0ad20b3c3388b5b21b612bc256818d174e1b5c8928d5311752e9e84284ef15ee008481c418d813a19c486d84ad095e15a495e8ba303190b3e04e8e43174e0b3c36b87a1174630bc33a8677183a00d48cf92e71caa1bcc3b04c2f8f421b5c8928b2d239e3e0a60ec2cf174602742b48b190f421b5c33a867712a20d7c2cd8129009a4ee25d1c09d049f15a458c88d51bfe0acc127800f163e388a167cba7013a390c2b4815d17461b3c3e68c1d059e11dc6118b2d15ee467c35080570e4200bc4de8fde984719d433b86a0859f15a47d486fd215e0b3c0b2859b009a0ad260ec569013a1b3c3e692bd1f3a0acc00784771fca39d25dbc6d9064e4c0a5d8c6311f1a298a5d1cd0902b904de09b840e974334d401a4395854a47141ca823706cd2e26414812715ee18545a4c44f13112cb63d59046963b1b642584b118db21f32581c3f724392a2e1fb90ce93770ab459d4867843e466a2ead03d25a62754007409d974e02742b488670ce217545458d0d13752a2e43385d520e521fe224848290cf027466988310ad22a2c43f85eb08fa41c443386752142073606a861520560732545ca8b2915093e2b4824e951717ac4ddcfb71be9093e33a87a709d6093c30a86dd15fd03760a680f901fa165a04ece43137617bc47a87dd06822a2c5ad9463013a037423e8ba2951717bc3ee83411c8623d45d18bad0bd626ec66988311c8615a45ba847d10ce41c43188599006246a436890a11552521c4144a798da63ea251ec03512de31fa4ddccd31062390c338867511ea17bc43f8fb710ce2e8a47ac5ef183921fe2f7907290cf15a42f58b7508fa41c43188f950aa6133a379cbcb0de61d9a400c3fb103e049c30a8cef15ed1ede66892648f0f19d45fa475b906619dc7ae46b58f4a23d2353c7a328151a862588a628d3f2d6473a819900461202195c1bf06561a6e80a8d628aab20dc43344559202113c531433d8ed21be48c043218f4a1d9a0f6ca0d1c1e27d20d0c6150c1a03dca1e419f814a05b40cf80310cee0fd4069913b1d42449476c882b0342003436d82b116760d8c1b4856f08aa05a48038ffe8343034c1fa8677005e00c451e83ef0aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c89d861515ee211c22784d125d6432c0a080b1046a10b247fc53100691d3e2b480b50c1a02bc04e8f4b238634849198535185d02d605780b50c1315a423e85ed0b3201ac85090708bbf319c88a81610bbd02ce059874e8bbf1b3c88a8609221902d604e80b5151916069b88d590f1233e465d41a7957202ba05ac6770cea00d404e8aeb0cee19d401a81a7013a02d431986310c2e19c42ef9191199a0aa42c08303066a23fc4be87d312af381454f48ffa3022ecc9fa427f91fe1f320d3c0b50c6619d431885530bfa42bc30b86770ce202bc04e8569199e0024005803512ae33242c98aa318fe25b42bf827f037a004c0fb81f3060605d450681a7151d31fe6689191230232f413f81bd0e4613240fb8a8f13b60c0c63f4cd18112476a667c6770cea00d4666c0b50cea18c42a980af013a3324238800f154631c68528c70999317b46ba857e997b38443e9897d17661fc485945df813a0fcc2ef882299774dc46fc909e995313f427b868c992b2a24508939f13bd29de54486bd14ed320e2508458816b02bc85b80b498ff3b4c5064c6b9a8a202205ac0b5015e02742b48c1d08e2164c0078597098e30be8608aa2983b3d2c0574bb788f23d2a05ac6770cea00d433b867507e602d41528bb7072e08441b0820712552ede04e8569015e0a9423c936f15462d0685287cc816b027405a8aa283ab108c2148f80816b2d041f986770cea19c4057809d1046211c0ea80b509de432c5db40b5908e46042b4802308f23b6c95c800f056603546078d4304ce097c1b584231a8e07c460e89d912da02d260ece11230242cc2ca885d0b761ef44c741d58ad211c425086d90e4a116413381d496832d040578809218e0e6c23c932296831e1433b8675015e2d045a684ef218e2ede7c78211001d2d3623c9320968311c49904b3d87d21ea44134b3b9ace2cbe41083eb108d2c263688fa894df3e6430784b3024a2dea519cc8b120528c64178e3e939b0c7c17d49b19bfe2c7a4cac5e91c4102be057809d151925d64239452929f005405c40af815e15ca43fcbb9004a202412186fa86b30d645a68808903f0aac6a38b5c8e9b0fcc414467b87e620922eac5d514de1cb451845d58e4e1ccc51945d1a1421be2108c2b1006a084459e83608b1f0cd484c457394fa13d63968a368907027455143579006201c9e48d591cc106661238d0a823f348c40340b59c223c5c85940af815e02d4338811f0c52079208fd1250dae15a4572860f024e22ea05ac11f0d9e02bc3388569016a06641ab90af0c6606847d490850b1a16ca1abc6cf0ad21f34306860f246630bc02b93d715d249ba0ccc6cf0ad21f343388daf0566003c23b8974816b047c36780af016a19c404e8d6727aa06641ab86331762211c1f584f50e390d5e6b386cf0ad21f34338860d0c1e2edc0938057103d066605a8198858b19c401984af165a15cc2ea411f815e19c42b482c50f561eb41ab8631006a120c08f86d9214a034457b4483824e04aca438af717360034574411f823e0d5c319809d015e02d42b482c50f5a19c43d58631006a42bc30b8825108e120c2dc85b121fe16ec2c789cd18be0cbc8e844838c66185c2b484ad15ee2e9c06885b3001e16ec6ad87cd054e27321abc11f015e19c42b4860d0c1e2f2c9eb81250bae16ca162c11f015e02d433885691ace312c16284af064e16c424185bb27d2510c30b894f215d0b162b48671189602d404e8035176218cc5db411f815e02d4338809d0ad214c44d88b0903321eac28490a5058a42bc3188633151a0d5c89d83f501a6211c12992e321964bac1478ae9046a16e42d8872100fa047c2dd81a3085a0c0c3e9897b15de0bac4fa43578f562b5c5aa8d02858b183c16280d30d2d06663388531013a15a45978d1f006a18cc1ab40b58ce215a490c8b930ba2049425784ad16aa2e9c59e8d6681671ee43a640af8ad202cc05786290cc62e4c5728f99224a049c2588bed1f7102be05980b50332079405980af033244948e787a10dae15a45728f82816b02cc0578569016a44948e78483224a4fa40f2c7a11042449436b809d215e18cca088bb127fa211a05ac675167502ce2b48b41016602d43148b5b0342183205ac0b501661b3c2b487cd168202bc04e8bb10342183430a8635215e015c67c8fa9006211dc8cf8bd9137a3f7c39041a18d9e240469086f9164a2c1205ac0b30d9e2d0405785690c66478c3068c1d12023482059cb41015e15a40598629172618345e593e920ca20a43d593d727de034462f8629137a138c2a885e90d5d02ce5a080af013a15a451c80b30c2e42bc31886330cf62f2c43f8483238e3e3430a8721001a0684412906527de087c4238a8d18be1e140df80b516be079233dc09d016618cc0578631215e185c51c8b410ad231ac3c787ab0f5a2a3401a899507d6317c3c282850cf6513400686d9089e087c39081bf260a079233dd0850c2a4fbc06890a5137a116438d8b6503ca0cbc33d4995813a2a342b48847104a049c1fc861509b62e84547897d1bde1f4c4ca944112c22d465a88a7298d702cc31990af0c2e027451c8b41015e253a634c829165a31a436c88ba98d320a41fd8b2d04da12c43914c4b80622e2261bc829186e0fdc0df80350a6a1c8a61bc3fb165a2c724a7c829104202742b487851762211c8b283eb0832) (ReplayFast.packedGroup 6 0x1b3c0fe8e551176308c8cf90cf0aea115437c8fa910561f345928ef72521057e33b8671013a057c0bc881d04560fcc2418aa3054a1f3443690a0903b19c452c881d0ce205e40af809d1536092c3258a4914fa13d439789bf032a3c9c53e855b13ea2b3c4bd8c1f0b4e2f9c040807f1c920cd4009814f0811220e0ca8335002622da436c0d5181e2f2442390ba903b2a8c0bcca8d02be05e404e86711536296440cc5df0f5a19dc33a86710c9602745428a0d103229cc0fe8a37163a1ce639c89be90331fb43d686bd0e6a26fc788848b17ce24bca0083f721dd177e04e8a4886bf298450286bd0fda240c1478299160627b20fec6cf222a070c5318b130942448a0bcc7ad07e60a944118483108e2f2406a8b4082bf2a34338835f013a2a6c125864b15462924533916914b22a1451189db14fa249c6f386c312fa25ec4c28b8515de307c9cf894917ce09e4506849700fa0fcc24185df0e1a05e44fa886d00fe057c7248ad303fa20622efc3f3052227d40bcc2ab0bbe1f320afc497170a249c436807f1c922b4c0af817910333a3457d84f90d19177e850845d06010d7e54688190f5a0d7c04e86710cee19d440e91150d9e071c0de81c314c60d0c58985ad0bbe1f3426484c7009a014c05f481d93b6299c8b48a59150a288c5398a0d1bce1af49cf897a90332a341f987ad06be02743388a9b0cee19d432589db0d2e16b460782670e46122c5338a591446152c6538de68867122c391435f813a19c4219835f0ae608aa25dca370976152a38bca370e6629ca1afc7ad0cea19c433b835f163a1c5c367871d233e39d238bc6710cea181e58e8c5e886719dc33a86710c9602741f9843310321eb44b786070b1a1c5a303ca9b13b629245468a230c0e0c4c155830114b21f4c03e92588e2f431455146079536276c5248a8d14464a6c1489185156a29644be897b0ab6307c53e8e15231110ce21985fd8ae62a322c6cb0f0bfa2cfa241c7cb0c0e2d2a219c3f30cea19c4219800b181e12c41338722886719d4338867706be2c741f98823108e003c8528989233e176c62f43bd95f60ef44414421805e00cc89286d7117502b621980ad085d09fe0df90b083cb092430a41a787ea20a206bc01303e502d670987d2816317b483840af83e235f4139409d816a198c0578b930bca02740258e5e813b02c405a8663172602bc66d8b5b0ad218a45728f9901ae00d48c19125016a02bc04e8cdb1545035e01787a901ae003c36f81a6816b027405a80af08fa09fc0f2435b8e6a26fa13fc0b104fe02bc05a847d013a2a8c33a8677006a1ea405785690dae2c644a8804d0b2e131c38e427f813a02bc05a847d04fe079655180b10ad2079489286d715ca460c45d427f813a02bc05a847d016211c455187a1163e31c400740b5816230748578b09183a02c405a809d03ca2a8a10fcba31051035e0178dff01ad02d633a8677016a307401a80b10bf6087c3d489510dae120a10fd0af0c6a1b449ed8e851d561ea4a4c41e795622a9c4ee41a78042007c4b3878d09da49020b7ca8113ae3b4c50440b5936202c60578569016218a433185e50c1a02d4690854d0a6a1abc26b80ab1cbd02d60589317015d02c604e80af034e11f405a80b102de2a8c057847d08f210842b481e70546087c3e641e7813a02bc23e847908422ec42c984710ad20d6c31a858d04fe40ac30192331a422ae41248829165a42c48d384d71dea079c0e4427f8ad2185438b80d1214a09fa38bc5690c2a02bc81e803519f2002459690b123a607221adc60d247248cc69091cd07f620841ad8b5f083a160615482d88843164c2b486330c1e18349088580843f0274a07856917621eac36c871715ee2e9c18081270069069e0d3816f813a2a34057821f08fa0274551881d015e087c23880b1016a02742b48bb102de503c3d5803515ee2e9c8e6905c82df02bc05a8ce1013a20745d8821f153e42bc30b847d0f0a02c48c884710ad2255c21087ab006a2bdc8e680d1104a429400788470f9a06e40b784c90e41108604e80af043e11f454f8617103a02c48c880b519c2255c5d8858d0b2615a4625882910420fec20e84211b792a7e057821f08fa02745518569016a183410f8d21015e42dc1ad481d843e18cc05780b10b263f6210fc0b5015e087c7a590af1f521b542b486d3001e2a7c40e4a79832607c210fc09d043e2a3240ec615049240ac728421f813a087c55142498a6a113c57b421f816a15a453c8615205602bc670809d183a18cc5d880b123221e1431890af0c2e2ae410f881d0016521c2778821281e20a429a884712ae107c20c90b11b82092255cc00d09de513429a90c0903b02d42b480b1183a18d4057800f287a17b440e4a79815e15a453c8a9f809617b42cc4a79983a180c05780b519c202c43199191215e185c04e8569214a47243e68c83104a2f6415a884702ca255c4b6c285077d255e8c08957197923fea18812710511d3e19d8dd2839b138c00740b1816a02c4057847d1e9642bc2b488ff12da07343a7496d8ad202d428480b1015e11f47a590af1b5e29e400748ff8bda02ba3a7c0af08fa42847d444d187ea034c12940b18e9e18cc05a809d01622a8c04e85690a62347c91987ab260102c63a780b5015e15a42f68599090602bc2f686330c6242bc04e85691a3e1eac2a988ff07ea)) (q (ReplayFast.packedGroup 6 0x369c915820921e2497c58987d48973004c51e943e88bf50fc1fb896f06df0a8c9124349951a0fcc6ff801b0066001c111874d04d6303c134d0a114fa13d4397810b137d088e00d8aa283c340ac889410b88ce1d7200dcf5b144602742cf800720ca14c42ef8a9b03c209a400d8a8c806f35ec4e0401b87ee0ee4125810b006e27d432686510ab60c3471d897d12f6261c5c288e715de2194772887710fa22840638a0d0532383c0a8801b10e105461b7840d04460d2200dc877112238ec4be88d1170a006c30c897f08be018c0a88c808867002c36c84430e4909a60f085df0b3e001c83283f704da1eb404e8a9b04d210cc83283f713ee14c450782990f5a09b488a8a750ab60d7c2108a8686bf1fb435e8cb484d3167c54d89f50f5a0c3471d897b183e10cc5f341e18bbe156c2cf800720ca0fdc134826d07721eb44108531013a2a6c53489ed140a0a6418687d312fa25ec57782e900fa07842bb911506be299436b8761211a1fec79641e1800e0782221c575089e40f20f0d065021700bc01990a51175014e3678a62800f001c58f40178fca16f42ad830d10962ad44bf897d12f626145ee8b851766307c4a48d5120123c64366868d00c613dc1c08e40800f19c402980070bbe042c00b8a670b7a2962085c09d014a1b5c3d481e0802f19c452c810b013a192c33a867700a637fc00380a50dae005c79a88331056177c50687e70ab6110c50d89e50c360a64531848b17ce24bc374891b1439110e3f3809d014a02d43d4929513ea26fc92988bd05320c2c3e289928217177c0298007013a029405a80171e6a20ac41986d70f5237fc338864b14ba289c50889f913860a641dd830b0216122c5f3893311c229fa085c09d014a1b5c33b867514c502d636b86b4802f027405286d70cee19d445d40078ce22964003805302160b842ef8dff0ce2027400b822b07d2100c54d824b0c96156c53388190c3602d43e98aa306061b8c4758b1328f2276c5068cd525c2110c4c98929126212e45f340b58c3625f44bd8985015e2e1460f89490fce32745f382790d1e2824366849701692066029800728762a3a085c67114b2177c0298dff0ce2027400b822b000e50ec1f48a9b0f52192c533840304962a3c30d8a0d0fce02bc3e989f515460c0c18486d113b63db448d8da7229624bc4a28be704f21a3434780810a3a04cc1ba842d01b20a0401240af8c3625ec4c28bdd183e25246a88be704f21a34347851d1039005e546867114b2014c36b87a903c2014c36b809d0ce22a6c3d480170fa61ad420a8e110ece18142769122802f177c02986d7013a19c454d86770cea192c4bd8c1f002d001e04e867100a637fc32580af0456042c003469794324f4c5da89ea8d0f37745da89f08b5b2f7455a4565947e285c5268a0113d20dc43f3924f061a2ad414c838312fa25ec4c38bb311ce2bbc60f886504520d2c1a68e0f02ae15945b34007908e406c53e8a4914ce29645118a0d13ea494c5478007061a0a643f3902088bb27e496b88bc8217014c0578cfd00a637fc338809d015e08ac54d87a90cee19d45518777203e2334915820921e2276c0ba8b13161e003c3e688c115760a3c1b58aa7173102d60858d1c815f2a3402986d7013a19c454d87a9015e1ad420a871f016a1d9c0e184ed26ad02be02986d7013a19c454d87a91bfe192c4bd8aef183e288c506854b09163ee448681a324a627d418681ec80a7027402980af014a20cc34340af951a19c452c8671015e027454d80530806092c325845d096e177c2d68a67150a4abc5478a7d15461cbc4df82bf125e251413c8be70d1e1a3424b810b10aa0dd448f8ec8857f156c5c28bb31c2a327478c805b06d60afc89a89da8b5b014c057942a890728343f6940088bb02bc2b941c78e5a29f2057c67114b202bc5464017802e298a057c5df08ba027402987ad0ce22a6c1f484831df60c0c40c80af222a071c0de8e10815f15fc14181bd015d120e2ad80531eb646443d686770cea192c4be897b183e2f9c245872314c6071c35c8903103234ba22eca8d0bbe014c1f484830f5a19dc33a867108ba3bec181869710da16b460782b301aa099c12f90df15c644540578e1090db1eb458e8c5f0d9e1c7c0e38e11054a32b222ec5df013a014c3d6867115360fa433b86750c9625ec60f8be7091637ec43685ad08ba1c8a436ca9b12f6307c5f3848b14c62c743678c5e903b042c1ba42019436281453593cd14560a7c7d68623262907f61b8897d12f62f745d988e7183e35447cd876f0eda21c410089030b4a0a8414f81fc8403226c3e18563191608049d2460792fa25ec5d98ddd0c0e299450589d91e1e2a22303d1910d863254303861b250d181e4e9939f140909563938a4283fb125442441799496291c5218a4d0fca46820afce831371014e33a8671013a057c052819f00a6181c8038a8514e61af45248a0d0fda299c52c85bd144645a43d6864b13b60a4c0bc89bf03fa252c4fa88d31516264c4159091151d05e652c87ad0c963c442458cb480a7027405287ad0cee19d433886cf1caa05e445d871f219e06f40e1882b1cea2c4c8cf84c9098e1f342d6847b00a6015c0268255017603f432447c58ab6237c49888b105ce2f9c35c874683fb0eec4d48cb50f8a122c4708c3f0e4505e604e80a50f5a067c33b86750ce2) (q (ReplayFast.packedGroup 6 0x307c07a855b05ea25f45c2898710ca2bbc4c1895b11a228dc4df888103de0ee47728433034606b438685a905ca004c875833503be276a219c71305ce125478a41ef9546006c00381ef27fd0d1e396872f0f1e1c2c11fca37137e2a8c009882907723d544ed8335117d03d624b80f4843b065489e41ef905214e40f78617161e328c97d845b047d07be5948611214245ac0a8c0cd177104d61488eec81af006c00380d7105e20945fa93fc81af001c04e8a9b0036035c0a88a4914ce29645468a0d150a45a409a821d03de10ca09ac7ed14460b84381943513b60c4c6f38293251204d44be897b1dda2e144688c1f0d7a1b2436582c914e613dc02f89bf109a21bc44a89110c32020c6518525068e16a21a1c2a3068507be87783f903dd08760a886cf1576035c00d8caf0aea003c15186cf038a063c0b9928d043913de55e81bf0842440c5aa4421837e44520f7c1ef00690d0e04689cc853f0a7c89341ef8f0e2e34a1b81ef1f0e061c0078b131f9d07be5c681bf23d649a418e809b1e8e07ba0a8c0d7013a2a6c5248a6714b22a345068a23150a494c4fa91690fda0a6418687d31dda25f44bd89870d921b2c5c288e715de21941748ee500fe2144424889f1116213c8d6815100c621d430c897e81f321f4424807f0a4903d63268be681af001c00d80d71e0a0fc415587ab006a034c87683ee81af001c00d809d01ae0fd421090350d9e206c88680f509ee0d0c00a85f91f02053431c80f91652025c35444f7813a39a47ce442181ae0fd400d8c5301ae0fd410884210afd112e8518ad88843006c003809d006a315419384a505121f1c2e88c1482171f2c158810b001d0a2636d81b90ee107a64f7810b813a3e1c2448ad681af001c41487ab02161f1c21080d70eba4bec58740d78842042c2ba87cb000e20a400d8c5301a607a426883690512058c0b480d70afd10ce1ad8a728843001c41487ab021615d425887cb0f8e006c01a80d303d20da40b487208217001c41487ab0a1210842198daf0d9e3e74085800f08e6176a219c421000e20a43d58509013a006c62980d3214a185457b82490f9a17448414421800e20a43d58825003608446d786cf006a034c0f4860f0c2a13dc22587fb0ffe1bfc11b836484231c5c546401b800e027400d80a50842006c00382110ade0274052802f0f5a067c832826d086600cc5d384438bc616ca108c007013a006c052906504da110c21082108887027405287ad0f8e1c7a108c033013a006c05287ad000e4194136802f033e10cc88a8aed230246441fb83e915ee031422188bb0d72084433a8a490d2e1d16547874513e91a5e51389e50532411450c4675a322457c50892772086401c697421184222812221c02f0f5a41941fb83e918d10afe42388248037006c54642658532099210fca010b962812104ca9b0d2d006e003801b0f52082410f426586e23b1a108ca6b13da299450d8a610ed61d1200dc0070066084400d820914b200bc5d8821f12ea40644b7910f013a084410480071762283400d8a59043e0994019802f12de25d45248a67151e29f44fa8aa31de6276c5c08e7c8413084400382bf0886082455145d180260782221c00708420afe108802f0066001c04e86750ade0afca29882f088650fc1fb896f20d240f426d8d211492299c5068a23150a1fb42e88e3b15460c4c850935b13b5174653e86c307ee00cc017943f12de41a43c7897d12be1d243b485d11545110e0038033042219d43a682bf28a620bc2b7802f141a288c4fa925305320c34567897b15de0ba403e8b7b0b66110c2f084b28887002c221474d8ade02742dd92cb23fa16cc24f8ba6857f19d42b78211005e00cc00390650f5a09b42198ba716f6129c88a871684d31ccc51b421184d20fcc00d802f0066001c52c8d67104a25bc1358847103e0fcc04e801b1bfe09a43a68a590ade001c9bb8531005e00cc5338a49151e4a5454289f5154642847ce89db061238ec4be8bb31e320dac108800f057e13d23a6c0070a6229f2343c30913b509a600385311bfe00cc33a856f0a1209a40038531154519d600d8a5889ef2c3c99442bf893e3b1200dc01b1519088e42781508037001c00d8675013a001c00d8223057e13dc2cf8a9b149229f42ad802f0066087c4b78265151e299c5068a8508be1b0c3e992e10e5e0c0c4ed8b7f137d19d63d4821e8ce31a1c50f44f784462a8a25cc30d0d050fb6554860e857f177c00d8dff0b3e088c04e8a9b154629f43978a8f252a2a144df84b914460afc6b5897d13b61f4c184830307da27d225cc09d000e006c1118dff07e64ddc2ef8aa30b3e2a6c8508a7d0e5e26fc5f78a85151e1f9494a84031096211c4ed8827054a2f040ca826b20ce0d847b191c30df90bd63288eee8447027400d859f153600bc00390650a621eb41f483f704da098c88a84212322088c25c8a691496283c5438a75152627dc17a855b0d7a186c82644b98fa60c0c6348dad155d0d261868aac844746444be897b1766424453b93f682f329345008a1713d20dc41868ab5053205e44be86d71195006e00d822323c6288a00dc4030b3e006c04e8a9b005e00cc00383490456088c1048a7d141a117c56787d309ea1cbc4fa8303097226fa22fca850fda29f4361802f006602744be897b2802117ca114209805e00cc3d486d10eee) (ReplayFast.packedGroup 6 0x1c3d08f58835f1cfc55141ad8ab61f4c4be897b130e2e145d988e715de307c432845d01ea0bd414c83bb1a723b9417481af035a2b4c03f889d04462e7a25cca41149a159450089e9142e493c3f3837109711cfe29280170036001c89287a1165e00d2386c1690391149600b85250e1a1b443bb8dca8e1b1c345514713a0964572386c0170a4a1e9c0ef84eb0d531b5c34bd4110ece2dc438f45258a4a2962343c1752631149600b800703be027454d801b0a4a338c34186870da21ddc80f88cd283e2aec37c817508e61a5c397800f031226fa34bca1f14124ec44eb8b370fa51a1e00b8525000e006c5518683a2164492292c01703be027454d852523c61b443bb901f119a1be46978aa702ea116c3e9897d170a23445248ca30c2e23041b582c713b5149600b8f2b03be005c00d852515461b44a2e4525802e177c00385252876006c0ef83fb1d22174427391cf077227d4a1d8a230dae0c3477d897b15de1c7c0d18f551c1e0b9c4e4828f1bf247d42bb892328be202489582dc8ba345c449186148a4b001c41443bd87e2043c7bf803483bf077c00b8007077a14263d38d1e877b0ef41fa83d7803600d21dec1df0f22005a0efc007002e0ef40ef90350da2206c1eb8b42877b001c00b81df10521b443bb908b0ec24e0446041df800e005c00d8aa3224a1e8436b83f5104200d42758b232822256206bc6f90342319c7d48ef7031e465200bca8d002e027406b8a9b0036001c1de81df07ce20a43d9853914b2142453e8aa30a4a1f4c18184f50e5e17444df82fb1fa62c4c8424525813a28348c88a490ab625f44bd8b8517662a3c2928a65254e46f48f78eeb06d60c6c151900a8a4b4644361929528460c6c6554509802e077c1de800707ce20a406b93770a12006c3d98aa3214229f427a872f1f8206dc4df4509864a3ff20efca59077a149406b809d03bd0dee7b681d083bf464454d8a49141a156c5478a7d13ea2a8c94a8a67150a1b0c14c850906f6410c73c876903be4d72292ca59013a2a6c06b8017077a292400d8a8f14ce0f84284838d054a0d84551879d031e065c10d43c38e5e26ca1dec01701ae006c00385df0a4a0f0c1f38c5b281e1eac1de919114b2299c506868305430a844ed468385262adc18a869709ee26fa1dec3bd00690f0e29285df000e027406b8a9b0786464434189f514b24a548b48a67150a283414c86970d9e0dec1878687137d0dee14c87d31dda25f44bd86c90d962ecc5778c1f1e321fc41bd82f506f21db40fe4697950a460453986bd20891a1e559858f178206843e58b250a2a3aea341ca670c3647bc4c98bdd0bb61f4a303c9eb061227421e1c5250bbe001c00b809d01ae2a6c00d8d1f0f56181c1c682a5078600d2303ca5914ce142654285090bb71a1c4fa45098fca186c2ad87d312fe25f45d989db0fe227d41488eb300c21db43b78eed10ea1b2471a43ed8d7a04d61848134877b0f9c15580d307860fbc0e28d468403068c88a41fd90ea21c442880f900fe1cfa00bca8d14b214942848007077a07f400b809d01ae2a6c00d82010fa60c0c2ed8607054600c40038aa31eda2c4c67b90a107da02240e543ed813a0fb40ca903b212a49a233ac9bf00d25112303c7d30ab64ec43038a1b144227f44e586c325c1181e3e9831313b50a861a18034840307f42ad85250a12001c1de80d7002e027454d897d130625ec3038bb312b6307c1518ddd2122080401882a10c2e186c1f6872f136d0a865d9928484032ecc2ad91910036001c04e8675254e186c93b8e150d8600d415083f9040220a424a878f1e661c4a33ac09d176642448c8801b000e4f3448d87c70da61b5457b800f01a200d2292c0d7151d0fb6151831d213251143e383ec877b035c292801684ff1b6c4a6425590520fe413f8289186e465a0fec0d70a12464400b809d1536290451f8a4d148e285c5008525148a459c34b861f0c4209540fe8313062e273c4d982a30ce907f61b887d3131e07f43b783bd0d051a5e42588bd139e264c1518bdd0fa61c9c18b8a43136619d60ca858f23c2194603490a08a4b006c00388470a49193604490a48a4b2fd488588248a13005c06b800707e20afa0efc45b032a1c0200bc1df013a2a6c06b80168787034c1fa8362802f29245338a5914462a144fa8a7d151e4a5436187e5159e0c3400b8eed12fa260c4bd864d0ca20a7414d8b851766256c57791bd1f5a1fc41c08b9f0eda21d40d783c30f2610ca0efc09d01ae077c10491911492299c5118a8513ea2a3c94a8a0d07760c341b88683002d07be144934083bf035c42380071042006c89d8c5281af035ca158a8d1446296406b81df14fa02740038a6703de2834284872f154614944df450993b6508c4bd8de683df077c06b8a6714fa027400d8a4915360fc428489db1bce25f45c2872f09ea07bc4df45dba2164ffa292d1f7286e47dc18e85248ba31f2415682af1f8114960ca8f6b032a36a493443478f9a0d1c30a450987323dcc1b78fc302d2125e11b821a83bf077c546434781aa42820d3c7b3034e00d20efca8514b2035c0ef89f50bbe29f456686c3047f027477d848312f9077e4fa8acd000e035c53e86c3013a2a6c2ef8a671df625f44bd8b8515de1cbc3968a23146e26fc551834703de40d40ef881b035e08fa0efc01b14fa1cb43978efb12f6)))) (q (q (ReplayFast.packedGroup 6 0x27400b819f014a006c054883300b207a401a40a9802e0274052801b000e2fd401a4059815200dc00b809d014a006c003881b00b2315401a87c7205240bc5a34059813a005c0cf801b015220cc1fd80a500b21f1c2ba8577006a2a0c0074059813a005c052801b006e001c8148ad7205e067c054883307f6206c0858c9b02ce00d45ec8541001e138430186490202016417b872282cf1e1404e819f0c1e18345548035001e13840658025035a059c1d78198835b02740cf82550149066614588668217027400b819f006e029400d800720522b5c054883307f612c429a8bd9207a42141968017013a029417e8719157502a600b809d014a006c0038c53105100de04e8017014a001c4158aed104a2fd43d0810b024e00dc3678ed727761aac7b18df6806f042c054809d002e02940038aed0f4220ac5fa8825033215d401b86372426154c847809d002e02940cc85770aea003c0548fa68333001c00b882b104a042c1fc875b013a029457687a117ea067c0b7c01b18662002085c09d002e0294003882b17ea0f5a054c09d002e001c4158825014a2bb43d08b5503be049c0f28bf50aea38e425840379006201c0cc9170802f2a3400b8007006e02a40859089281e001c00b856f035a16c42f08007002e00dc08590891042060410481ad210e13a42b785b116f605bc6b3841f083a029c045800f175a06240fc4209802e001c0d6810b02de00dc8448e54835b005c01b84a3095e15ca0b7caa3006e005c0858007211205bc5bd808b214a1c720b7c03702de005a085c0a9006e001c2848209002e15bc01b800702160f8476287410ae5042e00b8007035a02a401b82bf0ade001c2298daf09d2042a0d6c0a9006e02741ae81ad154508260548037000e14f468f41ad813a005c2b780a9000e40a401b803100361d0425787ab15ae0f84860810b8036001c04e800f165240ec10d930d08ea3e42054c007002e00dc08580a9035a15bc45580310036082462e8679261d08260038017006e042c05481ad23c607a42b7809d094614d4254860d146a2eb20f4c0310ade0b120d6c56f1e0a0aac29c83468153042c8f18037002e001c0548181a11246a46b340a9821600dc00b80070ade06b42d885e1002e001c2b78037021606b42d88b7b003636bc0c091e3014e02a4045800f09d2114c9458bac835b15bc29e853508a6359a0c0c4af0f5639520b7c4af1545042e5518037002e006c3a084af0f562dec085867905ee4442085c017000e00dc3c3882f00362cb42b784af0b622dec018808b0bc2042c0f44037830205bc01b80070036005c01a82091e1215bc04e808f035a2dec537941d096508265518181806e001c00d8017006a05bc3d08b3a82df001c00d8017006e06042b78035013a05bc0d6941e82df05bc55141ad811e3b820b7c0070036005c01b81810ade00d404e91250f421b5ca1286830772473c1f5812b20c22dec2d98617161e18dc3ff87fb094e16ec24091f527ce2a9c3e9897d130e2e1446888e710ca29245068a23146e276c539896504e900de003801b002e00d40ef8d670f66005c5fb8017003600d401b82090d9e05bc0038017003615bc01a81df035a177c256912313b628345338a8f1de627d2104c017003600d438b84a7006d077e2b7812b024e07945bd41ad8036005c01a8d670f6606b40d7d0ff158e2dec6ad906915d106b600d80171ace001c3d98825105e05bc3a6856f006a06b45d38af716f60314068871515d206bc55387d312fa239c5118a0d13b62a143f69253235906be1538d64835b006c00b8d670f6600d42568036830315bc993877f041e0e6c7c88af922f6155a0b7c0070036005c01a80d30ade18541248037811e2e6a00bc09d002e077c0b7822b0f421b5c01b84eb0d2d00de00b81df000e02740b7822b224a473c1dc87a10dae283c52d8a4b14d22a6c00d80350d060824095812113ee289414c81811526232c30d88dd117a1c7c38e8993034612c44948d39193a0c0c185805b006d060636b82090d06449401a81270242473c1dc87a1141e027452585d109b6139c0d681af030227720d7d1f51bf2248ca1c8ae700e604120c0c9f70532289436b8a5b0ab62ac41b69289035e2c6c0c041ada8ba29d20c0c36d11a20b1c1648b850dae387c4a589c1035a06040bd8a9d0c2e21c491d88491d6206e46218446835f0a6446e8c40835b2e144688c250b0505be00b80070a4a06b43d3810f104205bc1f3884682df2964003801703be14940d681af0f4e006c410810f083e107411183b909d6027454d8a8f08ba1b44a088dcb0ece1da47a18b7120f207c47b68e110fa605bc37e897d12f6116c5c28bb315de093c80492f488bb2a8c111c01703be06b427587a70d5106be8d4810e835b027429281df002e006c00381ad0d0606bc1f38a5914922a3c53380350686186c2ad8a9b23de264c4948b31064a02340a080bd1c4e35ec2fc41af800e006c0d6852522160afa0d6c09d002e077c29281af035a2a3c003801b0412292453e8a67141a27d43688ef30e5e276c27a89bf178206541978e850dfa3db48d292a484134ff489241ad802e06bc368809d0a4a077c39e8a9b000e082425c82230ce20afc8e7845d14ce28343f381ad13ca246c4be8ace835b02740d68303154e3db49ab445d94d6289c50889f9061a06b2111c0170a4a) (q (ReplayFast.packedGroup 6 0x429406981fd05562fec67a836907de0dac20d81690d563ff48c08303131e1f9454241fd815200dc01a8a85000e0fd43f7866326ee4294414878f041207f44fa4209800e20d451141fd8fca001c55a897d1766257c0fe861723e231f426882a513b507f606980070cc64a8435584db16a106be2ee91fe815302a454780070cc607f47a281af006e00d40038663104a18b4773853922ba0d5464b41fd835e00dc0e6c787006906be0038663104a18b40939171168a4d920d6c36d1cda513a0ccc4af008d035e00386631dce09c44124037800e198c01b819902de035c546419987ee20920b7d1e70cd1035e01b80070cc605e404e816f01ae0fa441241798f5a20820b7c037000e198c33d4037806e2a3202cc56f000e198c30781e50d4a16c201bc037000e3c7c01b8007105a20d402c9191151e059e2b78007141a288c4fa8299061a059c46e897d19122ad403e85bb17c1059e50692531766239c0038663141a288c13289f482431b3c8914059800e198c298803714fa2a8c27a856f000e198c2ee8d0c808f15bc003866325fd00de04e8007106a00dc02c80470242059c44689dc82cf001c331809d149229645068a2313b6170422f8c508243001c331943f04de0fdc1b74047800e198c02c943f04de09ac1fb8037105a20d41558b5d1ffa0c041b4836f06d60c0c03e80c5019a0edc1108a8d151e296404e8a490b82156c77d88d912fa261c4ed8a7d008e12545428bb30fca385478c8fab052a3a9a02cca8d006e0274003883500b2035e52c8a4914fa27d42e08a85159e25f4361848280b329644fa809d000e20d44168037149201643318aa307e64ddc85080d701522a142e08aa70fa625f453e855b14e2385206bcf9d1626063c92d40a9800e20b4547405987e6001c33188288053156c2e08eed0d8a1b1c0fe8029078900de04e8007105a20d433185310f5a41948c8943f077209b488a9181006e292c5438a5b13ee283c5498a2514ea156c14c8f9b0d7a3a7201bc03700a729242e08a58806f05e452c855b13ea46048c88a8f006e0a645064037a80a46344c7899328820c3445886bd1439006e0a08434802f19dc6994007813a001c00d8017014a067c02991250f42208441980591caa02a4341903f006e15bc22140a9813a0294252816e806f027400b80a500a61b5c3d080590e3e001c4108833006e067c00d8167039205a40b0876118ce1da422d80a9142e286450d8a2713fa40246018a2a8153005c02c809d014a014c3d08e55033e001c89291cf015212c4803801700b2027405280530f4239540cf8007224a473c05484b10dae1c7c00d81670392058463384c70fba0c0c22d81690ec23a143b48fdf163243742ff8559104220cc1fd81211d22068c1dc8037075e041402d8a8f01ae066492a927723b2299c3f38ff10fee273a0ccc5891491059e04e8017014a014c3d080591caa067c0039125239e02a44ff84b081af24944948aef13263c6c0d64059802e001c04e80a500a61e8441088330dae449401b819f0036034474880590ade183c06b871e80b3027400b819f0036001c0528053224a1e844108833006e03441fd91cf0dae016438f80d727a206e40cf81cc81af40ec6928b710ec1034636b91250d060fe42758dc927e61a9a02cc09d002e001c05280530f42067c89291cf0dae02a47c14053800e005c04e80a5006e067c02c86cf0342014c2b787cd0c1a1854068946880a7005c0b388c5013a00dc957809d002e029401b800700b2059c00d80a900a603443678b130eb6067c06b87690df605d40c78a2323222a3c4fa928713b64bcc4c940d7800e005c04e80a5003601640b380a900a61d6c511809d002e029401b800700b2059c00d80a900a603443e58b130332053c3ad86e3033e46443818a49151e1fc44c989991252234c46f886501ae401c69789f524a6276c4d481b11ea9035e3678a051406278c804845b18ce035c0ba90031391066636781b90312435c37d81730a2a08ec3c540538d9e31545aa805282cf0164003801702ce05be04e80a50d9e0c9c3b880a916b22aeca2f4167813a005c0528059003600d406885750aee1b82068c09d002e029401b805903421b3c003860d0c2a40ec77b80c911ca0092054c09d033e02943c388331659016604e8017014a001c02c80d10ade077c05481af013a005c052800700b203442b780a9006e1e3c4fa875b0062067c5068a2302ce0eec14c80c515ee079430a8d0716f6136c03e8ba10e4223740d182ee81a3005c0688e39013a005c05280590062066404e8017033e016400380d1104a1d6c018882107f205ba068c017013a00dc06880590eb6067c4ff81cd951e29cc8039476835b278c7aa89c881a3005c02c8031013a029406881998aea15dc085c9bd18bd0346085881b035a027401b80072052005c02c875b0062067c052801b0412034457b86d90e4206fc62f40d18f0a049406880c9177e356c85283af001e11640e6802503322b841954209802e016404e80a5000e1c6c0f28125280e0bfa0b3c167144506b604e8017006e042c3c789f5103601643ad8031033e02940038a0d1446059c06281e50c2a183c26d8ba111ba2bdc271845705320eec324872101fa068c098807d05dd059e8c087448217005c02c8031013a029400380a90f8e15d47c140a9806202745c480a480b3) (ReplayFast.packedGroup 6 0x185431591f10aea12047d4402980522a3201bc195154500a601b80070cc6016480e803700b200a40038663167a0602014c03700b2034401480a881a3406c00b4029800e198c68880d101ae02745248a2314b229f450689f524a617043f38299061a00a456740a9806e01640548a8e81b7065c37d40d7800e198c2b7866902de00d4095812717c22dec30a85d91f15034676f80a9800e198c06b8825006a001c3168ee71e7e45c202cc037000e027441a882d00b200c401984eb0152043c1fd814f141a2a3c5248a2314b2170406880db13262f7477d8313062e2a8c11189da81a32a3c0548a0d06e21f9c003866300661e9c0688dc908421da493c89be829f001c331856f2851036e7cd88bd0ed2185c6e587c715c902a627587a7000e198c5a98b13209218549c48afe80b30274003882d106a00dc331805901b6053c0b380a914b228345478a4914fa288c88585c10fce0dc401a81af131e06b43b4829313b6066455141af86260d0c4ed41ad86e21f9c2e08efb131e3bb44be87690d761b143638bb311a229cc45e81990c46276c1638231035902a6003866302ce053c66580a883331b44a3c85750aee505437d41678f5250fa0a7d12507ee1a0a06dc0070cc637fc1de4059813a001c4168835006e3b7c02c8a0d151e292453e89f51446494c3f38299061a059c52c8efb005325f44bd83831766239c5778c1f117a08a431180288153001c3318be116f617643528f990965016601b8007106a20b404e8edf0cc644943d086d7077228345478a4913ea288c3f38299061a059c4658a5912fa3bea01bc0371519011e08480da806f001c331804700b2053c01b9089104100de5428a59000e198c054942f13ea00dc0238059029e02a43c38a7d0bbe001c331942f035e0c0c18489db033207349ae4199800e198c0cc8820839b47c4551828506f629e20d7c6c3000e198ca17823e815301640038663008e053c3c380a90fde464404e882114fa1b0c0cc861723e24a144c9892917ba069c1818a490ab617042c1858511622a8c22d805b057651b44ed41a79df629220ccc5330a7200c4003866322ba5034359414f808e00dc0038663029e19a40ef8034829f2a140a78198802f005c01a4199800e00dc51181818cda00d20a7ca59006e02a404e804700b2177c0038663104a0ee488585c113ea1fbc8c88ab512fa28345d988e728020dc414c81ef1f3501660238007227601640d7866880b32a1402c8047000e198c7cf8a2280b300dc054809d008e01640038663029e44ec33f880d006a146c5248a5913ea170455a897d130625ec4ad8aef183e2ecc52c916914fa27d42e08e150d860c340cc8f15092a099446c894101020b8c42a8793030106663f28fad0332263c3f883810c4621d20ccc76d0ede21d20c0c5c10ab63c54219849505ca23620a7c3f11049016689d81cc808f2a140a78037008e016400388350cc6066447f80351e3e06020ccc059000e20d40f48035024a3c72023c007106a288c0a78007006e15bc02c80d3006a035402385352506185c254800f0946066405487e5013a292451b85cd1546212c4ce89da829f2a1452c8007106a288c054814f006e069c189830d062e276c4fa89bf03fa2a8c111c2a3137e19d412441fda1de13dc0df910b21621c5a0d3c007013a29242e08a0d06e245a43f79191106a19fc4068efb131e25f44bd91810eda1dbc5d988d1183e22f47d6861710e224ec0fe822b0a3609940d38a7d0d86385424a829e834f001c04e8a49141a20d43d581a70842276c11189be84570dc404e91691492001c331910b10521ecc27b89bf0542088e149939f0592017c80741fd91ce28344fa848324a60a640f7c7430695069e01880070cc61b3c5968cf705462aec589818f13aa1c4a0a7ca85045629640038835144607bc00380a90fde198c0a7830306260c3418b89db13ea26fc1f88db526ee2c4c0078aa30da63e720a7c1ef000e29f4361809d0cfe02a441a81a70a3629242ad87e5006200dc331880d0fa63bb44be897b051e2e145d9895f183e3eb40fe91c12682093c0a7822313ea188c78287270f1e09543b7887510e2242c49d8265092212547d242658a96236408c865c84ab263c0e7836b03f62d720fec6170c5607f48f8424f800e29f4361809d0cfe02a428d8a490fca3bb414889db0fa625f45d98fad051e156c0188037101a47049a082230c462a8c850818f049e335c4c7424f8fa625ec60f897d170a0a3c2ad836b07020b7443a887100b63c5449d8587092a21ec82f865c8447088c5514249a142163a0f7c1ef0457296404e945683df2a1452c80a9034e177c00386630f563c1441a855b03de185c31591f103fa0826511830d13e907f63f287ef0fa625fc4be805b17661fc478c8a2323020dfc98989da83df001c33181a70f563c1441a81fd155e00dc01891c103dd07f601b81a7006247049a086db029e02a42ef855b0fca1eac003866310520ee4782851b106a19fc40687d312fa25ec5c28bb315de307c4fa8a2303fa0e0c040807f0412443451b8463261621d443888511276197446b42238fa625f45d987e5109625fc78c89db00b60dac7d042098fde46048c68a730fe22b741c0862310ea223c428806308c2161a0fec8d90e8e0bb20d3c007006e198c0d3809d00a600dc05480350fde001c33183f526ee))) (q (ReplayFast.packedGroup 6 0x75421591571d71088e0288013067602fc0348aa303fb2f8c85081df8546163a0c0c0131c1201443a7814100260cec05f806918b2021c0da8ecd00260cec028874f028206d462c818103bd06d60c381b50069077e009833b00a202fc0eec069001d060604385710b6902b624f849d010f001c33e403783020144009833b017e01a4043800f0e9e050424e80350506128401b8bed19f60774551403780a21d3c009833b017e01a4043800f0282127401a828309420e8c0568839006e004c19d8051017e01a4043800f0e9e050424e803505060efa0c0c0130676014405f80690146021c0078181039300940d6c19112d9060623784d481470cec0398097828a36f2043c187054e0e8c89e4051812e014419d8013010e02345f180a2812f021c028833b0026025c0e680a397062a8a04bc08700a20cec009807700d201cc04c81810092028c26a849d093e00d404b82831c95060600681871eda313401a81810946405a051c04908de2d7c01282850391021e028833b002644b41148087006a12940d684d709aa01dc03480490a6611cc53d8bfd17e2025a043c33b002644b40288087025605040078dbd094201cc26b84d50a1a027e5af93fb0049014619d801303be44b4028803103fa088c5af405180260cec0ef8229000e027c05185e10be617dc01a84a500a22d7c11582df03c61c843e491d284572d7c63c80970552315c41f843680a3077c009805103dd08a60de8c4e8447021c00790a5094215d489741fd813e077c19d8013225a028c16f81af006a021c095800f214a10b425081e30e4107be25280558a92134a028c09f03be07a419d8013225a17b42378513001e015402883b10c2507a68f4847b1565077e009833b013e07340e8c5f715450736a228be2839306bc0fb842d05ee07420d7c033005e0a0c0fb8bed085906b619d80131b7a135c26a81450a1a06665af9119004906060078097030e06dc0fa41798016025a0b5c087028235ea0a7c5b3011e00d2085c2a505b23dbc03c906e81af237c07340d182d61f2c3e487710e3e1e943a9852b00690276a0d90f081372a3c2b4801728aa18cc4cd860d013a043c8158a6701a216ec2e785c524ca09dc51b8a591a4214d404d40d194e60344551873319c228da068ca73000e2a4454287e928aa18cc4cd85690c1a027408789f5229e1ccc51b80d70fa625ec5be80d0813716dc04d84d6813b001c42287170c66001c2f2931704ee348428384710b2603cc02580310066431c9018359097d005e546809d002e2a3c4fa8c6514ce053c52485cb021625ec3e9830306120c3c4ed89bf1eda06540bc840914fa004c27a410b98ca299c0038a91150a1fa44fa864b16fa307c9238d6f2586204440a8d9507261e543cb83b910aa220448981990a96042c0c086c90931066636780070ce619bc01a8d650b1a2c2c8a284ad25ce05441b24181983e45a452c810b0b4e235c3658e7e829f005c04e8a8f18ca299c0038a91150a1fa44fa864b0c66053c4ed8309030226845ee87d30b76173c0778a36830331940039247258620541c991450d9e0ee45dc80cd06ca0d8c15884151b3d05e636783a3156635ac89a846721323a5c3e5812882df2aac533414f8c6615a41d1814f10121b4c37a899d1986003a0a7c6330ad20e8c5e2880908fe11dc74b8e990dee2ee48df800f0a560334153904a813b2a34547814f013a2a8a0b3c5cf146d053e00b80070cbe18b441d8c0d021e2a4454289f514e6292452c89db0fd20fb2087c83b0c5a3a4a04ec0170c96001c04e8a91150a27d45398a6714921fa42e587350e6626fc51b810f0ce619bc2538035050606f4788878f102226845ee87d3060636b2087ca73150a1af40038a910fd229243258bcd22d229644f98a0d072604d44ed82a5065e369442d867d071206440c38f91161e24ac22585151821042e60f916914b2169c17188ae813b005c2b4863314e61ccc51b809d0ad218cc4fa8a730e6628dc06b800715222a143f48a670c96296406885c516f1035e1848f7b13b503463198007248e20548a283b90c662d343c4934b1e9611c4585409d8ce6129c2e98b6b0a3e31cc13b8471245901666a787bb05e900a61ea93ac802f2a3402c80170c96001c5488a7d151e288c4fa89c5061a26845ee8acf09ea16ec0778a490b8200a202ccaa3002f192c00380170d9e2a445468a85151e288c4fa87e9013a309c1868059149100a671d8028815328642e08a16813b001c2b491310c66211434e869922da11fc74c80cd10fd005e3258007002e2a445468a851492288c4fa87e9184e0c3402cc9a117ba38ec77d802994ce197c52c4017802e2a3c003916d00521a7442240298c660d5a00bc5690c96001c00b86290cc219945488a8d150a2a3c51189f514e60c343f48c2713422f743e987330b7628dc72f85951d3242dc2388479218e2a6440482452572003a00bc569000e21145468a8f144627d418686332792047c40389db06d64f82003c0a90052001c3318831013a02943c38179002e0162054cd3b0051016604e8029014a001c41887870cc605e40cf94210aaa3b647488059000e00a404e8831014a1e1c69580a90aea15dc3eb85f1021502a6003809d0052067c33180a528423b6441881791d2220843c38af703ca003436c87210392327c40040598fae1b3c0d086ab0be2) (q (ReplayFast.packedGroup 6 0x435a228c6d9095a112e2d8866705ef16d417b85b0888718fc87344378d9e0f7a0cdc24503350f7e0bb8a62837b049401b81ad03322d7c7b1838d0a1606f4a4a86d7252209d43e641bd824a06b4742803704210666197819900d206f400782a721a506f61ef819908a206f41688b18880304b47c041bd87be12ac2278451024a06b4742832f037a1e9438d803503e20a14a38852a837b1b5c38f83df089e00340de8fe7054a11121efc6d70e3a06640858037024a06b474289150ea61b5c19783df05ae1f2c0e691f487bf01a40c382d112d507ae1ef836083330cbc09281ad0332142c742909328e20cbc16c82a5252106b6010801f074201cc89a878c824b0cbc1d1844b035a1df4573877f028a01cc98f82df2806466415282a9001e10dc41787fb020a049421690b9024e10042768320824b0a0c0f581e3024a02e221bc43708620a0c0f58eb503c506b6197844b006e51f41d1810b088620bc41d8453226a0b64a0189150f960aa40d64453806e51f40398bb9042106b622b85c90f9a0a3c152845309161c5c0d6445795d2114e38e94331bb110ee574872508762fb2225c7c90db21b6c0ee8c568887112c122819508861e22225c3a3065e0b7c0398c0d0a2e009414281f9015610da223c71f0ee21ed2221c517181910ee0978d2883c71b5c01a84551d3504f6367909882170cbc085813d074639ca09ec10b027a145428b936f1566078c0dc81870db605cc3c287550e3d07a637290ee83c7003c085856b162104f61978e0316be07a2085c10b05520a9c007832f08762acc6ac81e30a2e04f221dc32f08ee14546ac81e380ee066209ec7cb1fad042e03b86d703c61ad4085909b0279078e3e5856d0ad642ac925413d865e424c8f4878c82170cbc84986d70eee2b9c717877d1a96315c16f940302161f2c154800f1e86166c23884490de61c843d181e312de04f40828127085910d606486128867040405c442b829617cc3a74287846a0a1a214cb791bb51096501829913d5107e2f288a2883b287c39789ae88372df45778ddb0b462222204c07707f717a41b743f9a15e3dea1fbc84d1c2e10ec2c343f596e21d9a1f9c0131a0a024465b812320490fc621082dd037e2af45ab812b05fa0fbe2568bd884b31834295869d04b10fb685793c484bb204412e881487d7171434743e99e5e2ee4321839d100d0f86368877710061be42898df687af00cc1ff43c58b2a165c28a8a98877f0e6419c8f61033d0ef67048c2a8777395c2288720876f0ea440243b18ede0e146c343898c460e0e3b68d1486f70c4c07343719d3e304a02ec3c7060a0a4402e436f8c7a165a1b2c78f0e450d7e2f2863d11450d7600f820f21190d662b086c912050d5e2f481b2868f18ec6b84343861a38ea195ca4f0c362a5a193c2a321310bde2d7812d14c50bbe3678e5505cb420439042dd957a12b40df86cf0ee21084834800f055a356c8338cca858f0a8c98f42c58ad611dc2cd8f630dfd0afe327800713f50a862f38e5e853f001c514429596921f6c4808f8285171f1c2ba8b13038a395a13ac7c70aea15dc00781b91cad09be96b89f884cb193c5fc8b6f17cd09564f28f7513f1093e1b38361024e3c2a124cedd25fa48c211fcc27078e12144d0422ba18e2c2c1b142239abe48c440941fda566288c4ed873113e907be15889a483d348dc01241e1832e00920eac1611cad0746365890280bb0dfc02e41b59cf601dc3ff8df908f21672051c90109dd0146096808680072154489855b1d5e169468e80030931013e009833b045201442f685f3009d0146a048034809f004c19d8229006a049c097804f0f8e1b6436b8af6809f00dc0518013067608a401a812b028202e4093812f009e014408084a103c21842027c07b009e3ed20d6ca4b14ea296c9388a0f150e156c1af40a38d9e028c1f588ba814751440b58013067608a4051818187be00d2028c03500a2003a0b5c6cf17fa2af41f28b568147004c051833b045210040a0812b025e049c05c800f00ce009423d86cf1c9e2c1428b86108147128423984d280ab00945dc8b0680a30cec033816a806f00dc2f68055036a06b4012805101462e34009833b045217cc0c082a900d205ac01a81e91af6152425281ef03c214540e881f703aa0dac1c6841708522dc40fe87630a8246443258823151e2a448c68c2d248d07f60ea838d06d6004c051833b04520604034816b006a07a402a8051171a1e3c3d587a3152245cc547918d131a2df49b341d586760604034858083a3109416c4181836a06b401280a30676004c89681d10302128400741d188de003a0c0c0a30676004c896800f006e004c05185ed0be62acc0f086d90aea320a02ac1b5035a0094051833b002644b4114818100aa01a400784a108de134a0e6c7c90f9611620e4c82f07d610c202ac3a300a20cec0098c571af6500c154814100aa003a0c0c3a30a1e1444404405588de00d424e805481470cec00980a300d207f40c040a3806e17dc19d8013014506d6028833b00e605146bd418183a200da051c1cd154500de028801318b2072461580510e9e004c19d80bf00d231640518077006e06040e48141036a075400784a108a2113c306902d18f5075676685b6839306040288c4903aa028c00984a509ae15240e441d5806601443a781410676004c1118c091bd2) (ReplayFast.packedGroup 6 0x5360bf89f5065a0aac6b98015029a0224852856919e9053617d80c1017e502403a814c82ff001c524819d151e288c7f289bf212e05fc1b581d98bde015c319827700ea23da0bfc291062205fc6638beb119e2bbc0ec8f54833b288c7f28171000e2a4415b91ab0fde210c0bbc5ef000e2a442b48e5f00b601ac02e90a519ea27d2088c11108ca28dc2bc82b7000e2a444ff81768223059452c855b0af2288c15b8171000e2a442c1858701d6017c0ce8a8f106e299c8a78e1f02da28348d587eb052650d41e08bbd13fe09944d0899f146e12344988af31162239c6ab8853069a044419b8898833b15e415b8171000e2a443f788430bea05b47db91aa82ef05b48d541719c66001c0b28cb302e229cc0f9830306820ce454889f5212e288c4ed8291137e05fc0bb819d151d07ce0038a9103e62a3c7ee80570b9e3d7c8d541f382ca27d4659817114e61cec52487df146e11945118007152229643f085f514ce3fdc58b9008839b38cc0b8c7d71fba1b3c71c85ef18660bbc73384d082cb001c0b2408b811642920b2cc1b0b4630640b289f513b6288c182909705222a441a089bf02e21b5c3678a7302fe05dc02b8a8e82e30d042b785e302e106762e791aa82ef039c1bf8db282e32a448d5819d0906481425682f682cb0cb404881650f9631145644165865a178c6828ac1095e048409781650f9213c2090c7b1024105962f18ac1095e341409784f116ae0ab4157843a82432ba42d78d5a814701dc751406993da0afc4f5405782ca2e540b28057161e08fc0528121075201a43e48e19214901a602b8b0f02420ea411f80a502ca05c44c0862d05121f346748b8b0a62122403485e315d216c42fd81cc80d3015c58781210a6218b41448c5f047e015c5878121075205c4003816d0c7202943e68b8b0c2e18b4144816500d2028c16f8177287a172412485e71fba154c6ec8a910916292452c8265140a0eb453041778b92016c3258bcd25ba1c742458a4918422962051c23f014a048402b8b0f075205c467487cd00d2059431682890c72064416880151d46178c745816500ae18b41448637047e0294003816d014640f48428615023a253a0b8c7cb0aea15dc0b840698546323c034818b05a5048602b862d051218e4587823f014a001c0b68121180207cc36787830df20a2c63684491bb205dca1e41f3950a2a445118a0d14e6453c8b489db177a1af4a4d412180ae18b411f80a5000e05b48b7949503e62a44003812083e71b3c2334121824228320b2c0570c5a001c11f816d252d015e7318165047e0a2402b8c01065a0294003816d0f8e1f2c2ba8577001e071417e82f9011a07cc4ea8481257620e4631947e83e712c4388925082cb015c11f80a5000e05b44dd81f30f9a0a8c0b241f3865a001c3e486d9214a022417d82fd20f609b45ca83fc82cb015c11f80a513760cb4003816d15762e543ec87dd02ca18340bb825882cb09840514057851208fc052800702da015c2b7949503e61b3c6568c1b28b22d640b2869e83e7015ca4a828918bd015e003823f02da283411f8057000e2a44090c3ad14e5015e11f80a502423f7441c828904ea0d04003816d0aa61b3c0f987cd056a015c3098261076504860038289047e02940b68c5f0d9e2834281833923ee15543ee8b1305ca33a4090844f095609621d6ca8513ea453c8b486bd13e50a2611f800702da401c4ff916e84c3142c63541f3801a16740c482890372379486b871f09921ed413081f285a7003c2ba8b1081470b4c5a487db01450b4e29c87b5289a00bc8528454847f08fc16942d581fe090c16a83ac847f08fc2c985ef04ed0b4e2f79264847f18cc1698a23150a177c539800715220efc4ed86330ad2179c2f7859504ee01ac21c9495137e17fc00791c3089a11243258cf50b6a27d403e823e8bff4af470044398bbe29cc35e80071522173c41b86330ad2179c8a78439257a4b0c53e920d133e257c3948a37176e431c40487690e561d244df84db2902183221cc007152229642e78837229e18cc2b485ef0b2a3a64069827700d60efc4ed82d30bce003c8e18439089a021c67a851b270a27d495989a1060a0a4446f8b3502ee29f22efc6330ad217bc2ca827700ea177a2f3c007150a1fa454845df88fe2ee486445d193b21fa44f045cf833e17bc3db45a3867e30622cec6d522350ece1d986130c1e14dc27786d91a4d086e94c82f9038a086a2c7c82f19c634fc29588228b1b0aac216858d046a0d822c6c2ab10d20be22c4c14b0be61ada172c2e50e39160637d87010da631b4404456593a2193c00389e0805701cc0154557895a04822aac00d0daa52a22a9c6cf032a2f045dc87fd26bd152e5648cf48a8301cc2a0406980d2150618f82d880db01b400745318f06036a177c6cf1cea38e4177869f0956467a295c53f010d14960f082d68a2706fc6b184070c9a4052286c3292201142600686db1cad13de31a926c85671b4446a8be51cea0acc23b800e89a31dc43908e57233e456a25fc00d0012517c37d44b9959232b21ebc03107ad12461528366890b1e8c6e64483895e05dc86d4481806200cc1fe43ff95c2101a093c36706c2049c1ff41b38bce110c2cb81b300de003a23ac39306c1118e7cc8bc288bf15d45cb4217842e4e8a22ec79b079e204a22bc56d0ad6003c3e3845388fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0a283eb0c2e23da0dace370fd6499a044c325005217b4524804f12f6307c0d5807d16fa02220d5cd57022102262cf867f17fe022415181f2822f0ee41ed8bf9014f1fac506408985f60f9c548914f014d013e001802900ae2a342e287d3060605fc4fa804f006e0a8c1d189bf0a820b5c39a872f14e629f4367819700a9013e4ed802900ae2a342e28e77137e004c2cf867f0bda000c08b914f15221f4c0bf89f5060629248b4804f00fa02340448d57125e2e140da8a7d154606ac46d82bb05262a142c28a0d0eee185c8a241b5837e08a48528771006906ae53e8aa31cb6428454288cd0eee062495286f8809f2a4402b8bff1da22834149804f14fa2a8c72d8a850da223343bb8f4329424ebc3b0404f837e0ffc87c82ff094a132c156804e822f015c54687d302fe27d4181882f07ce338c411858f0a7e0a8c157808700a2276c0a08e77039226fc1d3807b1af5000e003867f005217b4957815d151e167c8b48a49096e015c54685c508062a448a7883f015e1f4c181817f13ea000c492898d128616143fa83eb00b60b041b5813313b6323416f8431006e098c872400396fa307c4718d17102a09745f38d57022e1c24001417f80ae2a341878309137e00dc4ed40af8b8a25ec0578b7d04b900a602b8a8d146e00a439c4171946e015c39c8a8c814f2ffc50691ab0fd62e72014c0570cfe167c2fc833b02ca001c01489f5037e05b47d18b650a1a1f24053821108421dc411490f50f6905b60b582108053001c548816500ae2a342e28029187a26845ee816c81cb1b3c0928bc0805305c454782e10b3e19fc003914f152205942bc8057151a17142018a0d25560e4c4ed8309052205b44be897b130a23445be8aef183e252401480e50fd22a1431988f700ea05de0a28f6681cb015c54689db0b8a09740bb9243059608bc072838b11de23cc43e88ad07b1039607280ed07d505de12e85c50d9a05dc07580e307d505de032888b111e21f445483d882e3167c33f8007229e2a440b28a3700ae2a342e284030fc605b44be897b130a2f744688b7d129235446a7825d1bb609f43488a0d2556276c1848291070a36744c7416d951a1f4c10883090d9e276c0858bc082cb28dc02b81c71519020e08b8d1c80af015c05280831fca015c5d6415d800e41da0a6c07723c1020e5f48057029a020c4fa90d90149020e0a68de901061fbc51185f700ae001c0528a91108649f472f89db00b601720a6c007137e015c53e88c513ea06ac511830b01062a4495980d713b60ce40a640d781ae3d520a6cbd1014904460038a908107020c52c81111836276a088ca8f01062964a4a82b71c7220aca398a8f00ae17dc052926503b211e48634083951e015c088808313b504462cf8a230bee015c1df8a15141a20ac41b8a91229e2ef44d088df022206d4052411180ae29f415189ff2891020e05285f719b217dc04187b681df03bc1cd8b0d1a96200a077c8070c8e368a041ca2313ea0c14148805714fa167c0418a730d7617dc41588371522453c13b926503b2016c23c836b218e0b2450688cf083651ea041c5f701dd015e0b28a5902e2015c2dd808302222a3c41b8a670b8616f451b8a4917a2362c19689f502fe29cc24d847d0ff637c2088c00715221f8c0a6808302ca296402b8a490b7e28dc6c582b70222237c0b887ef108627fc7f692b31e0e07f42d08814829b05c400387ef0106210c52a8fe502e2001c3f7808310862a4451182b702ee46aa041c05702e2059452c833f107a299c2e185bd146e2f44524405782e2001c041816d00ae2ebc4214057810605b40ae8fe50bde15e40b28007229e015c4928b7d02e22a4441c8a23047e2ef4539814d141905b60b280070106453c5338057170a25144928b7d125205c45488a59149245a413a89db05122a3c41c8a23177a05b45064289983e355c4c98b7d0fc6354430d8bf904ba238c75e828884eb020c53380071522059452c8057124a307c5248d5722d2453c5c2894516fa24a40b89007146e123c13a8a8f20ee210c9578d5117f2097420182898d1e045c1ba427582ca001c041914f00ae24945be8171152220e41df8261944606765de8a0c8107015c4948171000e20f441b8a8f20ee020c75281119446264c0038a9113b62b743b4816d04ea28346f686d711d1020e0b88837151e20f447a819d13b5015e08889db1d4a04440b8800702ca2964533815d1492015c5398083151e210c1449008810705744ed9007077e098202bc17102ca0444533815d22d22924003914f13b6401c51b8a9114b2119465185870c3a4abc0b6883900ae283451186d70fd60f045de82651342122c498871d0e42355c36687a300c625bc445810711263ac44f9808282bb23d44ed411182220cfc0ae8171022220e45478165107a299c52c8a4920120a24539846517d228da144c171107220f49578a4902ca001c8a78a6720ee2a3c52c8be90d9e246c49789450975044615b811114e608fc13ac171000e2a440b691ab06821f744ff85f510860986a0f8056847f288c15b8007152205942f78fe50fba0cb44fa829103e608fc5338e4702ee2a3a11fc7dd0606296411f81a31d7e237c4d08c290bce15a4159423f8d9e134438f872120e21e3c2458559166507ce003947282230adc0b880071522044452485ef1fca46ac0ce8a8f106e) (ReplayFast.packedGroup 6 0x1da43688a8f15222a3450689db1d523fac002856902ee2634a4a8b7d229e491c4558abb001d03563d88fd3001d00260bf8008814b05dc2b486d112e22674007400981aa002400380a50eee02dc078877b1d0a1de43b486d103562a3c5248a8d14fa283452c91690b8206cca3989db1fd60c4c1498993144624c445881490e0e13d42d485f300fa1d3a0d9c303036626fc19389f5061a06b451141b3862e0c3c51182c713e906ae06a8009000e02943bb80b71d0a03643b480f1151e2a445248a8d14fa283452c91691df6170439b897d12f6263c5d98b7d06f2345422e862310e239346a6887c81ab1dec8f88e850ade4a0c32f80d50c1e13b40cfc0cb001d04fe151854081e328bc4c88a1081ab0024052877b23e202dc0038e850ef21ddc2b7865f24c6183c0789063108215bc32f860f001a001c4ce80d50bba36142d886af099a463c19d947281ab16cc2dc85d909650296052819f09d61d4c09f80d5006904fe0cf875302fe0294006877b23e23a14368813f0cca44540b08b5918ce1c7426284c70d5d067e052877b016e1b440cf81ab0ece2dc488a41ab8f46504c01a419f84260c820bfd3b31d0902963bd91f1016e3a1436880a50ad2336c9318177001e032c037861319d63b2c35041778ad213b423b83ec814b1dec8f880a5001e3e6496d86d109da05da06ec0dd152502963bd91f10aee498c74280cb0012184c3a980b70da2029207bd0511449029606591f10aee183c332865f0c96029206ec9dd152a283c4fb83cd06ee4912052c035000e15dc55d87cd14c60374154848b236a47948d78e11009b156c2e0892d1df500263bd91f1016e3a143bb86d101ee002400585770196183c93181b30cbe19940528ce90d421f346c4804d107a1a8c1d7810481ef1dec8f886d101ee003c2ba8f9909da4b6c0d980a502ef105419040f781ee1dec8f880b71d0a1de43688a9901920a8405280d10f9a182c0bb87a321ba1dc207bc77b23e23a1436880f70ad215bc052817f0c2213ac3a982950e3e395406a85f102c200d4633813f175505fe33286610c0a05de01a90d1064103de3bd91f11d0a184c9318ecb0ea600d406a93b3014903560e19114816f02dc06a819e816f001c54880b701ee3a14066877b23e205fc3bb864b02ee2a3a0bfc17f162903de54680f713b61de4003810301aa29243b48a9103563bc453341ab86260c24511939513e905fe9568b4f16a505de3b484ed0eae2c2c1b483670772493206ace85019a1dec06a41038eee2a3a06ac569215e184c2768b0b17c902de07b8e85019a001c3bd87790eee1da49a480b701aa4ab410b83b906d6432c081860f0c2215bc275933b02ee3a1406680d5042e040c30884eb000e1ddc3bd9349016e1de4865884101f6475435885f30aa105de5478a9b02ee2a548d18a6d0fa60cac66e41778fc649149388069154a263a06ace85019a117c585877b0eee118c06a800f1ec604042bb848681ef3a140668779072e085c51d40d588c62c4c275861501ee035401284df001d04e62ad85c111c504962e0855b18763bea001c5f30bc2299c0018a5881fb052c2f986ae81f300d43d18c548107020c4ed80f9051e0e8c62b80fd1011045e32592c281fb2a3407e8a7315461cd409289be81fb01cc5dc40f98c5a18cc524828f0106276c62b861700b62a34533811d124a2df4088808313b60a3c62b83a305ae03e4506829913ea03f499a8a8d14e62a8c39a8d63137d03f6506829913ea0a3c62b810107460b5c3de83b907ca045c1f18815155200d452c864b177615bc5879485287a50dc4c081e5032e516c2dc40f98c2e016c54687c301f220ec53380fd07b627d43198a490b9625fc18789bf1ad600dc38b411d8f86172c2c240fd851e11d411b8b0e81072a343e1828f0f7a0a4c1488297141a27d41c983db123211d407e883b105e299c54881390c2e2c3c11a8207085a04cc08e80351ce2146c52c914f0b8a0fac4a3894312622df42d3825d0106205209cc28f0526283414889f501fa20bc548883b14ce0f6c23a8393101204e43be9394827308ec3b481fb052227d414787bd150a086c53e920d039e25844d182f31ce2296207ec3db0726404407a880481f3521460640f58a2e10c421780fd04820092044c67f009f001c8a74029800e015c54685c5005217b4524804f12f6307c0d5808913ea01fc2cf916905ea05fc03e898512922bbc5be897d11a22e1400184b70cfe100c548914f1bb62f9c50680f5036a276c148942d038e18640bb833b002605f40e48d49092604cc09c80b9114a229c02d80f91212161c79c846a83930dd4349417d87a6365c40b41778c2e276c50683930b3e45a45248057137e05f402d817710122ee42bf417d8596161c43d817c838f17145f38d4107d61a3443d81390a3a22944878498836b015c546803706620a944df8c5700b601cc4bf861718222ee46c840f58b3e19fc8a7808913ea013c4bd80290bda292402b8a8d0b8a307c5f3916905ea05fc4c2894915de25f45c284b7080603d424a81b513b600dc73e41b58b3e19fc8a78a91052250b459a83d310fa0dd448e89391ef9022602b8a8d0b8a00a42f68a49009e25ec60f81ab00fa26144a48b7d12fa000c2cf91690cfe0c94044803713b6001c548914f022e2f9c5b281bf14fa35bc54281b5141a0e4c48c8d7f1af6)) (q (ReplayFast.packedGroup 6 0xbaa0f9c07b03e50b9e37c8fa90f150b969e0880280234a6400882fa85b70c8c76882fb25be1b9415485b885a7153c23d84d884db0a8c6438b8a849f1c840b482e483530d84127812704da1c7a0b8d33b06c1042e085816d8d9e2f02090c385180e2dca068c057151a0c940688a59198206a429d86e5024215ca068c057064a001c548817105a6299c0148165037e05b417f8c6f00fa1f245ec821105a2034423b8bb90df10b4e0b88007152215a402b8325021e18a4168807d00ae2a3427a821114fa0d5c5ec840685a3057451b8a8d0b8e1cb453e82d1091616ac49889a110221e3c210821085a32af438b42bf8bd229642b482be858b1f2c2ca42bf81220afc0d48ed10cce00d214fc2db058a0b7a032c64f053d00ee032800100750b163e482c51715003e36a800e858f23242f0808f086e16c2160c6d90125028e19a80a2857f19ac3fc42b587963eea159c31f1ce50abe03580be855b18fc4ca42a98a7614d430642a18cce19ac01a42978b8a36da0e8c29b03a10a5614585b485130ca4144408b851616d42d8808f01160f7a145c7c715862b22144c09107fe0fbc203427d8cb23eba13bd01505f109d61e3837a83c700240f1809d0df509be22b907083c71b5c0f14265894e098e2b7865f0b61003e369800e84b31704501423f8c66458c9df4059983e2df402c423789ca086211ac33b2251087e77d897d1766188c09284ff1a29086e7d6838910e23ca4205881284031e6c100421387963532100c3c91025043632a810d0d1d07ce0b58fa283cb001c8c941cf865217841f941cd8db21b6c02441c78ba641c20dec19708f64c7a0dac36f0c7a01d47c28bb908862b4403541b38bd205fe2cb8f8500d505de2ee8d04829339b434440d7860a035a081c759009903de15689e681bb2b24916406f854e01ba068c56909ed033e2b88450819715a41fc407ba20e2f62038c56b00f5003e038800e814b033c00740938126003a033c067001d01ae035800e80f715b4007404b8096003a005c00b00f501e60098aca80df063c0b940098ef6001c05b800900de01e406580a51d51032e03c806f001202dc003877b1d0a1b440689359039e032c0de833317521f747b68b13001e32bc276897701ba096400a898b0cfa048c21940cb8ef602dc037807901a2001c3bb80091086073203cc777151e002403786d100f24d6c0bf80070eee02dc078877b1d0a1de43b48a8d019625f45d987f10206029407b927682073a1405b800900de1b4403c935b151a1da4003877701e21de43bd82a302fe032c4be8bb30fe60dac3f8897b16fa20fc18d81492752495c1dc843081ef3e6c5158a1680f301bc00480b70ef62a3403c817f0da235940528b8b01ee4b2a065c1b30fa501e6065856f00f201bc3689359133a003c2fe80f788e648ba065c079020601bc0038777001202dc078877b0ed21b4454680a50196063c7b686fd0606116c3e9897d12f62e145d98b7d22921fc492b9277079a09ba065c6d100de4d6400480b7000e1dec00784ed01ba311c6588bcd088901e6081800700de002405b8e850ef61de43b480d102fe032c54a8a0f14d227dc8a38ddb133e2ecc7e28a4b02ee4cb403c86f716c203da0bfca9b147211f49b040cb800e032c54841498012001c536806f016e1dec74287770c2e0cac2b48177265a01e45c586f70b22165a065c06f001202dc3bd87690da2032c50281491de228042b4817723e905264f19353061a06f44fe40cb80de1ddc3bd8e850ef21b440d980ca81bb15d49b140cb93ea1da40038777001202dc07887d312fa2ecc3f8861712f62bbc037877b1d0a1b4414c83cd08520b9c32581a31f324abc2b4932d019611f472b40d18ade032e36880cb09da4d8c25692df25ce0c82065c6d11aca2674890406f800e1ddc05b877b1d0a1b440a4817f0ad205dc0f1806f01ba2a4c4ef81e5036901be368814902fe15a43bd80b702ee078c8578009000e3a145ba87cd039e034415a80cb00de4d242cb8d2d038e19f206ec6d102fe15a43bd80b702ee078c0048e850ed203744f68a0513a629a41848ed303cb16ec27b40dd8eee1b440bf85690ef602dc0bb81e3000e0024742876909ee16ec2eb8a0d01ba07943038029154d037654a914701b907963e98ed312f627844e8923f138d078e55d846c83b305ac16e41cf89d61e8c1fa877082ff05fc0e141c79d0a032421a860f0ea6461c72a41c380ae2a3207cc6b501f105fe4ed800700121ddc0a480b701e21b440bf8a9714d629348d885cb036a2af45fe86b50a7a00d455e848b037e0ca41f88a5d04ca0ee428641b594222a5c078921b13f20c243e9897b16fa2bbc4098e0f0f1e08020bfc00700121ddc3e7883f029202dc0788e850ed24e344c98bdd02fe49dc5098a01140a087c4258ef11cee27f41818309135a05140da89e282ff0524003800902fe140a0dac6d102d606fc6b183f122663f4c28681e301f2395a0bfc777016e001c07880090da2299c52492af1de6172c42589f5144605ac0df87710d6a143401a4149800e1ddc00480b701e21dec7428769029205fc5478a9114ce29f450689db14924abca398feb1de6172c4258993131a265c4fa8a2309ea24a44988b7d129205140018013063211746c98e9f197206ae68e8d5714b105fe8578a7d00ea3f6427a4149800e1ddc00480b70ef6) (q (ReplayFast.packedGroup 6 0x2a4401b84b70746069c4be897b170a2df40ad8e3d0442185c3fd8b0f058e029c0818a3f148230f4500410395de2df41d187cf15360cc4a4889051d9e040c1e692568207307c5be87cf1536457c5018a0511c6160c327885510f61694081891309310b1e152879d041e062c57c82ee84430e8c47b88c112f1056e54282c5004e069c4c2894912f62df44fa8a91080612dc3f4916902b607bc1e983d50f9e2a6c52c8a67229e292409c86190c3a07220f7c7e922ed056e162802715221fa401b81a712f62df44be833102b6016c62b828f054a240c92386c304da45420adc7cf153625fc52440f184da4c7a06fc25d1aa20dc2013c5f302960b6c1638b5f1e6249f433f89f5058a069c4bd8b7d15de009c07880df1522353c2128904804f052c16d85f302b600dc16289f50cfe49f41638b5f1e62088401a854d0d5e47c430b81a712fa2ecc5c283310f320bec02d81ef0c0642d4252920b0f4645cc0138a5d1dd629320f7c1ef16263be40ee42fb854a0b7c05e8fdb226e0d9a013d1f10c2e00d43f887691bda13ac8ee802727063052110cb5f020e037c15282ea81bf069c4bd897d01e228345778b7d11ce0cc414c8a9111123b3c1e6900d01be2b7a0adc5f302960b6c1638b5f1e6227d41628331029617cc1638b5f05a649f433f80f115220cc45af82d30496069c4bd8aef16fa25f44738a0d0532222480683cd15be241406fc07d17aa196c05e8877005a106c03988a1118e22bc012815b04423ba41a5835101be213a16dc3310cc2199401a814b0c9649f44fa82c51522069c4bd8b7d1bb60b6c1c68a0c85b70b4c50641a7834e2962169c3dd05a3329412f842c807f00fc8ac40af8fc602ba166cbb926d50b16162830f13e90b1e2a7862b0d5d00fe5c587cb00ee00fa162c037137d0b062538323157e0ffc64c82c08587129c1458ada857f129c2f0808a81ef0ca407b42ad8ba630d213cc9730885064e0ca8b630e0105e634281931a9502fe03b8fcd01c2004c19a814317160a8c0bc80be82c31b3c2538bf10e42133c63381610a662b2417b423185363682112cc1f04f201fc5be8139102a09741718e5c839b0a8c0df90ef063a2e3480a81cd05b108168dc8a2d0b9a28fa0f1c56513a500c637c8aa2805f00bc0188171024d075e21381f703f206e485441d38dfa11245ac41b58c4638720c3c4a7058d060e2e9847d08ae25ca0bac7c7097e2b220b4c7c7077505962f481b482ab065416b87c916ed006e009833b029610ac7c0812d02560ab4142801a82a701d4221410184760f1207ec07b0d3503ae0a583230be610ac0098dbd28a20234169802501fe04040d780350a9a382407e40e181d60382089c7e9102903ae7f7818700e1038603b8fef0322438a06dcbd908e20b12063c2ab217d0116466852126d900fe238859880771b4406d40278dba13b4792920723e10016012863f17bd000e0038a9117661f9c00281d300063eac0224005804e2ecc3f3837700761fd446882b71c26001401f82cc8007009c5d987e706ee015c01d87f50c2e3fac3b4800311ce2344149834503a6011431080e1101e0d345c3830315620c4c1dc8153142e286c2f481d7143205940ba9216808b2ecc7f587e706ee1fd428080030462239c149885902aa228402240279766015c01d8feb0fce0ddc3fa8501000608c44738293144a0f049aa8c1702a6038443c885910e2258c49b80c712063a1c01381d30621031e11886eb0e861dd201dc03b0385011648180270002054c0b4834a804f000c5d98feb04621f9c1bb87f50a0221e44638875116a216445088e70526060c6428205008a031c0138113044900ee5d98feb0fce0ddc3fa85010006234414982b7007e00ec53380eb0af23eac0f181550586240c9218f1f22d103ae5338345000e0adca398bb31fd61f9c1bb87f50a02000c118876911ce23441498a490dda17a407580e124862e1c15f815302ca29cc0bac2fb1cbd059611888e717661f9c64286eb040a240c46385630ac2215a01dc03f0fde0d1400382b728e62ecc7f587e706ee1fd42808617000608c43b488e711a20a4c33f8f0f1b364abc42c887510f221c42b48891116a231c0b286e302f632148c682ff00763c949218bd901220b6a0b2c76902ea29cc37d86850d9e0592166c80f03c71f9c149800317660ddc3fa8feb0a02055448182310cfe234419582c8802b02e405e85f3002905a61a783d1018d000e468829306ee0b344738bb30fce3fac3fa850101d6000c6f68a7306421cf442c887910e22244463803b0afa017c193400386ee234468d8057151a0c244fa8c8114460a4c1668bb30fce001c3f787f50c2e0d1415b947300b60c0c4738169255e29240a588ed0afa29640f180031b79078e5d98057000e1fbc1a282b728e61f9c14989030d723fac3b486fb03122c4c37c8a8d152246dc19982d109ea01f453e8ed1037e078c223433397661f9c1bb87f50c2e0cb6325860c82d305a42cb85ed0bae17a48a780d082d31f1c3e58071031205a48a14225844a4d52195c57d0dd90c9e75889028643254c5394155846243cc0aa416983f605a4676834a86232ecc75e88e70782305c0708de30a02001433f862685ff05545198a5885f7016c16681750df61c04368859282ab1bac0aa42f5887a3b0a179c83b1c7d0bbe57f836685d7034c59341a5834a) (ReplayFast.packedGroup 6 0x2b2404a809308e6115422c42a7a6621d9214fc6d508a50a760c4905685372f740868098851f3e142cb859500d601d423f86d510fd0a1e1518b188503194488f427f861a0f1c1338681184d099e4d089a717ba21943e9868b081d073e0e7826581ee2b22086c985129225ec5be810c84bf187c1c140d7878e035a12bc6db0db2077413f403980720ba2005c00b279d05560aa8ab308f62d7a125c851118502960528362825f04bc5f641cba88a072a120c2670e1908fe55781a680bf017c0308af482cb43540b28210812f01d404b423d99c2129c33983de84670c8c03d81bf21ed059651882f321aa1b443bb86f908fe08fa04dc1650f9e24f410880a3262e026c03a8ae6813711c428a858b014605947c985bb0f9e1e24204806b0482091411d8233013628344ed8aa315220c1c056c0131ef1026e31e87ef0f9e2c2c04d8171055202b4055c0ab09ad08ce7c9854d098a1f3c55186db1bb10596051823301fe05945dc87c70b161be2119c0a30c7a36e440440978676025a118c329244e0bf2051ca590b8a299a015c013066a00ac05141bb80260ca41138035037607d4012847909b2143c2ca422d811a01e2113c0130652089c012901308e207d40db9227055d07d60fa823d03ed089e23c854909b108961c08413131d088622784a92539075636781d50df507be23e84d509b214bc7ca8e6f20e1060e48b887082f321ac0c18bb902f107862b3837283930a8c15941a5866a44620cdc7fb24da2b9a0bec3a31da905be03b8335215a3dea0afc6d9190501c60388567038a05a20adc077066a065414f410380e206e428440bba79e02ea07cc1e122c1037e3c784212419032e01983230dca221a05ec0ed0dd902de6f687f0815b15a433085e90c1a14b435740a1800e49c204ec18f0f3902664a380de80cb0c1407388df0459016650d80651431010e167815e807f1b5c07c40178bc20992004c009002e052c2f0865f0ade00fc2d840418e5e29f201fc0090bc200dc198803e802f005c00485e1006e0cc402c8dc3007f129c24f90b51eda07749e780bc805b239c14c8adf1bb60f344448ecf120a14a4714802d0086010446389031ac20d441138ee8802f00242b78017222e0164817803f0bc216dc05084d6807f0cc40048017007e01642f0856f006e129c24f90b521c24f3c2d9405980124b7c3258007002e1f3c41f9117058a0cc402c838d054a4b5202cc0071522491c4d08bdd02de1f4a01fc56f222e178401b833101560264464803f077a127c0ee8f6d216900fe2b785e10b6e40bc24f8ff903ba3db481440178012178401b83310f9e0e8c2b7803f028a005c0558099119201649d382d7059a42d202cc5e1077a127c4c081dc802f15bc1d187ef05be315c166898117164e9c7ed819b15f2005a01fc7ef0012178401b83310f9e016462b93a7002e00fc31c822080b300242b783a30bc200dc19887cf00e600fc9d382d7059a016440482210c1a0914685405987460cc42f093a705ae15bc587818b1ad2077201fc3a30fde0cc400b92df04422b9c1698b0f0bf60a04706842c8013001c004402784be0a1a004c0090bda032c1cf803e8013009c4fa82c5006e0cc420184b70f9e2a6c54881030fa625f44bd8985170a2df45778949001245cc02c9255254e353c04e8ecf06b202b45208a4d0c9e0a5c310861f0f2a102c05b40ad96fa2bbc7678d4f183e3bb409c855b0d961b0c42a88811226095c428409da54e49548b98c1f16fa1f3c54d87c311c602b4520809d14d502b63e1864f17f20b8c2d3409d853a0a6c3e18d4f0f9e2a6c15b862503de0f4c171887d15a616a4445806307ed01668b987cf15361f4c4c2894912f625f45d98bdd0806056c0d28299044a0dac1c687f5142100263e78a9b0fa626144a4897d17662f744bd8403096e00241b58b5f071a139c8bc805902b61fd40d28299142101668bc87d312fa239c30b927705320f34214834d0c96031430840098f9e2a6c3e98985129225ec5be8bdd080612dc1198009147e2904526815b0c9e30f43f1881524ee0ee415282eb19423ecc1b1846315fe02b4237893e801312dc20187cf15361f4c4c2894912f6307c5778b7d044a49542ad80090f7a1f8c533917922a6186430e805902fa02740e440b786ea151a04ec2a505d6146c6a4803502660b4a004c4b70f9e2a6c2018233044a02dc02d82d905be0a941538b8b013a00240cd40b78f9e495454d87d312f604e45be8d4f12fa2e142ad8c1f096e161c22d84fd058e0a3c14c927705d6092c11880b7197d092e12583d304ba00d4409864b09d61e3c5a9846284630a7414d888115a608c41fb846114a50b1e3e9897b02722df46a7897d0ab6307c5778ecf1dda0bd443e885515a6241c489846b1c561aec12bc07f04ad08ce3e78a9b0fa626144a48bdd12f6185c0ad82258fa625f45c29491034a1eec8bc897f054a402a0d2c7d312f62bbc5be897d17662e144828ecf034a29445358139043e1fd43f88ee3046506963e9897b16fa2bbc7678905130a25244be8e9f10fa22045698907112e08944da8a5d1de20b1c2af8e17010a0692163cb850b061ba417a84ff08d508963e9897b16fa2bbc7678905130a252474f887d120e25f45c28eed1e82156c651864f087e13e4112846a82b72df451f8a41149a016432787e301bd040e16289f5004e)))) (q (q (ReplayFast.packedGroup 6 0x395217ec6330ad218345e58e8085cb18cc2b488f7118203cc5e5859a859b18cc40485690c1e183417288f7118213b406680f3014e0b3492b42e585ca4d34670804e85cb1fa452b886b19c20b4a09bc6330ad2183c40a8113014e033447b8a84823f18cc2b4880d05da201c401836b1aaa192c40a87bd026e029c195811f05ca21742e842ad89da1b743af414182820ab2084c109001d006e2f68097057e004c0a5801b08550bbe1778dcf053d0bbe3e486dd05dd04b641d812d0c8216242a78b8e853f083c90381810c064baa14ec61d0c320e2c42c88f082a717a408185971b62054a0f8c189037207c212dc1890372096a0fdc6d1029602940c081fb071e4fea0fdc14b23e204c427390cb00ce0092098d2491ee200d458986650c19029627583571ee207ea031cec100c61e8c0c080350282023c069813080c73b0436b80630ebe13ac27684e7030200d486580a483af2c043af4049829617cc024412d907618b4405412b86ea13ea00dcf81025a04ac1a080250036075c9fd414f8542053a139cb7d0272353c56940c38296002e2f98dbd0856002c13980c2848f0f4c1ea8690838f199c25783470b6206e456441af82961e1441d82470f1214440e34067819a085c0828b13179e019a024c0131b7a1d3c14e804909420bf2061c5e100260a7c15680c3006a002c07f81ae855b023c14fc5e10e9d091e1428247271503d607a860c851b176c0e14273802615342f98dbd1c1236320fdd1f11626498a0f7c78f2119030606084010d61002e7e8800a838f20ec31686b683830c544df400f8162003c06e417985da201a06ec0b1002607ba007c179038e0ab400785d308fa0a7c36980dd0a3e185c3e4804b0946115c02485b30c960704088815d241a20444cf8bb3151e18bc8f7836b03020d8a0e0c4570ba60a7c15681c70da601242d9864b02f2003c23e851f0c2e0574088920d1022267c5d992f7151d045e3f4847b0a9e146426d84e3038207ec37c87510f8e1b544b08b2b1346045a0e0c2ab06d2034c57f8035067e0704146827287bb1b3c55e919f0df10f6631688088797138428c43c58c5a4652159cd5b0565092e0df8b6484070d8c3e5860e82af15643df855f0aba183426d87510406055c12543bf8c5a30421dec3d310f90eee2278b38817311cc02a814501710ece0df8446875f3d4c86243ad8da636aa1d4c6d51a6d0e7e2b38e80872b079c441830a871315bc65643838c6e2022149c4911a860a4a1bdce971a42399430742eb85be0bac0f38fb086ef1b6c90243738a8a26fa12bc6db0db20a8c18f9227080e095a1a4c07f10990c2e1a482eb06160bd212bc6cf04ad09de36d81c504ed05de32f817686e30a840bb4221895a0882057c64f015d0d361ed834c817f02fc0b741cb8da6072a1abc01f227d0d463f7815d1b350d3e3f7815d0fe90c263f7815d18f903a63f180e880cb0f1c03241838612060a0eac00d03a9088636e8220803717b400d41d78846075a090c7b902410d36192858c859f490c0e1405782ba015a113c5ed044d0abe56482ae84630b3c17140058bca00120f5cbd9046102fe2f980be805f07ac017432f866a154a04fc32f013d008e011839486970f8c82d41cb9716072a116c6e50459025e2f680968207159c08141c78ace071a0b8c2ab02e103d67b180f4868f1b5c24243418bca0d1a19fc6d521ad0ab62b382ac83b70cd40ed42098412070a19cc645088100ee3bd803a80df1b5403743378db62b12054c0a905e504de09b815c86673d7c0ae42fd88e6130a03dc01300f504be853812f05f90cae4ed8313144501ee0df807b18ee07d47918d62864f1f2428942fd81220ca417e43218da61b5404942c78fd62052157d3cf058d015e02b82ae83cf015c0f340a180ae0282018c0570061020e02b80828423015c108431180ae2c82187c0570afd0c1e02b91b2860b015c51c42ff80ae451217dc05710810bd602b89c085e7015c51242ed80ae2112175c05713ed0ba602b883e85c7015c54d42df80ae277216dc05714e90b4e02b8aa2859f073c96542cd8b2e166c2e98f4e8593153c26940a596160292163c06723ad07be2f681ee856306fc03d86cf04ed095e3e482568527058c24b42818a7e14cc35742679be62c2a12dc6df056104de1cc8df90efa0792074c81304ce3f1a031c6df1fa900f612d888b0072018c0748136807300f401c425b912621f4260825b05d904fe2e5897f023a157c714402d863e0a8c6fc813f0a4900065ea8299005a000471441cb8daa1b3c3289227063e072a13dc4a3006909be654846884cb35b42a540958dae06fc24286e51f462d945ec809521ea43ea126c3d31bc105de1328176845b0c94155801083070a4476740b38e9602cc36484f30a46060c26e418187ba06020aac32f02a906962a7858881c301dc07087cb21c60e7c0d2416f806e00ae2f6802b02dd06ee2f68097045a004c0dd82270f8e15ac2b38c2b046612d2116c1410459076e0ca828118150426368826e81c70db414983131342267c4d388d311ce219464082c9069646b4207837d081a076c071824d021209ea092c5c10c460c4c09287d309fe43a44be411b81020ba408d8114858b1f4c4bd87e311c6087c57e40b98676019c05c42b185624eaa159cac90b710abe5268a4b1096285a058c6cf0ad202c2154c6cf094e) (q (ReplayFast.packedGroup 6 0x292418785c100f62ff4506833f0fa627d485e897b05322bbc76741e189ce146208fc131023e0b4a0ebc07b1df504c602c81310bb20b4c18784a70115075615f830e82630164002819b15220b4c09881c283a30c340b84131826201640028a23150a29245398a59141a0cfc35e830f00f63bec0e8897b0f1e414a03dc30300f608220e8ca0d14b2001452481e51dda3bec14c897b13ea2df45fe81cd171a0b1c3e383ab2072192c316860e8263016409882d3061e024e25385d905860cdc33582a1019e0a547888b0b24f6024c1358f0b06d104c6098800500b2066e16981c31522066c52c419d805e0c3a0cdca85149229cc18789db0fd21af409a8171805e27d20afc399054a44f2098c2d3077e01641878399054a0cd48ce801305ae44b4149824503ba2a64250846f0591048e3bb8122825f1b5c097411f8dae18b408f81310cca19841ae8127006a0e74066821504ce350a091c62d024602b2098c7a50f464b6409841518da21ddc15681271626067c307411f8c5a1b5c098835d023d04c63d287a3006a034c30884e70ea64322097c56f1f3904a632c819c810319640408114824f2b9c0eb411f8c5a047c27384ed218e00945e1811b819a085a02cc059000a046ca0f82108247139c9b8411b8236016208fcb530789046e10880a58da21ddc052862d07b24ed409840db8236365c4b44059950a016406d821081df1b3c21082dd04e20eca06dc1e5000a070c5488a23146e292419f85cd0192036c40989a117ba1f4c1b9857306060fc410440db800a292451b81c30f1e4834367837317fa1c7c10481a31e1a2bc40f640c9946e070c0028a490b9a288c19f8a9103ca29648b483730ae61b3c064881313422f743e982090626077c4ed40c9838607943cb80df041227d4786897d12f62bbc03fc07f04e503165898cf680ff283410489f505322f1c0e8835906910166002805900fe0842056c65f0c5a15bc306407f8cbe18b42b7807f0c1e0d54055c0cd219901fe1f4862d0ade0284404860d218e0e748db84e317861b54582405983862a44002820500b208442b98373244602b414687d3150a1fa403f40a197721ff4066820280ff08444bd800500b22a1452c8a4922d204e403580ad1626075403cc0ad16260aac31683e917721ff40668363267619844ea861080d725ec5be8a230426276c577897d13ea07f4148818303a201fc1ac8ad480b3070c10883e906e60cbc2b9405182a20efa025c6330bae0c2a002c007000a012c17691308097001c5488569042201442e9822b00b20b7c17980ab141a0db41e087eb05b618cc185859700b604a4275804b0c9620544d088d312960bac17a80db025d012e319851f08e2174c2cb830b0672183c0628aa900962a640648e8f0dbe08340f740518456016416f82f3015628341b683c10fd6001410880a10a062ef44d0899f11a6239c18380c50bda08ac16f82f3141a0db4319830b0c26183c2cb84eb010e014402d812300f20baa02cc0ab014e03bc10880590ba618cc2cb822b000a02ac08f89a111a601ac50e89fd0e4e140c15f8a1e80d708ac195805b042218cc28f84710156276c6728a070e6a1c9c03589ad066e282208fc64b0c66147c23885d30b2e0c2c6ae895d00d503be10880590c66147c23885d30b2e02ac18583390456001430780c51552012c54c80c91a0a1b7c10681791a5e0924846836b0f1e28343f58e951abd016605580a70456001419580a30fa625f4055897b16fa239c3198059042203bc40a8d5d242e047c3939274823f2c645ec810189da057a02cd26b0fd60162077c6330bda0c2a02cc64b03c60164935860f07824e62055c569042200143198f4d218e05e204dc5b10b6612b41bb93ce80eb06e43914033819a0c5403a859a800b001c2b48004805f0ca403d4005805e0a3c019863d0bca1654238836f01b601d4035800501362c6447b8ae70dbe083416a82a702e5026e147863d0bca00bc18580338c7a17942ca847108f20dbc1af90c701360d04019854d0cc2183435783bb015502b63678cf4806720240808170805f001c14785e90c7a00bc2b381e10672147c03a847100d600cc31e81e10a3e11c40358075067200942b385e901362b9c36f820d0ec2197c670860f247a2aa2019c30b004a2c2c863820b06c2197c1eb84ef0c1900be0e18a91051e17a431e8033005e03bc2b485e90c7a08ac1fd8f4d0b2a01d4012847111ee090c0358d3105a602b418740ef8ad2026e0778f4d03364322019c56906bd00be2f4863d061615a4115828f0bd20a3431e83fb1e9a1654863811f08e2202404d824504762c2c03587d3005e049c4bd803316fa4ae4690832d13890a3e2f4863d042215a41474341a18e2c2c08f8c31101108ae003822a867f2a441e08a0c861715a41858596862b184c74b860e861715a4094837b0b290bf60c68a6085cb13a493042cd86162abc179422b8ad218cc20482ed278d06de3e581b718dd04de7278db108fe352c8b1411f8f1200946a5859701fe2022089c5d3021103ce2b48633023e03cc5c78393014e2054325860d0a0e16542eb804e81e7047c0798815022604dc053822b1509057e238815e845718cc404856911ee1df40668c930a6e13b40c0822a81e718cc40485690c96193c306860f059a142c17283bb009e0bf45dc80cd01e6029c2cd934d2466) (ReplayFast.packedGroup 6 0x24e0028c650125028652485cd146d024e18780a50142024c06285bb000a20ec31680ad0cbe098c3568505077503162dd8005018a081205dc0531492173415f8a368143001463280a080930cec02440a781ca0012050c0a505a6028405d8005061e0b0410840a195220b4c05d8093000a29244fa8a8501420a344ed8291014e156432f8adb0421029e53980a7042102ee05d82d2818b06bc09640bb9522029406280bb0c5a028418189db038206fc108800510760694009812d03ea1e2205dca73012602840628a4922d2276c05d80050422029c0418323061d031610880a1051a024c0028a91149229cc4fa916913b60a4405380bb814a2a12053c7e90e6a1af44df86ef00b6052c11a40a59b060012050c62d02fa0012049c10f000b001c002407f8786291203dc2a3063a04f2035c72f1355013671d8343072a4972018c1cb19ed003613b8b12800b070c00682ed00620f841698031001a0bb41f08a2300d60014524804d13422f741a1871702e20c3a026c06b000a29242e58a7300621b5c0068a91009a339c506807b00fe04bc4bd8aef1f7a4acc0fe881700fa1ccc2b7864b1cd628da03dca9119ce283452482ed009e2964408881706660ee4959832b0556045403e8301037e0d6a026c0310f1e013403d86d7023d01ee002806b1492172c03f897b15de1e3c539803100f6068c098826880f708244fa92b300622a440f68fe1025e276a026c78f00d6001452480310dae1c0c39e800d1522013c52c811f256627d41048815068601343de897b0a4e2bbc06d406b801a299a018c1c3144600c4049807b000a00345338a4914fa38ec39784f5072a0cac03589be8127288c4bd8b7d00f600345488031241a0bb46739035141901ee01882d280f3285c2e58a1a806300c451140558ade061a018c07b00aa079400682ed152200145338a49067e2834018807913422f7471d831704120a244df4079902a15bc3258d550c6e18e40128bb91b620edc2814031950a0014524807b00aa003403c8a59019226845ee8efb0062082203dc00d00aa01ec0ea871680ff1f4c38b8861041101ee51180a300f226845ee87d303a21c5a03cca91009e098202ac00d05da01541d7800d05da015475b90c480ab015403ac30f00b30afc1084055801a0bb481a800d05da015431c8637218e20140028059004a09140af830e80ab001402a80598336084202ac00d073205e2028c251272d011e181828d21320b32022c0d30cca183a006c1c300aa0034a398055008a014402c807b0546011c020405580a205dc0224051801a0154a398055001a016403d804500a21b443bb85d907520f6446683e10df235143ff82d508e621fc07d80130175015603d8045024601460068249008a01ec02c805100ea015454889db241a07944098a2301c6283203ac2491522079490688131342237c3cf405580b2076c03d40518bb22fcc25386cf0e42112c6ec8175177218b40a38280801b01ec052800c808301044df400d80f6011402c85d9001a15bc32f8cf5064216ca023c4a7193212e2006c05900f601445488047241a00341a28045000a288c5428a49256627d453e89db0fd21b0c40982911342267c4d38b6d11a622c44af886506fa18b432f8156808f016402285d900f60584067847b1616431c023400d801a01ea023c4a70d9e024c12781a8808b016403d8045008e00c60e1832b00aa072c016878108f600c2035d445032a416407f8da91772064a02ac3030d9e0ac47098531005a008402a404783862a4403a80a700f601ac3bb8059000a18b41ec804706d637e45118a4914b2283419f89db1df6038c4be82c719ce2344473814880eb01ec052806b944601ec022806b014e00145248a59141a0cfc77d897b16fa339c9a6878f01be1b3c38f91ab038a0312035c07514b23bec4bd8b7d150a1fa403d83e9008a0164316806b0f5e483453e92c3269a1b0c32583b901420f641cd90c70a9e11ec1e5811680eb0014524406b80f2071a022c07b00b20114028c28d03b60b32022c0450385011e2a7847b03c1011603d800500a201ac0238a29149e297c4fd8efb12fa23445098045119a1a1c4f04047800a01d44d08bdd0fa6011c054407580d6029c03d8051044635743c7864b0da21ddc3b0862d07b208e40a881631199011e002807b00a201ac1248a49014e1ddc33f8a5913ea28342e08efb05320f64214897d12f60dac32b88e716fa2bbc5ed8d611d9e011a035c07b014a014651180511522001452481e5150a29648b489f5141a3bec14c897d12f62df45778ecf00fd0146548807b000a01d40068a85149229648b48a7d0fd2170477d873700d5003631682a5073201441df83631a8600345d241c787b21a54727400d8f022f5c1eb800d09de184203ac07b0d9e00145428a4914b245a495989f50fd23bec4bd8b7d027233fc613806b0f1e18b402883bf0c960a941cc85310c222f4c1b38781077601d412087228263129c6e3407b80b204c403d85d905a60c3c25386d7038e0a2c17b407b80f62a4207ec6d7037e03f20c8c8f903ee07e40c88b7080f701ec0e1411f97fa0c3a03dc11f00b201ec0eb8a2283a3074418741d7800a0b4c52c81d719ce28320f1cbfd13e901ee51182d3023e296402c800500f6075e4d08bdd1492075c187407b82621b5c381878f014e1cf402c80050252))) (q (ReplayFast.packedGroup 6 0x1445940df80020ed206dc005131d0366002873681ab00145ea40d1800a3a7a064c0051c5902f60028d94817300146a740b780021e2a056c005102102ae0028812814f000417d409780020ba204ac0011499024e0008648812300043c2408d800a1fc2044c0050fe501d60008a1080970b4c00dc007003500fe5018f3b13d5006e5488a73061e006c02589db007e0844000800514ce2a3c511837f0af201d436b80c914b2028c14b884b0f1e09fc0f1407580022a3c15f8074807f00fc1084085808a01466e48c38807f012c314801b14460c3c2b489db0e06005c52c80850e7a0144022803e80a300040028a8f141a0cfc00180e319ce2f5447e821300a225a2042c001000a296454789db0036288c1bf830f230246344c78993131a237c5be802f270a16840fe40758e6601d2041ca1b13da0f1c0734075800a028c3e9897d1766254c4c2894912f6307c4aa8ded016e263c6f183871432286c510807527221af4378808310e101665be8005078e309c4098bd502321684714401b94e60c3c4ed801b00d201640028a670806013c05187d312fa25ec4c28bdd1766000c5be89491aa2254c9c88a0d102a3cec12389f48037006c1084083800a05ec37382bd146501d607684fd017a21d4327890b10f609ba00dc04b0676025c2158013003608a404682270069012e02581c280b7001415a404b85a6292453989db00960cac02f871680970004034807513b6012c02d87d312fa4abc5118bb30611012e03a89db00b60c3c10882bf0095016e171805b259501d652482d3000e01d44ed8069061e08445118a91005e0afc4fa80530b5a09d203ac2d30422276c02f807514e5017e146805f038101d600b805313b6005c025c0050fa625f44688bb3170a01d4034895313ea012c09a8a5880eb1f4c4be806900060c3c79d8a0c80d30004547405f8646017a025c7c100950186002861b05760ae4431811c80bf0c9c119405b8b960afc0c6404b8f7e1b0435f81b500be1b9c1654033870e189403088b8805b02447688370803300143e9897b183e2df413e82c4801f094c8f8400582ba00060e180071522001403a80010746003c01687810705003e000800500120dcc0028001001201d40538572800301d40498005001e00041928a670106006454280db006607cc0528a7d011245a472d4033950a299c52480df00662684498857301de05ac1258ff314b100ce3f48811009e0a242b940198eee1b4401991ab017200143bb86d1006602546308019161e18e43ff9419050a06148db8c6d1626043a00cc0050eee318404a80330da2230406a8b8f074a0e9c20c84e7024e086494e923d0a5606dc6e84001801e01d4049800508060a340258a6713b629244fa8a850b961fa43e9897d12f626144688b7d15de25246ca8183000240d402d8617161e1fec7598e9f1102225c03489bf015612dc00c804f0c9e15bc0428187126a3f2a00cce9f0d1a1a3c2a1801906e902ae0028075001e012c52489f50126299c2e589db150a1fa414687d312fa25ec5be88d1130a252457781830002016c58790350ff60dcc034d45100d1016e53389f51b2a001420182ff00b62ee474f80d906ea1a3c325804f0ade02aa000c9f51b2a28349b383cd187a000202dc9db13ea0a44533828d000a100c3f7834507260bfc5dc8145019a041402d82cf01f60b2a034cdb10ae5012e146800f00ea024c0198a0d14ce292403489f50fd60f342e5859f0fa610a44be897b0caa2df4577800126cd00ce3bb8005015a2c3c31b80fe801f01d42b48633110a0dcc03a800f0c6601d4068809300660c2c2dd828d16f2012a019c6330ad20bfc0198bb881730014a28801307521be405c8473244d01c62eb8100801f034400780050ae601c43678abd02d604dc125928108921e0c84e910881b746ac08a800512320aac06d80cd01a62ee417f8b0f0c061804103820b006a2bfc24e83ac822b00141c989190556036c066892117721602087c75f253a48f429f8ffb0c290356368810f000a0c8c3bb8e3111822e3c1d2841901aa3f4c11b410f800a0e4c1ed8264812b108404a81f30f460f7207fc6d1053e13ac1ab40f781620dca068c6d10eee00146028164815700141c980ab0c1d01d60028a7300ea1ccc51b80c5806e0c3a03ac30f000a01d4192808314e6024c07b80ff05a62964533808901462a1435e87e913b63cec0df8a0d01a229248b488b3018a3962068c1bb01a103fe14482d281ef001403a82d3064a03f410840118dca004206dc00507b611d2052c091014a0504768827a814b03dc2f08ac9158101d600280ff00ea024c146947300d2084415f8aa080d3028c052404b809601a203ac00514e601d4004826880eb29cc06d8a850d7a1fa44fa800507260a344ed8291021e29247768a5900ea2a82087c30f0126299c5398005067618cc404810f0a2a1ccc3c48a37050a09147bb410f8ad218cc002839f0b2a04060148a5881ff002438b40db81b60c3a079c56f25be03ca07dc22f053903ce6e885ea81cb15bc276822108b1036e06d80ad800a0e4c05688f702362c4a06dc005072618e431b8ae7004a083c142818505dd02b60028393101223dc64984ed09d61d5c585818108e901a6049924714ce01a4056926a819f15a408040c98dae08f2062c48b06c902b61e680f2814b27d402784291419) (q (ReplayFast.packedGroup 6 0x2027c001009e00cc02b8009000202440aa826d00b1015e000804f0066015c0aa877b0ef203c202cc001063600360068cae80af000400480330dae08cc187404f800200cc00482a304ae013c0008e4f037a1bea027c0c50001012e12c8a00809349f4000403f81b603b43e9897d12f62df44af8bb3007e3e6c1bc8a19142e02942ad82c5025e1e5c0ff8056807f2df44fe8a011406281c0948773026e04d201cc1cd000100ce00082d3008200b60ed8572803f000439781df137d00760ed80008037007c98f400b8e5e27c2002c5d502de0002001c2b70003070c4ed80690222203400d800b06fe000c195804b0dc6000438192b313ea039c148805d01ae234c46f8bdd02b206c439880390009006e0038a91003a006c005837f00060cac5248a5900a63bec0928405023e25ec4c38bdd0c4a2df409b886501ce016c9ba83c901d1007600d800b06fe0004001832b00961b3c058856906e6108455e853d233e0f747d4876901b616ec13c83048037006c2b780070002000c195804b0d9e2a4467a80030656000450691ab0176055a00dc56f000e000c195804b000202c41b983f105ba03bc1788b188017000c5114001800e070c0008a90800b1f4c02c88fa80030014000800303ce01a44ed8a7d144629244fa800b00ca01745ee857b0fa50006548806900060cac00289db0036000433f800314fa288c524916914b2014c06c8efb043e047c4bd898717ba18945be886526ea04e40a080e88037000453e81771cf90016001832b009601d4000c1c314ce2a44001832b0002276c0348005008201e43e98bdd001500165488003065600044ed8041000a028c52c87d312f62f740418b7d0c9e0452005c0032566039c511400580060cac02581130ae5000602080030656012c54880050ae6037403489db00060cac05187d314ce12f400040058006073c2b940038386001c03489db000a0a3400e80030016017c0e0814b005a0842002c9db152200fc00180050016006c00e947313ea04ec1488a5900a645a40d38a49006625f44bd812301022ecc4688b7d15de04840a282c4807f0014005800323560c940a58bff045a0d3406390cb038a18ac9138b1305c900164ed8a91003a0012016c6cf1e7606fc210816b157a143472b8771089243d401a814901be032a002c00b003602843e9897b16fa2bbc0ab8a0d1e7627d4002897d17662e1452c80030092019c54283b1005a29248b48151003100b636785e9020618a40d9859502a606e40c492b708fe02da00ec01d051a00b40e089da805b00b4001401d80061774005801b002e15bc1318be1095a12bc9e7814f06e60cec14181f0800701a400389db00060a3400581c1037e017c181801d012e084428481690d9e05ac55e81eb0ee2143472984491bd6021c07a400393b600740058a910806000c53380a30fa6006c07b80a300c1000e533801d01461f4c548840312fa002c00d8003007e25ec5be8bdd13ea0184506804f14b202e405680710ad20264542861704b605fa01fc2e11e76108401f8a050f1e0a5a00ec01d0a06018c14681c126e502be2538c9905520aca031c00b0036007402a8372803b002c00e8303051a0b041f88210803b276c0058a91057e00743e9816714cd0076005801b03b225f40018bb314ce27d450680ad150a02d405e92df0ed2018a005c06914fa39f400e800b051a02bc16940758ad218a420f85728017276c00587d312fa000c506804b14fa007403a80b313ea0a440338a851c2a45a400e8075018615ca033c33b029607ec3bd8e8523e20e4403340c38676030a059c04b003a02be075857280eb012c00e85e900e9002e53e8e7d0fa2002a052c65907a20b1a005c04b0016028652c80530b8e037451b400b803a012c2dd80750676052c00580a0803b0074020406192f62df4087804f01650076003806913b6299c201806115220a34052801d00c22a44057828d009603742b940af8ae60a34052804b08061784084801d94920a3430d815f070a1f4c4bd8b7d130a2524068810d12fa2ecc7e2835100961b8c53e89f5015a0934095801c814b012c2dd85cb149201d6084857280c3001c4ed8a6700d2029479082d300ea2a442b986e301ba29240308a7d0c36028c0278a590192345c384870501c502961698a9105c202942b980dd14ce028c5248a0d0c36000c787892f128a267c4c980d11b2603fc49483cf063206aa052c0a50ae501d654880690ae601d479080a30fa6100c0dd8a4914ce02bc52c40758ae6100c0dd80a505c61f4c4be800300ea28120afc85f069d055e0018b90827718a42b48daf036503a643e813b02ad000608f8001012b02bc50c40798b9601e411889cf012a29141bf89e9078e035c38580e880eb280403a80af140502b64be897b17662df41a883b104be02b4438415d87b6331205ecd150c2e03ca056c0bd10e602b40558653077900160028182821b001408640b3800a0a6a02bc00501650006000805682af00141124099800a02620a8c0051dc5052600082e6828b00147674141800a080209cc005042504de0028138826b001410d4131800206b2097c00504b904b60008254824f00141114123800a04d208fc0051095047600081a08237000419e411980022c9208bc00527090456000934e821f000495741018002460207fc00524ad03ee002918c81c7) (ReplayFast.packedGroup 6 0x70c0348005061e0044000837300661b3c00780090092000c01a800d047e25f45d98769011a185c044836b00163a14076897b16fa011c52c80071522288c52489f5212e014c542838101561e5c00c400f8df21bec23d8031008a47c4012800b819a00e40a38104800b00cc00880350046016410880130012001c0538001000600142f980490412069c4be8bb300962c4c005808d0c2e03040998a490c4a02244c3886512f62df44fa8a911446425c52c80bb0702104405582510031002e01a87690202008404280d32812003a002c00b0065000e000800300aa000c2b9801d0081000e00085dd0022197c2b7809b05a500060088005006a00041c48009000e2a4400b80148003005c00080050012000c00f808d13262f7438b830f057e006a00fc017021d000e0038a910022005c00280350ed2040453380210dae3b0408380d300b6000c2b780f30ce6023c46484890c2a039427380450126085c1574003802e00040048a490006006e10481a68007028c000800912fa25ec4c2898700362e145be8aef1292219420280d1000627aa00bc01f0022005c1b9401f800a00240088035004601640158210800300140008027002200d400f803f162600b40e2803702e60d4c17c401f803e0c3a010c76900a2040200fc0050017009c0048011006a01640178716800b001c0048a91000a002c00aca4914ce29642028a22800b002c0518009002a001455787d312f62df40038a91256603fa002c05f0009005600a801100ae011401d8631002e15a42cd847f0085005602780290009002e169856f004200240038a91002a00f42cf8a67003e01fc20e800b0b96013430d897d12f6261c0868b8516fa2bbc43280d5000500f6169805f0c122eb2001c30d078e02ac001813e8003095c0004003800600f202cc13d000100ae015800080af0724000404f829a0002025d12d000101161cb8000807f32bc000403b80ee000201cc073000100de16b8000806b0a940004031832e0002016c18f000100a60ca8000804f0c7c0004023866a0002006c001063e0032010c0310001002e00589aa803f10741e3806b2561006e04a8a1a802f000403b85690bda3dec2cc86350c6211c401291c503162bfc0114009800e00041988011054a0e3400b82d9013a07743cc8b130012052c315804505ca060416880348013000400882a5071a005c10e80970036002200bc017061d006e0008331071a0f6c217802702b9005e02780008023001c00b80110036288c18b89be8037005c00882090002004400b83030546005409e802f04210056000802d05a5004600080370022002600483728023000401c801b00420a8c01b80170606007c0088d3f0052052c00a862b0cc213843084015955240e400a402980020a8c00b8303003e004401c80370076000400d81cb14ce2964014837318ea1294387403b90c20dca00dc0010546006c07c401f800200e40e5801f14f900e618780378002012c01c803b007e00dc0a58211000200dc367816d156606540e980570262145472a8f65013d00e6000803b007e01ec108800121de0ee403d82a3069607a40df8059007212942a681011a8e105c391878f25ba1acc0348617209e2a42027c0370421012e01f80e1000100fe00080170606025c01d803f00961b3c0aa815b02da2acc0ca8b5900ae04c428a8449004a2d7c72a82851eca10ba025c2110002002401fc00100762a4403d8211000243bc1dc807b03d206fc02c8039094a04041b587230f1e02ac90a80688077000401b8572802f01a401980170076013c02e897d176600fc9fc80010066005c025803a80bf056c000404f800200ec00b815b06e5012e3b4804a807f00cc00b803b007e01744be8bb3009d017600086cf0fa60dcc2dd8205011606540e9404f809e017408c8769007e00ec00b8033011202341b5861706e600049118fe9023a4a3a02ec04f0076005c019837300af000474283a1033100662ad801880ab00042b785570bba098a027c001002e00ec019804b82da0dca01fc001002e00ec019810b06e500ee1088017800e00cc01f80b1009e005c0d3897b16fa00ec4be8bb315224a14506927f0c96185c3678055009604743084055802e00cc01f80b100c9012e000876902361bec23d8473032e063c0cf8024802f00cc01f804f0d9e00ec2538dd909022fcc29f80af0f1e02c400b856f15220c445bc812680770004019803f007602c402780550096092402b81a704da25f44bd8bb315de27d402e876927f101760008033007e1b3c72786fb08f611cc0c78025162601b40cf91d7141a01f464840578002076c01f404b80021b3c02b8b13038a063c88a8dbb00dd00fe003804f00be37b402e8061034e25f45d99285152203ec025803f1a790186000805d017e0c3a02ec05f1bda00cc00b8a9100ba292415f8ef105f9017602f8ded009e0174124803319c22da4325807d022e49144d0812d11be2224506405f80be01840d3806700c60c3a033c05f00c2019602781a712fa2ecc9fc40638ed2018402f805d009e029c019897d17664a1430b805b00021b5c2f98013066a06440608761028643d2030c1d50065017e00080330ad21b5c067912280bb013c0ce8032809702a47cd804a80b74a4c524405980020c7407e4057850e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h45 h52 h56 h58 h59 h64 h76 h120 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,Z4079,Z1022,Z1022⟩,Z1586,(R u109 Z2309 109)⟩,⟨⟨Z493,Z3385,Z493,Z493⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,(R Z1741 u66 66),Z2436⟩,⟨⟨(R u70 Z677 70),Z3619,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1374 u123 123),(R u6 Z1925 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z863,Z3861,Z863,Z863⟩,Z1496,Z2130,Z2796⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3258 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4097,Z1057,Z1057⟩,Z1623,Z2345⟩,⟨⟨(R u76 Z558 76),Z3446,(R u76 Z558 76),(R u76 Z558 76)⟩,(R u57 Z1235 57),Z1775,Z2469⟩,⟨⟨(R u71 Z720 71),Z3701,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u7 Z1968 7),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z897 u66 66),Z3883,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1519,Z2177,Z2843⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3312 u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4115,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R u76 Z578 76),Z3519,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1281,(R u52 Z1819 52),(R u57 Z2497 57)⟩,⟨⟨(R u76 Z771 76),Z3757,(R u76 Z771 76),(R u76 Z771 76)⟩,(R u76 Z1421 76),Z2005,Z2706⟩,⟨⟨Z935,Z4045,Z935,Z935⟩,Z1538,Z2226,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z440,Z3335,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,(R u109 Z2410 109)⟩,⟨⟨(R u6 Z642 6),Z3579,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1322,(R u109 Z1880 109),Z2537⟩,⟨⟨(R u65 Z821 65),Z3806,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1476 u125 125),(R u57 Z2078 57),(R Z2748 u125 125)⟩,⟨⟨Z972,Z4062,Z972,Z972⟩,Z1564,(R u76 Z2258 76),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z4084,Z1034,Z1034⟩,Z1593,(R u109 Z2317 109)⟩,⟨⟨(R u76 Z503 76),Z3410,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R (R Z1213 u72 72) u120 120),Z4160,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,(R Z1745 u66 66),Z2446⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1379,(R u70 Z1940 70),(R u52 Z2600 52)⟩,⟨⟨Z875,Z3866,Z875,Z875⟩,Z1502,(R Z2142 u58 58),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3263 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4101,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,(R u109 Z2356 109)⟩,⟨⟨(R u76 Z563 76),Z3471,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u121 Z1252 121),Z1783,Z2480⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u76 Z1409 76),(R u7 Z1978 7),(R u52 Z2650 52)⟩,⟨⟨Z905,Z4032,Z905,Z905⟩,Z1525,(R Z2194 u59 59),Z2847⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3317,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,(R (R Z4119 u56 56) u120 120),Z1105,Z1105⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨(R u109 Z610 109),Z3545,(R u109 Z610 109),(R u109 Z610 109)⟩,(R Z1292 u58 58),Z1829,(R u57 Z2505 57)⟩,⟨⟨Z781,Z3762,Z781,Z781⟩,Z1449,Z2038,Z2721⟩,⟨⟨(R Z945 u67 67),Z4049,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1543,Z2234,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u76 Z450 76),Z3351,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1150 71),Z4144,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1715 u2 2),Z2414⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1345 u59 59),(R u109 Z1889 109),Z2547⟩,⟨⟨(R u65 Z830 65),Z3824,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),(R u121 (R u109 Z2096 109) 121),Z2753⟩,⟨⟨Z983,Z4066,Z983,Z983⟩,Z1569,(R u76 Z2262 76),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R Z3232 u59 59) u64 64),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1041,Z4088,Z1041,Z1041⟩,(R Z1612 u64 64),(R (R u109 Z2326 109) u125 125)⟩,⟨⟨(R u76 Z510 76),Z3417,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 Z1220 57),(R (R Z4164 u56 56) u120 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1754,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1386,(R u70 Z1947 70),Z2607⟩,⟨⟨Z882,Z3875,Z882,Z882⟩,Z1510,Z2158,Z2817⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3296,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4106,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,(R u109 Z2360 109)⟩,⟨⟨(R u76 Z567 76),Z3479,(R u76 Z567 76),(R u76 Z567 76)⟩,(R u121 Z1260 121),(R Z1794 u67 67),Z2484⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,(R u76 Z1413 76),(R u71 Z1993 71),(R u52 Z2657 52)⟩,⟨⟨(R Z921 u3 3),Z4036,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1530,(R Z2217 u123 123),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3321,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1681 65),Z2389⟩,⟨⟨(R u109 Z619 109),Z3564,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1303,Z1847,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z795 1),Z3773,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1454,(R (R Z2060 u72 72) u120 120),Z2726⟩,⟨⟨(R Z950 u67 67),Z4053,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1550,Z2250,(R u52 Z3072 52)⟩⟩,⟨⟨⟨Z457,Z3372,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4148,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1721,(R u109 Z2420 109)⟩,⟨⟨(R u70 Z661 70),Z3602,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1349,Z1905,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z837 65),Z3835,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1485,(R u121 Z2104 121),Z2770⟩,⟨⟨(R Z999 u116 116),Z4071,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1573,Z2266,(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z4092,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,Z2340⟩,⟨⟨(R u76 Z554 76),Z3427,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u57 Z1229 57),(R Z1769 u3 3),Z2464⟩,⟨⟨(R u7 Z704 7),Z3675,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1400 u12 12),Z1952,Z2636⟩,⟨⟨(R Z892 u66 66),Z3879,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1514,(R Z2167 u122 122),Z2823⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3303,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4110,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,(R u109 Z2365 109)⟩,⟨⟨(R u76 Z574 76),Z3501,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1270,Z1800,Z2488⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3749,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,(R u76 Z1417 76),(R u71 Z2000 71),(R u52 Z2667 52)⟩,⟨⟨Z928,Z4041,Z928,Z928⟩,Z1534,(R Z2222 u123 123),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z417,Z3327,Z417,Z417⟩,⟨(R u7 Z1127 7),(R (R Z4128 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,Z2401⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,(R Z1318 u122 122),(R Z1851 u116 116),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z806 1),Z3787,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2064,Z2738⟩,⟨⟨(R u52 Z958 52),Z4058,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1559,Z2254,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨Z466,Z3378,Z466,Z466⟩,⟨Z1174,Z4152,Z1174,Z1174⟩,Z1730,Z2425⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1370 u123 123),(R u6 Z1920 6),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z850,Z3854,Z850,Z850⟩,Z1490,Z2117,Z2785⟩,⟨⟨(R Z1003 u116 116),Z4075,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1579,Z2270,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3205 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1025 u5 5),Z4080,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,(R u109 Z2311 109)⟩,⟨⟨(R (R Z495 u3 3) u12 12),Z3386,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨Z1194,Z4157,Z1194,Z1194⟩,(R Z1742 u66 66),Z2439⟩,⟨⟨(R u70 Z679 70),Z3620,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,Z1926,Z2594⟩,⟨⟨(R Z868 u2 2),Z3862,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1497,(R Z2138 u58 58),Z2797⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3259 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),(R (R Z4098 u56 56) u120 120),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1626,Z2346⟩,⟨⟨(R u76 Z560 76),Z3454,(R u76 Z560 76),(R u76 Z560 76)⟩,(R u121 Z1246 121),Z1777,Z2471⟩,⟨⟨(R u71 Z721 71),Z3703,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,(R u7 Z1973 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z898,Z3884,Z898,Z898⟩,Z1520,Z2183,Z2844⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3314 u120 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨(R u76 Z579 76),Z3521,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1283,Z1821,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z772 76),Z3758,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1423,Z2013,Z2707⟩,⟨⟨Z937,Z4046,Z937,Z937⟩,Z1539,Z2228,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3337,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R u71 Z1144 71),Z4141,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,(R u109 Z2411 109)⟩,⟨⟨(R u6 Z644 6),Z3581,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1334,(R u109 Z1883 109),Z2541⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1477 u125 125),(R u57 Z2080 57),(R Z2750 u125 125)⟩,⟨⟨Z978,Z4063,Z978,Z978⟩,Z1565,(R u76 Z2259 76),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3210 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,Z4085,Z1035,Z1035⟩,Z1599,(R u109 Z2320 109)⟩,⟨⟨(R u76 Z504 76),Z3412,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R (R Z1214 u72 72) u120 120),Z4161,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1746,Z2448⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1380,(R u70 Z1941 70),(R u52 Z2601 52)⟩,⟨⟨Z876,Z3868,Z876,Z876⟩,Z1505,Z2152,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3291,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1633,(R u109 Z2357 109)⟩,⟨⟨(R u76 Z564 76),Z3472,(R u76 Z564 76),(R u76 Z564 76)⟩,(R u121 Z1255 121),Z1784,Z2481⟩,⟨⟨(R u71 Z729 71),Z3713,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,Z1979,(R u52 Z2651 52)⟩,⟨⟨Z907,Z4033,Z907,Z907⟩,Z1526,(R Z2195 u59 59),Z2849⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3318,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4120,Z1110,Z1110⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u109 Z613 109),Z3546,(R u109 Z613 109),(R u109 Z613 109)⟩,(R Z1293 u58 58),Z1830,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z784 76),Z3763,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1450,Z2039,Z2722⟩,⟨⟨(R Z947 u67 67),Z4050,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1544,Z2235,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u76 Z451 76),Z3352,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1152 71),Z4145,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1716 u2 2),Z2415⟩,⟨⟨(R u6 Z651 6),Z3595,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1346 u59 59),(R u109 Z1892 109),Z2548⟩,⟨⟨(R u65 Z832 65),Z3825,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u121 Z2098 121),Z2758⟩,⟨⟨Z989,Z4067,Z989,Z989⟩,Z1570,Z2263,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),(R (R Z3233 u59 59) u64 64),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1043,Z4089,Z1043,Z1043⟩,(R Z1613 u64 64),(R (R u109 Z2327 109) u125 125)⟩,⟨⟨Z516,Z3422,Z516,Z516⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1757,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3651,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u70 Z1949 70),(R Z2620 u59 59)⟩,⟨⟨Z884,Z3876,Z884,Z884⟩,Z1511,Z2161,Z2819⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3297,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4107,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,(R u109 Z2361 109)⟩,⟨⟨(R u76 Z568 76),Z3488,(R u76 Z568 76),(R u76 Z568 76)⟩,(R u121 Z1261 121),(R Z1795 u67 67),Z2485⟩,⟨⟨Z739,Z3724,Z739,Z739⟩,Z1414,(R u71 Z1994 71),(R u52 Z2661 52)⟩,⟨⟨(R Z924 u3 3),Z4037,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1531,(R Z2219 u123 123),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3323,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨(R u109 Z622 109),Z3566,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1306,(R Z1848 u116 116),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z798 1),Z3774,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1456,(R (R Z2061 u72 72) u120 120),Z2729⟩,⟨⟨Z951,Z4055,Z951,Z951⟩,Z1552,Z2251,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u76 Z459 76),Z3373,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1158,(R (R Z4149 u56 56) u120 120),Z1158,Z1158⟩,Z1722,(R u109 Z2421 109)⟩,⟨⟨(R u70 Z664 70),Z3603,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1351,(R u6 Z1914 6),Z2573⟩,⟨⟨Z840,Z3837,Z840,Z840⟩,Z1486,(R u121 Z2106 121),Z2771⟩,⟨⟨(R Z1000 u116 116),Z4072,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1575,(R u76 Z2267 76),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z4094,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1618,Z2341⟩,⟨⟨(R u76 Z555 76),Z3441,(R u76 Z555 76),(R u76 Z555 76)⟩,(R u57 Z1231 57),(R Z1770 u3 3),Z2466⟩,⟨⟨(R u7 Z706 7),Z3686,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1402,Z1958,Z2639⟩,⟨⟨(R Z894 u66 66),Z3880,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1516,(R Z2168 u122 122),Z2824⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3306,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2366⟩,⟨⟨(R u76 Z575 76),Z3506,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1272,Z1801,(R u57 Z2490 57)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3750,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,(R u76 Z1418 76),(R u71 Z2002 71),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨Z929,Z4042,Z929,Z929⟩,Z1535,Z2223,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4129,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,(R Z2404 u45 45)⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1319 u122 122),Z1852,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z808 1),Z3789,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,(R u57 Z2067 57),Z2742⟩,⟨⟨(R u52 Z964 52),(R (R Z4059 u56 56) u120 120),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1561,Z2255,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3380,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R (R Z1186 u8 8) u56 56),Z4153,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1731,Z2427⟩,⟨⟨(R u70 Z673 70),Z3614,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1371 u123 123),(R u6 Z1921 6),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z854,Z3858,Z854,Z854⟩,Z1491,Z2121,Z2786⟩,⟨⟨Z1004,Z4076,Z1004,Z1004⟩,Z1581,(R u109 Z2304 109),Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1027 u5 5),Z4082,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1588,(R u109 Z2313 109)⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z3388,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨Z1200,(R (R Z4158 u56 56) u120 120),Z1200,Z1200⟩,(R Z1743 u66 66),Z2440⟩,⟨⟨Z682,Z3623,Z682,Z682⟩,Z1376,(R u70 Z1935 70),(R u52 Z2595 52)⟩,⟨⟨Z872,Z3863,Z872,Z872⟩,Z1499,(R Z2140 u58 58),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3260 u123 123) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1063 6),Z4099,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2348⟩,⟨⟨(R u76 Z561 76),Z3469,(R u76 Z561 76),(R u76 Z561 76)⟩,(R u121 Z1249 121),Z1778,Z2473⟩,⟨⟨(R u71 Z723 71),Z3707,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u76 Z1407 76),(R u7 Z1976 7),(R Z2646 u123 123)⟩,⟨⟨Z900,Z3885,Z900,Z900⟩,Z1522,(R Z2191 u59 59),Z2845⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3315 u120 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4117,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1658 1),Z2372⟩,⟨⟨Z580,Z3522,Z580,Z580⟩,Z1286,Z1826,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z777 76),Z3759,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1428,Z2022,Z2713⟩,⟨⟨Z939,Z4047,Z939,Z939⟩,Z1540,Z2229,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3339,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨(R u71 Z1146 71),Z4142,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1707,(R u109 Z2412 109)⟩,⟨⟨(R u6 Z647 6),Z3589,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1336,Z1884,(R u52 Z2542 52)⟩,⟨⟨(R u65 Z826 65),Z3817,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1478 u125 125),(R Z2086 u45 45),(R Z2751 u125 125)⟩,⟨⟨Z979,Z4064,Z979,Z979⟩,Z1566,Z2260,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,(R (R Z4086 u56 56) u120 120),Z1037,Z1037⟩,(R Z1609 u64 64),(R (R u109 Z2323 109) u125 125)⟩,⟨⟨(R u76 Z506 76),Z3413,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R (R Z1215 u72 72) u120 120),(R (R Z4162 u56 56) u120 120),(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1748,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3641,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1382,(R u70 Z1944 70),(R u52 Z2604 52)⟩,⟨⟨Z878,Z3873,Z878,Z878⟩,Z1508,Z2154,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3293,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1073 6),Z4103,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,(R u109 Z2358 109)⟩,⟨⟨(R u76 Z565 76),Z3473,(R u76 Z565 76),(R u76 Z565 76)⟩,(R u121 Z1257 121),Z1786,Z2482⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u76 Z1411 76),(R u71 Z1988 71),(R u52 Z2655 52)⟩,⟨⟨Z913,Z4034,Z913,Z913⟩,Z1528,Z2201,Z2850⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3319,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z4121,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1676 65),Z2387⟩,⟨⟨(R u109 Z616 109),Z3548,(R u109 Z616 109),(R u109 Z616 109)⟩,(R Z1294 u58 58),Z1832,Z2511⟩,⟨⟨(R Z789 u72 72),Z3767,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1451,Z2042,Z2723⟩,⟨⟨(R Z948 u67 67),Z4051,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1547,Z2237,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z453,Z3353,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4146,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1717 u2 2),Z2418⟩,⟨⟨(R u6 Z653 6),Z3596,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1347 u59 59),(R u109 Z1895 109),(R u52 Z2554 52)⟩,⟨⟨(R u65 Z834 65),Z3830,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,(R u121 Z2100 121),Z2761⟩,⟨⟨Z991,Z4069,Z991,Z991⟩,Z1571,(R u76 Z2264 76),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3234 u59 59) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1045,Z4090,Z1045,Z1045⟩,Z1614,(R (R u109 Z2328 109) u125 125)⟩,⟨⟨Z519,Z3424,Z519,Z519⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1760,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3654,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u70 Z1950 70),Z2632⟩,⟨⟨Z886,Z3877,Z886,Z886⟩,Z1512,(R Z2164 u122 122),Z2820⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3300,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,(R u109 Z2362 109)⟩,⟨⟨(R u76 Z569 76),Z3491,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1263,(R Z1798 u67 67),Z2486⟩,⟨⟨Z749,Z3742,Z749,Z749⟩,(R u76 Z1415 76),(R u71 Z1997 71),(R u52 Z2662 52)⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1532,(R Z2220 u123 123),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3324,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z4126,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨(R u109 Z625 109),Z3568,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1312,(R Z1849 u116 116),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z802 1),Z3776,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,(R (R Z2062 u72 72) u120 120),Z2730⟩,⟨⟨Z952,Z4056,Z952,Z952⟩,Z1553,Z2252,Z3097⟩⟩,⟨⟨⟨(R u76 Z460 76),Z3375,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,Z1725,(R u109 Z2422 109)⟩,⟨⟨(R u70 Z667 70),Z3606,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1353,(R u6 Z1915 6),Z2574⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,Z1487,(R u121 (R u109 Z2107 109) 121),(R Z2776 u56 56)⟩,⟨⟨(R Z1001 u116 116),(R (R Z4073 u56 56) u120 120),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1576,(R u76 Z2268 76),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3247,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1054 u69 69),Z4095,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1620,Z2342⟩,⟨⟨(R u76 Z556 76),Z3443,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u57 Z1232 57),Z1773,Z2467⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u7 Z1965 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z895 u66 66),Z3881,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1517,(R Z2169 u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3309,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4112,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1649 1),Z2367⟩,⟨⟨(R u76 Z576 76),Z3512,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1274,(R u52 Z1805 52),(R u57 Z2493 57)⟩,⟨⟨Z768,Z3754,Z768,Z768⟩,Z1419,(R u71 Z2003 71),Z2700⟩,⟨⟨Z931,Z4043,Z931,Z931⟩,Z1536,Z2224,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z427,Z3331,Z427,Z427⟩,⟨(R u7 Z1130 7),Z4130,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1695,(R Z2406 u45 45)⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),(R (R Z1874 u5 5) u45 45),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z811 1),Z3799,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R u57 Z2072 57),Z2745⟩,⟨⟨(R u52 Z966 52),Z4060,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1562,(R u76 Z2256 76),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨Z474,Z3382,Z474,Z474⟩,⟨(R (R Z1187 u8 8) u56 56),(R (R Z4154 u56 56) u120 120),(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1733,Z2433⟩,⟨⟨(R u70 Z674 70),Z3615,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1372 u123 123),(R u6 Z1923 6),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z856,Z3859,Z856,Z856⟩,Z1492,Z2124,Z2787⟩,⟨⟨Z1011,Z4077,Z1011,Z1011⟩,Z1584,(R u109 Z2306 109),Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3207 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1032,Z4083,Z1032,Z1032⟩,Z1590,(R u109 Z2315 109)⟩,⟨⟨(R u76 Z501 76),Z3390,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1212 u72 72) u120 120),Z4159,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,(R Z1744 u66 66),Z2442⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,Z1377,(R u70 Z1938 70),(R u52 Z2597 52)⟩,⟨⟨Z873,Z3864,Z873,Z873⟩,Z1500,(R Z2141 u58 58),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3262 u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z4100,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1628,(R Z2351 u45 45)⟩,⟨⟨(R u76 Z562 76),Z3470,(R u76 Z562 76),(R u76 Z562 76)⟩,(R u121 Z1251 121),Z1780,Z2477⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1408,(R u7 Z1977 7),(R u52 Z2649 52)⟩,⟨⟨Z902,Z3886,Z902,Z902⟩,Z1523,(R Z2193 u59 59),Z2846⟩⟩,⟨⟨⟨Z391,(R Z3316 u120 120),Z391,Z391⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1661,Z2374⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3524,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1291 u58 58),Z1827,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z778 76),Z3760,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1430,(R (R Z2034 u8 8) u56 56),Z2719⟩,⟨⟨Z942,Z4048,Z942,Z942⟩,Z1541,Z2231,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u76 Z448 76),Z3341,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1148 71),(R (R Z4143 u56 56) u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,Z2413⟩,⟨⟨(R u6 Z648 6),Z3591,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1344 u59 59),(R u109 Z1886 109),(R u52 Z2545 52)⟩,⟨⟨(R u65 Z828 65),Z3823,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),(R u121 Z2093 121),(R Z2752 u125 125)⟩,⟨⟨Z980,Z4065,Z980,Z980⟩,Z1567,Z2261,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3231,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,(R Z1610 u64 64),(R (R u109 Z2325 109) u125 125)⟩,⟨⟨(R u76 Z507 76),Z3415,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1216,(R (R Z4163 u56 56) u120 120),Z1216,Z1216⟩,Z1751,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3642,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1384,(R u70 Z1946 70),Z2606⟩,⟨⟨Z880,Z3874,Z880,Z880⟩,Z1509,Z2156,Z2806⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3294,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4105,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,(R u109 Z2359 109)⟩,⟨⟨(R u76 Z566 76),Z3477,(R u76 Z566 76),(R u76 Z566 76)⟩,(R u121 Z1258 121),Z1789,Z2483⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1412,(R u71 Z1991 71),(R u52 Z2656 52)⟩,⟨⟨Z916,Z4035,Z916,Z916⟩,Z1529,Z2214,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3320,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4122,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z618,Z3563,Z618,Z618⟩,Z1297,(R Z1846 u116 116),(R u121 Z2516 121)⟩,⟨⟨Z792,Z3771,Z792,Z792⟩,Z1453,Z2048,Z2724⟩,⟨⟨(R Z949 u67 67),Z4052,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1549,Z2240,Z3052⟩⟩,⟨⟨⟨Z454,Z3357,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4147,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1720,(R u109 Z2419 109)⟩,⟨⟨Z656,Z3598,Z656,Z656⟩,(R Z1348 u59 59),(R Z1901 u69 69),(R u52 Z2557 52)⟩,⟨⟨(R u65 Z835 65),Z3833,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1483,(R u121 (R u109 Z2102 109) 121),Z2762⟩,⟨⟨Z998,Z4070,Z998,Z998⟩,Z1572,(R u76 Z2265 76),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,Z4091,Z1048,Z1048⟩,Z1616,Z2329⟩,⟨⟨(R Z526 u67 67),Z3425,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1763,Z2462⟩,⟨⟨(R u7 Z703 7),Z3661,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u70 Z1951 70),Z2633⟩,⟨⟨Z889,Z3878,Z889,Z889⟩,Z1513,(R Z2166 u122 122),Z2821⟩⟩,⟨⟨⟨Z368,Z3302,Z368,Z368⟩,⟨(R u70 Z1089 70),(R (R Z4109 u56 56) u120 120),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,(R u109 Z2363 109)⟩,⟨⟨(R u76 Z570 76),Z3498,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1269,Z1799,Z2487⟩,⟨⟨Z755,Z3746,Z755,Z755⟩,Z1416,(R u71 Z1999 71),(R u52 Z2663 52)⟩,⟨⟨Z926,Z4040,Z926,Z926⟩,Z1533,(R Z2221 u123 123),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3325,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1126 7),Z4127,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),Z2399⟩,⟨⟨(R Z627 u69 69),Z3569,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),(R Z1850 u116 116),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,(R (R Z2063 u72 72) u120 120),Z2736⟩,⟨⟨(R u52 Z955 52),Z4057,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1555,(R u76 Z2253 76),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u76 Z463 76),Z3376,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1168,Z4151,Z1168,Z1168⟩,Z1727,(R u109 Z2424 109)⟩,⟨⟨(R u70 Z668 70),Z3611,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R u6 Z1918 6),Z2586⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,Z1488,(R u121 (R u109 Z2109 109) 121),Z2784⟩,⟨⟨(R Z1002 u116 116),Z4074,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1578,(R u76 Z2269 76),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z4096,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1622,Z2343⟩,⟨⟨(R u76 Z557 76),Z3445,(R u76 Z557 76),(R u76 Z557 76)⟩,(R u57 Z1234 57),Z1774,Z2468⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1404 76),(R u7 Z1967 7),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z896 u66 66),Z3882,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1518,Z2170,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3311 u120 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),Z2368⟩,⟨⟨(R u76 Z577 76),Z3517,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1275,(R u52 Z1811 52),(R u57 Z2496 57)⟩,⟨⟨Z769,Z3756,Z769,Z769⟩,(R u76 Z1420 76),(R u71 Z2004 71),Z2704⟩,⟨⟨Z933,(R (R Z4044 u56 56) u120 120),Z933,Z933⟩,Z1537,Z2225,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z431,Z3333,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4131,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1698,(R u109 Z2409 109)⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),Z1879,(R u121 Z2532 121)⟩,⟨⟨Z814,Z3803,Z814,Z814⟩,Z1471,(R u57 Z2074 57),(R Z2747 u125 125)⟩,⟨⟨(R u52 Z967 52),Z4061,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1563,Z2257,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨Z490,Z3384,Z490,Z490⟩,⟨Z1190,Z4155,Z1190,Z1190⟩,Z1736,Z2435⟩,⟨⟨(R u70 Z676 70),Z3616,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),(R u6 Z1924 6),(R Z2592 u122 122)⟩,⟨⟨Z860,Z3860,Z860,Z860⟩,Z1494,Z2126,Z2788⟩,⟨⟨Z1019,Z4078,Z1019,Z1019⟩,Z1585,(R u109 Z2307 109),Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
