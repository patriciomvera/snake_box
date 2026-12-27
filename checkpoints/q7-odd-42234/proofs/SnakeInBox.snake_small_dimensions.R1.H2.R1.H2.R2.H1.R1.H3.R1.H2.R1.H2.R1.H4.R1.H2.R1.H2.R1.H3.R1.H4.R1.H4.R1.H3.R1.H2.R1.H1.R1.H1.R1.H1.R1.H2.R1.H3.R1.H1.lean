import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773485263) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 123709622509769)) (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 14228570166) (lf 128104447402149) (lf 128104447402149)) (lf 111063963566275) (lf 69825498701915)) (node (node (lf 47832446984211) (lf 3162443) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 14362312790) (lf 4228243499) (lf 4228243499)) (lf 128106595147913) (lf 59930162520133)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 105015777091751) (lf 13893198023) (lf 1117020815994978472))) (node (node (node (lf 1597603) (lf 508967238280806448) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 52233044189267)) (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 123157785346106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7822338331541218279556) (lf 123710025195727)) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 101553310987325458780586000) (lf 129758144315562))) (node (node (node (lf 1122439) (lf 2040025) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 102265856147496) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866551) (lf 122060556427466)) (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 1572976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 8265145767599913156766)) (node (node (lf 88520954929289) (lf 1106053) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187603) (lf 16643981424) (lf 3557187603) (lf 3557187603)) (lf 6241755211) (lf 1908841)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 14832836821) (lf 68726792429645))) (node (node (node (lf 237573) (lf 140203706269886) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 12886376500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559201) (lf 12839492374438441746460)) (node (node (lf 99516071190675) (lf 3277117) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 14631469146) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 15101321377)) (node (node (lf 102815008792731) (lf 1572997) (lf 102815008792731) (lf 102815008792731)) (lf 252230719546621972) (lf 15906611405) (lf 66528037642313)) (node (node (lf 123708011454617) (lf 10201735192) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 47834259308566) (lf 62129856897071)))) (node (node (node (node (lf 286739) (lf 1144045712696983758) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 136903762043033)) (node (node (lf 385055) (lf 3178765) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 125356540198966) (lf 128105521160359) (lf 128105521160359)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 84023517546408279781031942) (lf 3342667) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 128107132035209) (lf 468429893160960036)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 104465954168982) (lf 16040714439) (lf 61030076801067))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 14228324376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732696719070564040734) (lf 51133398278171)) (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 12483166266) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172896167501956) (lf 140202833862871)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120410282221763) (lf 468430992672604198)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 123709085573321) (lf 68727060930667))) (node (node (node (lf 1122313) (lf 8389492796) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 117659019165736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 120960977551514)) (node (node (lf 5570256915) (lf 3309863) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 14228717640) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 9371950412022486253726)) (node (node (lf 7969714099905612644488) (lf 1187973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 14832804037) (lf 130307900350637))) (node (node (node (lf 630829) (lf 16711950529) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 117108525703317) (lf 3244351) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 15705210986) (lf 12685025453) (lf 12685025453)) (lf 360328107062231048) (lf 7181475939)) (node (node (lf 120409073885339) (lf 1736837) (lf 120409073885339) (lf 120409073885339)) (lf 12148056213) (lf 5436465223) (lf 136904835916005)) (node (node (lf 8265006124671624741008) (lf 12215001142) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103366643761306) (lf 122610110881943) (lf 61030076833871)))) (node (node (node (node (lf 1204357) (lf 1144045712428351662) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1187952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 851282596235411612) (lf 119311307448473)) (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 136351656640566) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 100615985504407) (lf 3162451) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 14630748250) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 10537361557) (lf 17046741118) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 53331750412365) (lf 486447590205374506))) (node (node (node (lf 1220741) (lf 2040021) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 125354526933016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117051) (lf 423388948615282714)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 13423345736) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 252219172996694036) (lf 3309935) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 106114751783081) (lf 15435956326) (lf 106114751783081) (lf 106114751783081)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 4228112407) (lf 13422362631) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 1008921229322158224) (lf 59930565189677))) (node (node (node (lf 79791760605864921497911300) (lf 69826438225983) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 125357748158536) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579237) (lf 13758980293) (lf 66527500755017)) (node (node (lf 53328528777241) (lf 917511) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115755) (lf 990910679573102740) (lf 130307430383788))) (node (node (node (lf 1679505) (lf 16644833472) (lf 1679505) (lf 1679505)) (node (lf 2066251531580122365960) (lf 128654940913716) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570601027) (lf 1008927827197329612)) (node (node (lf 7822230220957683957892) (lf 3178821) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 17047388286) (lf 15906349229) (lf 15906349229)) (lf 468418346611146760) (lf 6913024067)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680295) (lf 7449731147) (lf 136904835915945)) (node (node (lf 6644080675) (lf 13422362641) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 122060287959190) (lf 69826438291535)))) (node (node (node (node (lf 1335431) (lf 62129856913489) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 1187964) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 9150593986187843240088)) (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 109963645616186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377182403) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3277149) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 128657893703776) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 128108474179749)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 53331750395977) (lf 131407411765419))) (node (node (node (lf 73735) (lf 1745077) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 10201563160) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 122610379350219)) (node (node (lf 1543675923) (lf 3293473) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 15033958496) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 140202699612319)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912512144) (lf 15704391786) (lf 864788446912512144) (lf 864788446912512144)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 10805829783) (lf 14362001415) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 5839151123) (lf 62129722662989))) (node (node (node (lf 7379454313395251101828) (lf 17114718431) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 11275305000) (lf 127005338427555) (lf 127005338427555)) (lf 12953575585) (lf 68725987057741)) (node (node (lf 29139004465171) (lf 3309873) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009381) (lf 136352864600136) (lf 4094009381) (lf 4094009381)) (lf 8486466157489772093574) (lf 53332622835744)) (node (node (lf 50031738707987) (lf 12214902838) (lf 50031738707987) (lf 50031738707987)) (lf 33538930286613) (lf 14832771277) (lf 62129454227497)) (node (node (lf 123705863954585) (lf 1015815) (lf 123705863954585) (lf 123705863954585)) (lf 279255615845777434) (lf 47834326425623) (lf 62129856929871))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750308872) (lf 139650057355316) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570650179) (lf 1008927826794610844)) (node (node (lf 30238650343447) (lf 3162439) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (lf 119311039013063) (lf 106993846205060452603936802)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 279253966913945622) (lf 14027448523) (lf 136904835670185)) (node (node (lf 11208532131) (lf 14362001425) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 123709622509781) (lf 110621361574202983892762670))))) (node (node (node (node (node (lf 286725) (lf 140203773485231) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 15301640209) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 123709622509721)) (node (node (lf 385041) (lf 3178761) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 117659958689846) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 53332690034719)) (node (node (lf 47832447049751) (lf 3195211) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 59930162520101)) (node (node (lf 2214830101) (lf 917509) (lf 2214830101) (lf 2214830101)) (lf 105015777091735) (lf 14966972619) (lf 1925227))) (node (node (node (lf 873787397950718084) (lf 508967238012370992) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 100065759117336) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 52233044189259)) (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 7896026202252887867526) (lf 3342687) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 2214846491) (lf 12080701492) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 101553901283135817486237712) (lf 130857655943338))) (node (node (node (lf 1237127) (lf 16712016089) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 12886278184) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 3162407) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 16644571256) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 9371954918371161194654)) (node (node (lf 119307817394327) (lf 139269) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959873587) (lf 1015920) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 62129454243941)) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594024) (lf 121510599237781) (lf 68726792429613))) (node (node (node (lf 368645) (lf 17114800353) (lf 368645) (lf 368645)) (node (lf 8486322024707362447494) (lf 109963242962996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953526449) (lf 123709890978005)) (node (node (lf 117108257235091) (lf 3309885) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 15034122336) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 15101272225)) (node (node (lf 120407194837147) (lf 13422362629) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 8707854109071898132676) (lf 66528037642281)) (node (node (lf 7084274890716363292816) (lf 11275477032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637226) (lf 51682885550102) (lf 69826572574799)))) (node (node (node (node (lf 548883) (lf 1144045712696983726) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 123709622493385)) (node (node (lf 647199) (lf 3195149) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 126456051843126) (lf 128104447402121) (lf 128104447402121)) (lf 11953832472922519257092) (lf 69825498701903)) (node (node (lf 87421443301523) (lf 3178833) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 128107668906121) (lf 486444291670442020)) (node (node (lf 6241361941) (lf 1015813) (lf 6241361941) (lf 6241361941)) (lf 101167352037526) (lf 16040845519) (lf 495455339820105802))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 117657945423896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405495) (lf 52232909905995)) (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630279) (lf 123710025162911)) (node (node (lf 13745439023113) (lf 3162479) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124826914660876304) (lf 15301836900) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129206375243971) (lf 495453140528185382)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 123709085556937) (lf 62129722712141))) (node (node (node (lf 40134926082057) (lf 8389361724) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 119858042454056) (lf 96218610196643) (lf 96218610196643)) (lf 7084410014100092207262) (lf 122060489179290)) (node (node (lf 3025491222364862709779) (lf 3162411) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288703019) (lf 117661166649416) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 1843297)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 17046683772) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 121510330671253) (lf 130307833233612))) (node (node (node (lf 9887797121271134814212) (lf 17047683296) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 1736816) (lf 15906250925) (lf 15906250925)) (lf 3837283095438648967176) (lf 6778806339)) (node (node (lf 102815008776339) (lf 14362001413) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 6376005711) (lf 128108608659657)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 119311441649815) (lf 61030076833839)))) (node (node (node (node (lf 1335429) (lf 62129856946281) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 16643981329) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864795044384964764) (lf 123709622395033)) (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 12214829110) (lf 128104984289417) (lf 128104984289417)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 118208171548823) (lf 3342675) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 12684861595) (lf 1187847) (lf 12684861595) (lf 12684861595)) (lf 31339772813353) (lf 53331750412361) (lf 495454789460115498))) (node (node (node (lf 1351813) (lf 2039989) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 423388948615217178)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 1736896) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 252215324504653832) (lf 3342703) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 6375596055) (lf 13422878792) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 1008921229187940496) (lf 68726792478797))) (node (node (node (lf 110512261243017) (lf 8523726942) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 12953575613) (lf 53332555816989)) (node (node (lf 84672462880915) (lf 3178801) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 53332622934096)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 14832738507) (lf 66527500754985)) (node (node (lf 10625473221738958618640) (lf 1106032) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205636650) (lf 1761367) (lf 1957999))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325284) (lf 12080513076) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5033746499) (lf 1008927827197329564)) (node (node (lf 1237015) (lf 3195205) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 6913024035)) (node (node (lf 837756402579759250) (lf 15033171973) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680279) (lf 6375989319) (lf 128108608430249)) (node (node (lf 2886000675) (lf 13422960712) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 118761685827734) (lf 69826438291503)))) (node (node (node (node (lf 1597575) (lf 62129856716849) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 17046683665) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 9150593986187843141784)) (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 14228602938) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3342685) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 15033303136) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 15906676933)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 62127843418185) (lf 130857723322570))) (node (node (node (lf 188423) (lf 136354744402100) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 139648178307096) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 122610379350171)) (node (node (lf 1812111379) (lf 3178789) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 15302393956) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 140202699579599)) (node (node (lf 84122774184073) (lf 57349) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 136355146301546) (lf 3691421747) (lf 3691421747)) (lf 1053962173398221003) (lf 127558852591782)) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 6107586627) (lf 62129722662957))) (node (node (node (lf 237585) (lf 17114718399) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 139649252048936) (lf 127005875298467) (lf 127005875298467)) (lf 12953559225) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3178809) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 13422788680) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 53332488618016)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 15906513101) (lf 66527500738633)) (node (node (lf 123708011454623) (lf 1106044) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 52232641372183) (lf 62129856929839))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 102266795671606) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 1826911)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (lf 128107132035271) (lf 1876069)) (node (node (lf 2214830107) (lf 15435874309) (lf 2214830107) (lf 2214830107)) (lf 252231819058266134) (lf 14027448519) (lf 1117020816129425608)) (node (node (lf 11476967587) (lf 14362484822) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 119311441764553) (lf 140203773485287))))) (node (node (node (node (node (lf 548869) (lf 140203773452495) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 15302008932) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 136903762043081)) (node (node (lf 647185) (lf 3211529) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 119858981978166) (lf 128104984289447) (lf 128104984289447)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 84022336846697872777953286) (lf 3244363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (lf 128107668906181) (lf 486445941139456068)) (node (node (lf 4093911069) (lf 1089648) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 16040714443) (lf 61030211084331))) (node (node (node (lf 1089541) (lf 508966138500743216) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 102264782405656) (lf 125906229469349) (lf 125906229469349)) (lf 11732412989545260630046) (lf 52233044189211)) (node (node (lf 1187857) (lf 3162391) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 126456320278586) (lf 58827831861283) (lf 58827831861283)) (lf 8412670170696942895236) (lf 123710025195679)) (node (node (lf 7896026205551489900678) (lf 3228003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672361) (lf 128658162139236) (lf 62125695672361) (lf 62125695672361)) (lf 120410416455883) (lf 495453140528414790)) (node (node (lf 2214846487) (lf 12214255623) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 101553901350691461298487312) (lf 1941613))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 109962437656616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866527) (lf 122060556427418)) (node (node (lf 5570224147) (lf 3211559) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 1572988) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 9371954918371161129118)) (node (node (lf 88520954912905) (lf 1187845) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405347) (lf 17046683760) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 66527500755045)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 14564368581) (lf 110016382146554406048989228))) (node (node (node (lf 368669) (lf 17114800321) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 14228553780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953526433) (lf 123709890977997)) (node (node (lf 117108525670547) (lf 3162431) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 15302557796) (lf 15906218155) (lf 15906218155)) (lf 44535120437257) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 13422862408) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524872212) (lf 1695823) (lf 62129453998121)) (node (node (lf 8264866511433774596240) (lf 12080021521) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637210) (lf 423386199232135190) (lf 69826572574767)))) (node (node (node (node (lf 548899) (lf 1076488969238724782) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 864795044787683500) (lf 123709622493337)) (node (node (lf 647215) (lf 3244301) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 128655075131446) (lf 128105521160357) (lf 128105521160357)) (lf 11953940561512599404548) (lf 69825498701855)) (node (node (lf 100615582834835) (lf 3211601) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 14630649946) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 486445941139210276)) (node (node (lf 6241624093) (lf 1089660) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 495455339820105770))) (node (node (node (lf 565253) (lf 6577340466) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 119856968712216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 12483264570) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 140202833862863)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 139653278580836) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 4228112411) (lf 1572871) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 941365585509941392) (lf 68726792478821))) (node (node (node (lf 79790579942186610048679940) (lf 68726725247036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 119860189937736) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 7315628109) (lf 62129454243913)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 14832803989) (lf 130307833233580))) (node (node (node (lf 1286289) (lf 17047683264) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 125356405981236) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 123709890928845)) (node (node (lf 6641530511650192507012) (lf 3309887) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 16644735096) (lf 12684992677) (lf 12684992677)) (lf 468414498119122952) (lf 6778806307)) (node (node (lf 120407194820755) (lf 14362386518) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 7449747535) (lf 128108608659625)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 122609976533143) (lf 69826438324303)))) (node (node (node (node (lf 1597573) (lf 62129856946257) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 16644186232) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 136904298930329)) (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 128105521160329) (lf 139650191573046) (lf 128105521160329) (lf 128105521160329)) (lf 117111747289283) (lf 69825364451407)) (node (node (lf 118209782161559) (lf 3178845) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 15638241477)) (node (node (lf 14832345243) (lf 1105937) (lf 14832345243) (lf 14832345243)) (lf 31339772813337) (lf 62127843434569) (lf 131407546245323))) (node (node (node (lf 1613957) (lf 1876181) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 10201464856) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372703) (lf 414381199000682522)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 14362869846) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 252219172996694024) (lf 3252619) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 797232803100295312) (lf 15436054630) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 6375858207) (lf 1736711) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 6107619411) (lf 68726792478765))) (node (node (node (lf 6198790635083801870468) (lf 8523726910) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 11275206696) (lf 127005875314855) (lf 127005875314855)) (lf 12953575609) (lf 68725718605901)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 128656283091016) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 53332622934048)) (node (node (lf 32437539397651) (lf 12080685108) (lf 32437539397651) (lf 32437539397651)) (lf 29140480991253) (lf 15906480331) (lf 66528037642341)) (node (node (lf 10625756950164884652048) (lf 16643981319) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 279256166205636634) (lf 52232641470535) (lf 62129856929895))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 3837174991453258285064) (lf 136351522422836) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5570617411) (lf 1008927827197264028)) (node (node (lf 30238247673875) (lf 3227973) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 981871590655615122) (lf 15033475168) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 7449731143) (lf 136904835899593)) (node (node (lf 6644097059) (lf 1736721) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 999917878962077846) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1335443) (lf 508967238281003088) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 17046839422) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 9150593986187708924056)) (node (node (lf 1433759) (lf 3293455) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 117660227125306) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 105784551419033653416149022)) (node (node (lf 118209782210711) (lf 3211615) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 15369543845)) (node (node (lf 14832607389) (lf 11274616839) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 62128917192781) (lf 130857723322538))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 98967321215016) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 3422724115) (lf 3195173) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 15436611686) (lf 129205167022243) (lf 129205167022243)) (lf 98531217821735768159698950) (lf 140202699579551)) (node (node (lf 101715094462613) (lf 1105925) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959857203) (lf 15704490090) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 6107586579) (lf 68727060930637))) (node (node (node (lf 368657) (lf 17114587327) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (lf 106115557105825) (lf 12839366271999406604316)) (node (node (lf 10182728842672787832836) (lf 3178813) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315365933) (lf 139651399532616) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 15101321437)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986916) (lf 14832738501) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 17046683655) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 51682885648454) (lf 69826572574823))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 12886392886) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 47832447000599) (lf 3227975) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 14362214486) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 59930430972003)) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (lf 279253966913847318) (lf 14966989007) (lf 1117020816129425576)) (node (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 11658617006051033448476) (lf 136903762043093) (lf 131407411994831))))) (node (node (node (node (node (lf 286727) (lf 140203773452463) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 15435874321) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 119311441666201)) (node (node (lf 253959) (lf 3227913) (lf 253959) (lf 253959)) (node (lf 101716168335497) (lf 123157516910646) (lf 101716168335497) (lf 101716168335497)) (lf 55530505150531) (lf 69825498701911)) (node (node (lf 84023517438318590189256710) (lf 3293515) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 486445941139456036)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 104465954168998) (lf 14966972615) (lf 59930565173323))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 12886147096) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 51133398278219)) (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 123710025162959)) (node (node (lf 7896026205551422750854) (lf 3309933) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11215841098488869093392) (lf 15301738596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509478091) (lf 495453140528414758)) (node (node (lf 4228128799) (lf 12214919222) (lf 4228128799) (lf 4228128799)) (lf 11511025036863824265240) (lf 114912858317001) (lf 62129722712165))) (node (node (node (lf 1630343) (lf 8389492828) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 14228455464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 3422773267) (lf 3227943) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064422562) (lf 17047224446) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 9371954918370892693662)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 16644014200) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 14564368533) (lf 130307900350669))) (node (node (node (lf 630813) (lf 17114603713) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (lf 12953460897) (lf 123709890977949)) (node (node (lf 99516339658901) (lf 3211583) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 15436775526) (lf 11879686309) (lf 11879686309)) (lf 468418346611163204) (lf 6913040483)) (node (node (lf 120407060603027) (lf 1736709) (lf 120407060603027) (lf 120407060603027)) (lf 12685090997) (lf 5436465227) (lf 66527500509225)) (node (node (lf 8265006124671624773776) (lf 12080783412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844155546) (lf 122610110881991) (lf 69826438324327)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144045712696787118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 917521) (lf 55528894341157) (lf 55528894341157)) (lf 864795044787683484) (lf 136903762026697)) (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 12214730806) (lf 128104447385737) (lf 128104447385737)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 118207768879251) (lf 3342673) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 15906709733)) (node (node (lf 10805813403) (lf 17046683653) (lf 10805813403) (lf 10805813403)) (lf 104465886920854) (lf 1712209) (lf 495455339819909162))) (node (node (node (lf 1122437) (lf 2040037) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 3468402267056396386330)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 128658296356966) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 6375596059) (lf 1572999) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 1008921229322190992) (lf 59930565189709))) (node (node (node (lf 79791760533807327459983364) (lf 2089087) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 53332555817037)) (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 123158724870216) (lf 4094009387) (lf 4094009387)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286643) (lf 14027432139) (lf 62129454243881)) (node (node (lf 53328528793625) (lf 15704580202) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487963) (lf 14295802005) (lf 1067481769849749676))) (node (node (node (lf 1417361) (lf 17047486656) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 126455917625396) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 1736828) (lf 15906218149) (lf 15906218149)) (lf 468418346611163144) (lf 7181492323)) (node (node (lf 120409073901723) (lf 14630469637) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 6375989323) (lf 136904835915977)) (node (node (lf 2885984291) (lf 1573009) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 122060287959238) (lf 69826438324271)))) (node (node (node (node (lf 1204359) (lf 62129856946225) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 1015825) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 136903761928345)) (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 12886425658) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 69825364451359)) (node (node (lf 100615985488019) (lf 3195229) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 15638241445)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 66524279136309) (lf 62128917192783) (lf 131407546245291))) (node (node (node (lf 1105927) (lf 1876149) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 136349643374616) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117047) (lf 423388398255423514)) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 14631305306) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 252219172996677640) (lf 3187075) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 864788446912544912) (lf 139653412798566) (lf 864788446912544912) (lf 864788446912544912)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 10805829787) (lf 1736839) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 5839151171) (lf 68727060930661))) (node (node (node (lf 7379382255801213173892) (lf 8523595838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 136350717116456) (lf 100617059360931) (lf 100617059360931)) (lf 12953575601) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 3244337) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 13422690376) (lf 7315267629) (lf 7315267629)) (lf 8486466154191170060422) (lf 436900847076114464)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 33538930286629) (lf 14027432133) (lf 62129454227529)) (node (node (lf 106113677910169) (lf 16644104312) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 52232641470487) (lf 69826572574827))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325256) (lf 12080611380) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644359235) (lf 995415378645057692)) (node (node (lf 47830433718291) (lf 3342661) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 125358687682646) (lf 3288719403) (lf 3288719403)) (lf 110514274869385) (lf 7181459491)) (node (node (lf 981886983952629915) (lf 15301640197) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945638) (lf 7449862223) (lf 128108474212521)) (node (node (lf 3615787041520735256611) (lf 1736849) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 122060220711062) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1597587) (lf 508967238281003056) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 92369177608216) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 1794139)) (node (node (lf 1695903) (lf 3326223) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 119859250413626) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 6715326495144419672198) (lf 3277151) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 15033401440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 11275395112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 62128917192777) (lf 1071986469458493610))) (node (node (node (lf 581639) (lf 2040041) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 100066832859176) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 5570207763) (lf 3227941) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 15705047146) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 9371954918371161194702)) (node (node (lf 119307280507029) (lf 1089543) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187619) (lf 139653681234026) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 12470404365078690807826) (lf 68727060930605))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 102266661453876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953559217) (lf 12839492372788972978204)) (node (node (lf 86321931657363) (lf 3195197) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 14363033686) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 15101321433)) (node (node (lf 10404369013426501156891) (lf 1572869) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270246767524986900) (lf 15906480325) (lf 57731139051561)) (node (node (lf 123708011454621) (lf 17046757502) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 51682885648406) (lf 62129856897103))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 47830836371475) (lf 3342663) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 136353804124246) (lf 3154468903) (lf 3154468903)) (lf 128107668906183) (lf 57731139264549)) (node (node (lf 4093878299) (lf 15704342533) (lf 4093878299) (lf 4093878299)) (lf 279253416822489110) (lf 16040730831) (lf 1117020816129196200)) (node (node (lf 93469629776035) (lf 15033171985) (lf 93469629776035) (lf 93469629776035)) (lf 11658900734477227884572) (lf 119311441764505) (lf 131407411994799))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e40074b8390ea2e0a637c4b30bb931b604787f5113a24844984c6b8caa195c0354c69926e2402207c47d0aa2129a206c40f00f21032633c255053d319612c873698c70ebc1c34c6196521d5c5a784c915b1317e2ae84a68ebf1d7c62f8a450eb22b4262fc7650eae293a3afc75f164d31761cf8c5b809604da3afcad70ebe295262cc4cb0901312e1df81e1029d301e263873497ef17fc2f94bd784960a72138c96717ae2fa46258bd707222fa4000894b01e609c44b58bf70c22258c41c8953072e2f2c603895697ef2fa4138896b17ae0e44079883912a60e5c4ab8bf712c62f2c6034bf797ae2fa441c8c5912a509c65fb80f30002252c2ff85f309562fa4016802718b6258c276875b04e1316e5eb8be918b30e5c4ab895f072200044a580f300a6053c22c838898af13142fa4c4b929e0e845fbc83912a52f5e6258bf712a613a44ab80f317ae256c61b895e98972fdc4a984e912ae00044a583b112bd311e119873e985b19f436a4c2589561cfa604c41b18312f2e01680270ea22f2a5fbc83912cd2fd6119838a97d3312c4c3406197ea25ea000c0f31896261c00080fd12ae01841d283a3129e254c5f4895e97eb2f844bb4be997f610545f44be5811e10945e9c89b125e23aa4a1c2330e55018600080fd12ae312c4c380fb01e6257c030898f086e00ac0138389071e0ebc119894f04ea1d8c4c148df9272237a030c95f0052009c09b896700c2254c5eb895b186e10ac1d7838f129e08cc5fa875d04e320d44bb406192be01844a1802b004e24ec5fd83a9082a0e2c42b8855183208cc34c81d5116621d444a8bd3011e25ec17e825504e1248e377874b0da312cc392400181e6312c4c3896b00021b444ab895f07462f5c4ad8c3708560ebc1c78967129e08cc4918bf48da3312c4c383a309d300ac0148c488003312c4c384e912ae257c079895307520e2c00083a5129e09544bd8c2d17c22f92000c4e912ae257c079895312d62fec21b898f082a01844a18029004e000449d8857026e06cc368810903aa229449b88b292471d4c3b3892297d715ac6124bd397d610541c7838904660eac5fb894e89d313a44b5492397a625ea274c95f1896261c1ce895301e6251449e8029004e04dc0e684e9131e219c4b9898312ce30a44b185fb178a13142f884c910ba1acc35e897b12de028c4918c09129e0fb41dc833108d130a601680270ec2311a491c23d17ed13a601380291896261c1ce813701f203cc0308943005a24ec491897303aa22cc4c18875112a30a442a88530842023c5fe85730ad618042744c29928624ec6144923909e312c365886a8da300b4013867b0da2259c2f885f70bf612ac274489f924622060478881113d31561f983d498a7167c36c4c518b6a19f43184c4f88f61352626c7f110a5312e418896698930cec1b04c478b3e13c2622c17107d52fa65f4898f188710dc5fd4be997d209544bd88550fba260a620c7dd187f1b9c3924c3d8dce1ca261dc6e718731f743a18726986f10ac1c44c3584aa1cda619c44107c913a6274896298630e441c44c2f89921cd2616c74517c930ae18c80a298531f8c3f2808e984f1a2c36c8c258ada214a611c6010be1308634f85f0915b24dc4564c1f90ae15dc42a4c1d8d76028a457c939115d306e3db8743177d30663438856982f0e2422d83e4982b17742ba885298271f8c4294c118d22215a138c271129d303e3588c0d8a66192a605c67b10a530265ee898a980f25ec602c2550715300e33d8856980310c45ba4bff8d02215a5fec67b0be12fee1d4838897f317e435485f097ef1d4c5fac02b004e09d25f9c6b50bed2fae4a1893b10ae21542bb8bea97e31f4c39b4bef8bf217c25f6c6630c892fae3f9808e97d30eac1c54be78fba21525f2c83712ed2f863738be097c71edc4bb4be1805a00ac3844bdf8d6617da5eec65110952f6e258872497b324d44634bd7867a2f56015802906c12f4e4b18bd189922f125e7c49f0a2d2f36264873a91fb24d447e4bcb896613b25e4c5b50d1e12dc2ee4bc789561cea5e2c5fb0be52f0e19e83f306b92f0637885b710592efe3738706977b1ef43df806a85ef0bdc1534bbb920224dc4784baf8b122eba5dcc8070b12028a5dbc2bd0f452ed637487a70f192ece12787710e752ec637487ad0f152ebe18e80a2975b05a40b8816f175a008c15882b700fe14940514bad82d205bc294852f00fe0ab40514bab8a6a0af40114ba98aaa0b9403f4ba78faa2c5a5d2c5550c912e8e081810116d52e8622286bd10c12e7e06a8360973b0f940e48644973705c43224b99972621825cbc0fd06f12e5611e837697271ae435b80a297231e743d182f10aaa01fa5c7c31903fd2e36401880101452e2e445893911692e2644b8b8780d621e643c888a970b1f543934b8390e6003a5c0c5350f412dfe007806b10e624dc4444b7d8eaa1c1a5bdc895126e242a5bcc53316ef1adc3204b7588020f925b9c41b10a92dc626485ee96df12fc5b6c52f09012dae120824316d3003c04788771272225a5b3c87916cb225c0474b6381aa034a5b0c47d0f352d7e1da814e96bb093c39d4b5b822a17ca5acc2550e752d5e537874b14e52d56573874b15d52d4e53e8b51872e29825a7cb4f16522ccc3a18b40969f2d3c591874b164d2d3e3a2875516612d360b9801100fd) (q (ReplayFast.packedGroup 6 0x3c238dcbab15be26dc4fb83af070e094461b811d014625a4126811b0046132c08a8a2904aa2b9c41e823301e627d44b38d911592015c3a88d8915e21c6c3e985850b161cac39385ef0dce187442a885309022b9436581b5092e20dc53287150e3a2bac1d18aef05420c84199881f104601fc2718179026a2ef45c581d48e370ebc1c3823304aa2b9c61b811d136e27dc12880a31b122bc44b4824d0236008c2658d810e4e1b9c3778ae515d214c43cd871b090136461d7838704aa2d546c84d938ca2211a6c8c3af070e09545738969136e09345d58adf13ee094461b811d0146046c01184cb1b1e08cc6c48af11b021c9a6c7c6e70dde2b9457484931b1b14c42404d81875e36041c34d89936e27dc35d8d889b17162c0e380a297572eac57883af070e09545738233186e03cc6c58ac90ea212cc6b2867b10c21f4c3954d8b875e0e1c12a8b5517562bc41d7838704aa2b9c1268251046630dc07989b713ee25a46c381bf038e045c61983eb10c2008c20284030fa601fc160872b0a56123c25584809b0f26dc4fb80a31b0e362643087d3171a1c9c3778ae89b0f19ec35b85df1b0b16d45704d83904e17825d5c3af070e2eac6c0c2551aff2b9c3ee8aea9afb163c28a4bab875e0e1c12a8ae7049a094461b8b55070e08cc4db89f712d2214c33d869115c21c9c39586e70dde12cc5728ae9159235f4051816f022e0fac5d5864a9afb14cc32581710046124c5b74b9187d60f8c0c98b909af70e441cb8a65080211a2646ca4704a62b9c189831b0466323457887dd1af93236523825315ce0c4c18d82f5046627d44b389b51afa1f7c6bd8adf09661ca42778827105217846468377036201340478d4d110535ee18d83191af621826bec81d0e4e1e94377879d15d135ee3548ae30d662b8433d8cc90ca22bba6bbc7a50f391f36393872b1052176c1bd47cb8f9601f43e6456995de2bac3e98ac913ea26d43a08d77148e1dcc3bb8ae715ca1b9c3db87070e0a1c9440e881f08da15a416983270972234c6bcc93711f135de3a087d3047a2b9c3b587fb15ca2ba43db86e9103e09a43834d758e0e1c34375848a9ae71b9c3ee87269ae321a44328aeb15c62bc46518c190fba10545738d6f84aa0e1a6b6c25518c535ae1a1841b07a935a612d838e9acf131c39d4d658966178a6b1c0fd0bc534be32d8d2f10953586211869b10ad357e21f8bae9abb15a42ee4d5b88b6114c1c34d598b3e1f543a687a91039355e3a287289aab10d40888388985701146154d53867a0cec53d4d5193ae028a6a7c6e70dd22cba6a6c9371129352e23e85389a93218421888709a8f198c4fb492b926e24aa6a2c08f020a226c49788aa9a870cf41ae4d4188820e3a69fc33b172d34f63d688469a771e944234d3984661ca267bc0b5015e12ac2598cf69a6f1d0c3824d358bb613ba699c5fb16e134c641a8a049a5f061436a4d2d8dde1f9c6654d2b867634a641c89e69a4f03cc2fb4d25907a21aa691c01f099e047c2fb4d218fa61e7268fc83913ed347620a88549a37047c68cc0d107c933c667883609a2f08341b04d158e863102662c7d31989343e6878d13940a284450c8d118c9a3382687c06d00e220d433b4d0d8fa62152685ca1510d227ba5e7c0b5015e2f3a684c4b30b3e139a683c67d199134163d38d038dd21c1a1bac3750e5534061bc8ba306ed33fe44c808e99fb12cc2f04cfb811e226c49788b703a531f61d28c7d13c533e600f8171195133de28789f299eb1edc3824cf38f3214e2678c20d13c533be07985e299db16d465d4ceb90ca2852674c64d1095339e42c879a99cb1b9c64a4ce390221e6a65fca11143232fc3268835140a33863db884699bf1f54377872499bb20543694cdb822a2fda66cc20d177d335e241850e99ab1f4c4294cd38fba214a668c269103d333e3d28704999b02d405784c90ede181428a4ccb847a1c9a664c59f0da5331e08a83b1029d33163eb879b1419330e08a814e9983053c4f04cbf80e201b436e8678997b12ac2874cbb81fa177a65cc14f01e6177a65bc7d710a532d620a8856996721944f74cb180d6147c634888898fb02cc0578391073a31f2657c25b0e7d32b612d873a995714e43204ca98a72192a653c7e70e4932963eb8ca38d0e214a650c59f1049327e3f38726993b12243824c9b890a12b42764c998b6e2e0a64bc7ad1091325611e872899271ba43d387550e0921de49c887690eb023c44a887511a60c9a648c3bf13dd2e265c4808e991f12ac2f04c8d81fa1782645c0fd06f532262cf881c990f0cec1bc4c8581b60d7a641c7730e6931c6444806a920328344a280b3015e0294049806f143231c450089f7106220d441c8a15140a279c37487ad108e212432886590cb60fb41fc83f300d627bc4f6888910ea22544808c8307c60a8c16087910f1a07f40fd85710a3e11bc38287410eba0a6c4f14c839326029420a8431143a215442b87ef0fda1a340474c8187e6212a63fc7a9108d31f614f825513d131c663889fb0bf227da63dc86713dd31c663a8c7096cf2d9c4454c7198e2210450a8a0518f31d545084c7198e227cc30589f698e3283450c8c7118ef281463ac83513ed31ce42a841507c531c64c98945014a1ba43d687050e0e211c4248489090a0b640c689f700d620e444489e710ea081c1a98873105a) (ReplayFast.packedGroup 6 0x368c100823305420dec0298b9981fa28a247ccae517562baa284cae51b32048c38d8a81173e11a40e68da515da1c74150829f040214245788aeb0466073426e826713ea259c4da8d7315ce094c5cc8a2901fa0e7409a837b00a220a441588830e12177c2f089370d3211b447c84ba973326dc4fb8d8903ae2b8c0518687098e32dc57487fd0e6914264db89f710ce2bac5778ae30a121edc573870704a61ba44238ae90ca21fec5cc8ae09b4b2b946cc89f712d221a46df8d8e9b332bac6cc83ed17562bba6ccc71b15022e7c3bc8aed15d61dcc5738469039a1c742848d919b222bc2284c469039a219c577850915c51c760248053145203f41ce81348a131edc5df8201136e27dc14b8d990fa6218433d86d50ca22b846d88b9282471c6c5cf85d3136e048c22f850882471c6c5408123106e299419d877701e62e7c2e989b7105e2bb41cb837b04660a7c6d1805308d206e409241238246117c4db8b9f0ba61c6c284cd191b4a049a091cae50a122e7c2e981231bae2bac4db871b173e174c57789690f6e21ac6e080530c2607840a88469019a1c726ebcae50e3626dc4b48aeb15de1edc6df8dc1824a06e46dd4dbf80a60a8414f883303f208bc17682e107c536f61cb837a91af1f744348dd282472b9428480f30e362a045cf85d3136e21945768aeb15de1edc46b8ae71b7a1c1c1008299054208cc0298a2902460e74068837b16ea0cec5324dbd904e1ba42ef8ae90cf6361e3fd886091af1c6c5cf85d315ca2bac57787b70a1226dc39086e71b0e014c09181251b8200746de4509973e174c3b98ae715d6142422f82931b22235c5784d918fba36fc6cc48d78e3626dc68c8aef024e1edc0e38d990a171f4c43045098a123644578450995d61dcc573871b173e174c4db87dd1ba62bbc46b87b7024a071c0dc8ce11b321934284850b0dc9235e575877315ce1c6c54089f512ce014c30988d69ba7328c5714d9195d61dcc573871b173e174c4db8aef0f6e361c0298123187234626c3c6e70e0e080407985d3136e366414b87d3046621840e381271b0e034418983ea973f1c6c5408adf173e2b9c26487731b2220dc417873b0e6a2994576823304a61f4c19d83971b6726dc4fb837b01e617dc6e98c0b15e136464db8adf173e2b9c264877313ee36441988db30bee374c5788c0b1bab1f4c39a4dd390b230726d9cd9108be0cc456f8b9f15ce1dcc264871b136e369c4db89f70c0e014c0898515014615f42f74d9195ca2b7c5cf8ae7099236446d9860515d62bbc43587b70c0221242fa83ed1ba31b8423446058c0a17ca6d9c9f7136e2b7c5cf8ae71b661c6c57589b715de1edc6e84d8b8ee61324302873b0e6a17bc1298d8a9b671dcc264860700a60a7c28a82530be617bc089857d014536465728adf173e2b9c4db89f715d62bbc3db8d911b65374668d8dbb987211a26c8c7730992181c029829f04a6307442c85ee973f2b7c5cf8dbb1b2136b61cb87dd1b960cec42a8423084236b26e5c2410de61c9a6e2c9f712d20fb4202840306ba372c5774dbb905e1c6c54084dd1b8a0c845758dbb15e21f7440f88230a8e373657889f5136a21ac365885310aa2fac2d081b508422dea6ddcaeb08ce0cc43bb89b713ee25a46dd8aef0f4a1ea45748c1d10b22e342fb85f1039605ac26084f30046086438f4dc58eee20dc532871b15020cec4178aed072e37146e68aeb105e2bc43ee886b10a619ec6114dcf8b561b926e6c777105e2bb438d8a81106e29941cb833b13ee25a44338aef1b1e0fb4202840306ba372e03f8201093a372642487a50e3d371e3ef87e117a7023c5e984269b8b181c029814d029e0354233836104020a826e1c7e710a52dee5bd808e9b832b9414c82010e0e36fe3db8aee9b7b02741324dbb86420cc440f87d3183b2e8460e88609b731a044294db7857a0f8a6dac58b014536ce577886713ee30e46c7c3e51b1e11a26d8c31307c5235e3ee86e709ba099c6cc87b90f7635cc6208233048612ac14b82010e12120c236848b0a1e23d42c789351046235c1934daf819e0f925cfcadf173e36426d6c7dd103e208c3df8beb011e225c49c8dab911622f45de821301b60d826d4c20106b92e7e3bb871b150220dc532833b01e62e7c514839506f608cc6d189b71b4d2e7e41b8a650eee181c029882f15da0e5c19d837b04660a7c14e846704022e7c0a84da79a32047c6d2c1bf07c9368e1f6845f1b49367e3d48ae89b232b946c88d9f15be368c5754da586ba080414c4d1b8372118468d4da395e21f7462084ab10d6214c3008da18cf617ba6cfc71b15021b9c56f84dd15d62bbc3db8707040236743e9881f0e4e0c8417c82330ad20a626cecd9710c136663738707103e1c9c1008d989b371acc4304d99864208cc14b4d9795de2bac4338ae30d662b846cac65119c1364656f860510ca2bac57887dd10a619ec2f784ab1881363e0db818f03c9362602981e10c26053a6c1cd830e493606382881d090635c62c7850e98730fb44244bab8f6e21225c5c82f15c91c6e5c58adf0e362bb41d78d70971727dc4db83af186e0e1c128871b15da2194578825515ce09341198969023a046c051802317162b245d5874d15d52eae1d7838704660954573871b15da2194578882f15ca35cc5754b8b8996363c4178aeb18722b9238ec401080a))) (q (ReplayFast.packedGroup 6 0x307619d80fd1b6123a65758aef07da20bc5d58ae490832194578886915c61a1c575859f136e27dc4b488e9004636bc68c88410296073436c48e9899a11fc051879b03ae1e942348321104914262848123159221a45758aef15c6167c4178ae510ef1edc40e45098fa626dc4fb896910ca2bc45758aef0fba2b9c3b887350e6e13442678253049e028c011816b105e0f942848ae48e471a1c34c808f113622544978937116e220c0288133026a036c0ea471d9a4e0dea14ac877001d048e38d8a8102460ee4532833b07820efc514839109ba099c4fa89b5052a2b943bb88e901fa0dec1bc83050e3a2bc4211872310a61a640478aeb15de22546ce89370f7e1ef44698dcd064e208a391c2330fa61c8a38ec12307221c6c54083c115da0ee4532833b077e28a447480fd06f20dec2e9829515ca0f2c4338aeb15de2b8c30c8c1d0e39337632686408e3b0cec07e837906f60c141198ae50eee099c38e8ae70e6e1fec6cf8da68e3b0cec07e837906f60c14572877704ce27d44b389b51b96360c25584b5096e337465d85b916d6069c38e8d7d0db1337642789f512ce1a242138da711ce24e46d54c1d95d6213c119877713ea26d43e98da50e6e2b9a474c12307820efc514871b15020ee4532846307220a54572877715be337419d8267183a2b9c4748aeb09ba2bc45768dcb067627d44b389b515de36b442a82fb1b3a1efc6eecdab064e24e446a4d9d95de20746ce88469baf0dec6d9c72b01e612ac2fa48e990ce2bac57788e915c530763bb84c90e7608cc1298db291d30cec4db89f512ce26d44fb8dcb11d208cc1218c1d1b4e1efc3d48ae9171a06846d58939112e235404783270b2e208a6d5c7bf1b55369e4fa89671bb930764db89f7183a218418f86b305762b845748d978ca231fa474cdcb109e0f2c4b389b506f61c9c1bb872b036203d437884ab001e21ec49a8db311d20bd42134cdd8e7a2bc46cb8aea8e7b1f4c433886115d62bbc571867b0d662b843288cdd108d0a56091839107821c6c54083b914ca0cec1df8a2909ba099c14a8dd701fa0dec1bc83050e7a377c6d38aea9bbf27d44b3886715d62bbc57187b71bbb207c40e88490b3a0fec1fc8ddb864e21e6035887911a91cf611980fd0fa6376c578872390a2178c25587230e79376e4fa896710ce21845758aef15c619ec3db8cbb104e376a6ebcdd715d5376e42488470e0a0fec1fc8dd98cb211c4035848b111a23d649a88f49baf2b7c14a812307821c6c54084dd1b022bc46cb8da795de1edc40e8ce11b3b15146e64d978fa61f746178ae69b030e4438d8a810772299419d826713ea259c4338aef15c61edc6ce87d31092207c40e83fb07f21674620c06b111624e446a83270ad30bec17c8376852b048c1c883c10e362a041dc8a6506760efc51483cb0ee60a545738aeb0dce15a407e837b06f236045788c410fba214c2ea882c9b03174c37389f5136a213c4338da515de18646c187b7095636022b4caeb0ee62b9c091871b08b60efc4db8adf0ad22bc462087dd0956302c6d385f6918f0aec1f1456995be1dcc57386e70e362a0426e89b713ee231c60e87d30e4e090c2b448c795be1dcc57386e70e362a0426e82f51b2e21843e985690e4d22661f683e286fb1a6c428808f06fa0de444c8345126a231c12348f3927223ca6dfc7d30e6e1cd411984ab06f620ac2f04d998ef236fa5cfc7d310a22e7a6c4c4ab0bc52e7e2f184ab0e712dee0fd822e91af014c0a345098f6e30e2091c1230e362a045cf84dd04ce27d44b389b50a120c84198846708be2bac46b8ae50eee20dc532833b105e2bb41cb8b7b15e2362451480fd06f608cc5778dad15ce1cdc3e9881f10461ef46e64d89906e299438d8a8115da0e5c6c48d9896f71c6c5408b9f0246142446b8ae506620ccc22f882f15da174c41b8a65072e0cec575846706420f2c4fa8967136a213c4338aef15c63664514861901fa0dec1bc830516f61c740e881cf084e239c47689391242222c44e8bbd011e207c6e0c56d10492dee119884f0eee0f2c4fa89b5053a08646e08ae70e6e1fec5bd4dc19b4a208c6c1858f095614526d2cdc70e4606d42f14d999502299419d8777136e27dc4b48053028e03541b08201053a36441328daf003e124c26180f10a221cd403d857f0b5d36460fe83e296f70b041f148d78a122bac19883210e362a045cf84dd13ea26d46c888d7145203f46cc8af11b4a1b2c57787b719c2209440f8d610a8a2fac2d087e516f536966e987dd1b4a2b9a6ccc8671b322b8a46bc71b15022e7c09185091b22235c5758331064236245718d9910d536be6d780229b4b2b8c3438dd30bc61f4c5f8c4ab0e69235e575846710ca21a45788ae311ae2b9c6d28a291b822fc46514dc181fa08cc4198a65067636c61ca837a9b4b014c30b814e9b231424575833106421dcc1498ae71b4a2b8c4338d909b4b36446ccc9b713ee2bbc3db881f0fa621845c98d739b262b82284c71b15022e7c2848777106e299419d8d9907da11844178d729b470cec6d482a09b331c6c5408509106e299419d8777173e27d44b389f712d211a40e6882f15da0e5c38e82a1053e0804111823306ba0d841bd818901fa040451480dd03ba228403f89350a7a223403583f915dd1cf639e8ae68a1314241f688f915dd35ce5768d7b06ba) (q (ReplayFast.packedGroup 6 0x22426d4c3e3057a224439a4da78e8226dc4fb89690e6e1cd46c88d811123131c26188909a9b048c4098d4d07da21245774d4d8fa6048c3a0871b1502349c57887dd15ce35346d38adf1b560e441df8da9145136ae09187d31a4e2bc43ee8ae71a9a21a4576875515ca1d046d38adf0e362a04234883703c2299451483971b5303f46df4d4d9a4e21ac0918741136e27dc1e084690e6e1cd41298d4d1b032b243ab8b8a9a9b131c05181b707c9349e0918741136e27dc4328aed16aa1d8456488610e6e1cd412984c7014631ae0e183e4977b16d456f4b8d8316212a5b3cd4d011d048e0918aea912b13bc278846d0919222632d884187f6212a39ec849108e0fec1fc865900d51426184830706ed138621181798d1a215a091c71b1502142457681231592099c4fa8967136a05e41c883bf077228a4532833b0e7a222456f80fd06f20dec2108423046622543658aef17a6138442988410d322d9c5de44e18846108407e826713ea26d43ee87e315ce023c5cf889b0eda24bc57288b70f6e0754270489581fa2b8c6e986870fa61f742f18c2515cd222639e850902462b240bc83bf14521c6c54083b914ca0cec1c8826713ea259c4da887915de2e3442a8421084621043df8bd3177a222444589371272225446a808f064e16544114bd381b60fec1af4b8d87721f746d38ae70eda20ea43cc84f10d51cf60918ac902f20efc514871b15020ee4532833b07220f2c4fa89b515e2219c571859f0e7a2b7c07e837906f60c1443c86890d0a2f4a43cc6d90bc6073c2578bd28e7b048c564886715c6167c0bc83bf0a1218745778a290e362a041dc8a6506760e4413389f512ce360439e8d271046207443082d70f522ba43fd8ae71bae372c1218ddc82f31c6c540850915da099c4fa8967136a2e34578887915be05e45778d6110aa214c2108699011e225c44a8939126e222c4698dab0f6e2ef4572883714ca1f3619d839706fb0fec6d6884a82f31c6c540850915da048c564887915be2e3457887cd13ea259c4da89f712d21f4c3f287e30fae2ba463586cb15de358404788971272222c48b837d06420ccc6d787a50f6e2ef43cd8ae502f220dc03f8a650aa20cec1cb83fb1b521c7a6d7c9f512ce21244128847031a166c32e806b0d2216d416c83f90bba299426f88370e1a2b921bec9f50fc626d43f2871b1502142457681231ac2023c44b893911161f744b3837d03c211a46bd83ed080221244258a65177a0cec6d6c18b06bd0df613389b713ea26d44fb89691452015c07e839d053e0df41198cbb10560dea635cb8d0a1221aa43cc87915dd224644880a2923f20dc57248798f9a2e34578850910d6369c36585d315da1c6c54081231592099c4db89f512ce26d46d687b70f7e2b9441b8a6506760e5c42a88530842108c43c86e10642208c2ca808f112e226c49c892f1116247c5de869d07f631ac42548798cf61edc57287a513ea259c4fb896907da1014201884b10f20d7403f864d03e20804416871f0c4215443208ae09b5b1f345c68af10a1221ac6d3871b1b5a0c8440f4dad936e30e43704da7936e27dc4b487d30fba2b9c39a873709a2133c129824f0146008c35581db02d604640e547cd8f9a2bba448cc8d07c921e63df884b06ba0d7c109818b118222445de48419092207442083fb07f2166c43c4b9380d6224649088908f9b14245c6886b15e22bb438d8a8102462b2413389f512ce26d45c98adf1ac2369c42a885308421a640478895126e234c6d587b715ca20dc3b68a6515ce0cec1cb84b317821f345d18d829b57212440f82d5064d369e6b086cb04ce27d44da87d30fca1f743f18ae7011e1db444b889b15ca24e449787b7122e22dc424884707da06340ea84e1145207842348321050a209439f859b095619746d2c6911a3716d42ee44e181fa0e7409a837d0bc6177c27088270e092e4e2848b8d15e221ac5c98d1b0642119c22f82931b4a1db457287b7103d36962848aed0e362a04091826713ea259c4da896915ce1dec37d883714ca36b451486031896054468c882310a603c42c7867b1b3f066c3724d1b8a122e34578886b17262bb438d8a8104ce26dc4fa89670dc20fb4200846114ca35ec19d884910960d741af87b70f7e062c5728bbd0eda223457389351b9622fc1094b938e3626dc4fb89690fa61f743eb8ae715d21db45c986e106620a1439f84d1099e028c5c883e5057a32360b580229727100441d46e188d21b8437181e11a3617c25c6c71b1502048c564886715de2b8c5c68adf1726167c4fa8967136a1f4c40e87a915d21fec57384b30e561c946c188270de217743428ba297271c6c540850915da048c564859f04ce26dc4fb88610cf6332436c8651039a2b845c9833108d235ec1f68c8d063e0aec6cecae91afb1ea44244b8d8e362a042848aed02462b24571859f04ce26dc4fa896713ee349c43087d3103a208c3d487b70f7e1ef41908ae915ca1fec5c6883715ce29946e5833b072e35f41f6835d06be084c4608921112201ac32d81830db535f623481d7037218742f84d278cf61acc6648c1d8ca22b82474c83714c9210640f884907f20c9a284c50915be21944348af115c6328c4328af10a122b7c0918ac915d61c6c54083c10fa61f743eb8ae715d21dc439a87370466094c127883314ca307451488e91081) (ReplayFast.packedGroup 6 0x26bc01149a3934e008a4cfc9db0045266e4e18022932f275c011499593be008a49ec9cf004524e64d98022926f268c01149359336008a497c9cb004524964e380229243267c01149179356008a489c9bf004524464cb8022920f265401140998132008a04bc0970045011e0238022808b011401140418082008a01bc037004523be49e80228137026c01140438086008a035c8ef00d5003e477800e811f2484047487d924221f2481c921120d22e649088b8911f24bc447487f925e21fa37cc9350df121ee49a887a917f24d445f48a9926a22a2450c9351141221e49a888691cb24e448b48cd9272240a465c939119922f649c88bc8b7f24dc2df48c3926e2392452c9371195227649b88c2913724dc45246f9924a1be22dfc9110b7d224e48985be811f2274047488f9136023a035c89300d52236446806a90ff223c035400f90fe003a43ec87d001d21ee43d800e9aab1f746e34ba380762e8a5b5c03d16d5348e00d8d2290e700ac4394d4b8dce355a491c7d51245305e2208c1699bb011c6af4cd98762355262fc74919b113a61cb84e89773011c5dc41078076041a194c0ab06510cae055832a83a702a40e941d58152075206ec02901b90c9e0558326842300ac10842138056084a084c03b0211041601d8104848f00f41234245807a0912124c03d049112e601f84b8897b00fc25e44bb807e12ea245c02d09151236016848c8b4302b42d0404f804e013a026c0270099169605685a48b4702b42d14051804e01425bdc2e116f5313e0238c4e8b6700d462f45b1816a16c226dc04709b5134e02384d289af011c26b44d9808e136226ac04709a9129601a84a480b3010402c45af816a16ca2d6c0b50b5d0ce605a85ac81db00c407640ef806203ba078c03101e10cd6059833485ef02cc19c41e38162078a0f4c0b103d10156020805480af010402b42cb85960bda0f2c0b103c92ebe0238bae823f010c08f412180860482092c0430249098e022826284bf011412f41278086049a250c03509410cde0598336846300cc11841e78162079a132c04504c909860228260894f00d425344a3806a128a254c035095108be019822e845700cc115422d806608b2114c033045132362a88d4a881f00d420748738dce1bc4379800f042621cc49b88ba975b067433c889780fa104a445c053029d1c6e29987a08c8f169c287460589a21cfa13fc5330f35048e091860515da09fc2188af108562a0420a86470eda20dc6c58a65067621543e9873704660dda323caeb024610c457884150e362b8c42a8123082a26dc4fb842d085e028c2188af104fe2b9457787b70fa61f5c574888b108e215c6ea864d0cf6191a445c27f024610c45788aef08aa1814229842b136e27dc216842f0146105442388570c9a19ec44586478b0213443d18adf07c21a44323488b8cf61cfc140888b15be1a4457088918a661902445c9b70bde17dc301811f019a0dac41d471b95d6048c2188af1082a1c6c42a47238a661ff43cd471b824610c457889b713ee10b421780a3082a1c8c3eb8ae90fa6105442b86810e351e5e2998cdc8c0b20bc4348ae3024610c45788aeb15de09fc3b889b713ee10b421780a3082a2b943db860515921d5c2cf87968c8f191c5704797903a30646ea84d115bd181620a89b713ee1814391cc1915bd1c6e5708533181e0f843d146e18a66163213fcae7024610c45788aeb0fba3472091c27f1592048c3708d8f15d91b8613f8ac902462e2c3ab8aea84ff09fc091845f1b021c6c5408aed08c235ec3708ae50802299419d87411b891b86576875515d50a1e30085ee84ff225c6c08aed02462bac3aa8ae504fe1d044db89f712d22eb443382870dc20cc41998d9d07ca0f8c391880f0582093c6b347238f2e1ff415e871f0146124c6464287877229941df8a2915e21c6c5408aed02462bac3aa8ae51b16225c13f888b0e82369c1f283e31122203c2d484c71ace0a1c28a86010e4522461dc8a65077e28a444b827f11161c6c54089b713ee25a43fe82bd014622440e181bf0bee1c8a6d3c31707c51b864338af11b022bb438d8a811b16222c4db883708d229940f08a290dc21c8e26e826713ea259c4da8adf01fa214c34d87231b47108442a4d9d843209ec448873a975b2b8c6c08aeb10d6225c13f89b713ee25a43fd880715de2ba45d68c7e9b0321944348af111162b8c4fb89b7112e18146c04bad8c9a194457083e507c62eb40b78db50c8136660298150978f08cc5e34d8199462b7a13fc12304fe0cc422f8aeb112e360456487611b4e2bb26c0c969136e048c3a0889704fe117c6c0489795d6048c5738b550e862e2c576427f8246225c576827f1592363e3b08aea9b170e5c4744d2782de0f9213fc71b1502225c576812313ee25a46938401080a116c230840314ca35ec03f8aed16aa2bbc1f6874115d61d545728d9d093a0fb43e3871f0e6e09fc6d14d279a4e048c4b489b70e8236064fb873704a636aa6a6c69115c1349e44b8aed16aa048a47cc2a30f19225e0918aeb1b022bbc1e0886913ee25a44178d991b1e0fb447c46059b161324302488b9a4e2baa39ec8890fda023c44b893911161cf43da87b300d5349e3e981230e8226dc4fb89691a9a0cc422f8d2715e21f743eb8ae715d2369c57687611b522b226d7c493090136ae39b87351b22)))) (q (q (ReplayFast.packedGroup 6 0xd8a784ce9d1d993c1e15187d30fca0aa44688b930f3a282a6fdc0ad1bf53c161eb820305513c0e7108cfb0db13c061f98c811112212432c87c318e13bfe0a6814f032e079a77ec5b510593bee7798aee9df3398c08b83889d3b0e7c6428e9c9def073c5c44ef58af616b2779c83110d53ba677486409de3165c2904eeb8ca63baa777cb3b0dd22ca270bc6d50da606940e9859d1c2d3bb62cf8cc9030e1b623d5c59b0f56207262ec04b18ba04d406b81089dd7055c3184ee983861922773c6d90a8a1b52772c76700963b2a771c25d0e7d3b8607b82950b6e20b423b85dc9dbf064406780ec89e320d459544bd809613bc25e84f09c4b00fc01c8e2513613b7606e83609db30cf476c4edb8ed630ba76bcecd1dae15145c34ed987e236b276bc8511d9a20742a68b869dab0aa41ec4ed3855207cc13a4c85867a0fc46424ed187a60a8c3ce4ecf815a02a436d42d187ea212416883d29c571f947154ecd883e10745b24ecb97d615d42774ec98f8626ba717c3431c5d3b1e4f380170036006449b4ec587aa189442b4ec3906a2b8a760c651190106ae0d580c102b93afe0d881a702693af637387490e113a7e0d68e9e9d770fcc5788e5b1d7320d45964eb78cba21fc48c491b8a9a197448d83ef00d53ad600c89209d6700644ca44e989d2255a758c857136a27d44b383038d161a34640865907de2e1c5b28855067a0fcc18183d29143228406e45998cb21662757c5e30bba03140824ead817216e42ef4eab970e2d943458e7317d63aa632c8e190db13a9e0148027000204ca74bca8114523a5c56f4ea5822a0532751c5b90182177a750c3b11c693a7e19e83ef06be21fc05d88b102b93a761f78b869d3720d45944e99905e2c523c4c78905513a5e3048e40982b1a6460a4e958aea1772749c69918993a463e08b7e9d1f0aa41eb4e738d1639ca746c6e914e13a2e53987dd14dd3a265388e878fae29ca742c4c90e7d3a0e37686eb05293a0658d87d7163139fe0fe82be97fb03cc5fe4e7d822a39ee30384c90be539e612d84d11cc539de0a986449ceb0bf418382729c370de42848e1b020d39ce5f586d29ce31f7455e4e6f964e1f5c5924e6d957e39ae3eb8ac09cd31ba457d4e67903e20741918dfa9ccb0acc3ce4e638036005c0224e61809609da72fc04b09e139763dc859d1039396e1068d429cb308343864e5796861f7459a4e558b063232729c6f10de62da2728c3a107df0cf41f74e4f8fba2dca726c5670a41392e2de887a897b11b425e4e498b3e1f5c40e4e47940e27245c44e458ece2b42721c5ff1c8304542f84e3f8dea38f62dd882c9c7708ec11b8b689c73193c2ccc5990da538de6998bd1185e162c0e386c49c6b04541c443ef87de08241ae4e3384f209dc0f682489c632ce42cf8ad49c5f106c1bc4e2d89321202715c323104538a620f841d1711389e374882c82b305645bf48a191422232712c59f09dd388e06086369c4302b405486d89c3f1b9c3748aa50ff62a9a4fec9fd0036005c00c89129c3b0cf44164e119c22056a0bdc1a5018205ec0ad4e1b915233fa70cc1d31c2f21fc45b4e158dce20b2709ca690cfa299a708c8af16c9383e2da85de9c1b290c1d08a609c17382c1cd83a114b9382e51e8397147d38267048e0b160a1a4457a4e0b8d021a1c5794e0996422c0c33e8b129c0f0d0c1bb4e05855e1e7a701c6bb0d7a006a700c57d0b0e14526ffca430eb22b026fec2bd172137ee2ce8597171137e657d8afd15f21f543c64df79bee28fc1d28a229bef0e741cd8a1e9beb2a343d68a889be70e94025827883cb06f40f24df1862e0c6c0ff4def84b21cfa6f6c0a10b061e8c4db82be9bd7161c2c184809bd3011c02185f29bcf071c0924de58afa16c26f1c58709b5327e3778c9e9ba7374c59f87ad165937866da8a8f196e2a326efcb3f168a2cdc6eec7d50f15375e0e181729ba72cfc6df8b2c9b9b353c6e3c7ad0e09371649e89251b7f1ba43824d9d9b3a2ce43d68b269b6b106c42b4db18b3e012c2774ce5965a296c59b8ce515291b0e04e86c68d7f1b0c04f86be9b57071c0904da98922143a5d3cba71631369e3ac87631651016605780589b3b1ea43db8b249b1f295c5558a7513862ca26c5cb150ca22c1a6c0ca891386297265fca2d01fa2a124dfccbf0cd226fa6bdc11b0711359e4898651132d357e23e84951395355e640884716f71edc53649df8e6e1cfc27f878093b700c401a85d093af01ec0b949d3808e011439f49cf905a1ca42ec837a93971e6c4db87d0938f2a444ca81fd070d26ce0fd89b2938708345e149bf8c7219ac4db807e937714d424049b78f360b943d149b385c208a24d7c20b177d008e4c28022935725b44d749a792d226aa4d1c961134d267e4ac89a2933726344cf499792ea266a4cac989132d25c64c88994927b260449e493992ca24e249bc955126d24d64a68934925f25f4497492592f22492490c9511241245e4ae8916922725c448940a39292028a488c9491221241e4a38906808300bc0204037927e00da477c02511dd25060198b7a80b300bc02c4055805e015202bc02f00ad013e053804e809b029c0264051814e0142027c039009d013601c804c80a300e402840a39282028a00dc01b0145006600c80a2802f005c051402393a6008a4d7c9bb004526ae4db8022934f) (q (ReplayFast.packedGroup 6 0xd7a7b1c77700a6144a5c2c6ef17091c4e38987190ac53d8600c801b00853d7e0f081509eb31a546264f0b906a2aea783c69510a522ae06680ec902f22ac3c288169d3f07bc16682a89d1f1d5452741f183e2084a40bca5507e621243db8a4f106a291a3c2c8ab13ce205c3c24e5b906226d25c5c869156d249e3db8824902f205c1f988490f6e20bc4348aba923720c45c5481790d22b023c2c8ab13ce205c3c28d8f07e60cf41d08763190221247958f0b06ba3b8476c87a50f7a1ea4101891b07a63c1c42a491b9db20cf41f98f0b10a23c246388e9f114a1894747478587e60cf43658b4113a2260c50783a11cb6394464088491db215345c989270f8a246c1e9878510a9246e64083f3109215341d08ed91c521a5448d481791563d6442b88170742363e57683f3106a2eac59448178796205c6c78f5d906a2bb240bc9c310a6205c5018f5b906a27d27acc3f316820e8472d8b271eaf20d457548178fc61f741f7833d17aa107420d83f30ec632044248ed90f7a205c4468e2917b200e4719447788ee2e0a7aac6550cae38a27a9c4f508f6128a7a8c7591e95227e44f869c915722ac5624f4f88fe160426948ab91563d3643489e69e9708346824f4590a632dc3ee8b2e915722ac52c4f41807200f44e2820d04e93c2605680ab10453b8620e8f3c9dab3a0c4164cc783c2180c6634ed39106013a6c6c27904ea0be41944c5d8f4e1c12455c9e71da622ac436498d8c063902455c059067a276450b8b4716862b6c1d083ef1156263451c81e118ba2c043018cc71526106c1bc8e0716e608d460f81b3060e1f5c0478e1b11a2030476a4c5d9472078433d83a116861d8c3488b1118ba21543eb8b3d15de183433186410dca14cc296833898bb1a445888a3903c219ec19e8415083621445498aef0762183433181510dca03542c78f4b06bd26361d083ef0ec6262c50b89d90d96012c6428c5d160234d44c688550fca36345774e9d916e07526c6c04b0cf617e42f785f1095603cc27781350b3606a47844d3597d615cc2774c5d990a012c1f7869b0d32263442a87e5111e2d9445b8e9d03aa166c69a8134931b2144714859b103a152c72f48ab95b62d0c5a3898b142e276402c86cb10ae36d44298cb7083e107454987d30fba1f8c4478b65115622dc62e8a3903c20ec44c68b010c06330a4c6ca3915262cd450b841d13b2107c44788ab167a016475784ab0e7e1cd412e825b0f022bbc50c898d0c1a05440a780e30222266c73184991b1931763b183a1067a012c6428e9d03aa166c09a8c5d09de3b842ec8203105a07d413a4ed393ce3d04769886c9e7f0e845614ed38cf62d1c5a183a10ec63d1460f88550fa61f5c3ee87e5166a3cfc51c86131da62c04264873f0bea08cc08a8e0715253b4e72883a1142e276433d84dd067a1a6c3488cff16ca2c4444388cb009e2bbc33188350c8a2cac0a9820d1da60f6279fc67b1e7e2c046998aee9e7f0e843b1898b142e276419e869b16ca3cfc74e4f458cf6106c5498f451472184c7a68e4116013d3620d8a9314720ec430981e110a210543b183a10cf61a445888aef0cc620d43728b2b0b1e396c7a5c82307da0c842344f459ca21d8c1d0898b142e276419e8c851e8a2cd47a585731a2a3d227a2c3a1190a39443b1898b142e276419e8f451e973b347148f3f9e7e3d265958f47906a2bba7a2c67b0d322c047a1c60116e13d0642b8ac510a61f4c20e841b083e105426e833d13b2285c5a38b4315260e843b187dd0fc62cd47668cff110e2f647a08a39009e078430983b11c660c8423483ed1cb60d7c59580d50ed6052c39b8735021a096c261899a9e831d8c1d0898b142e276419e8e9d1e7e2cac3b587370e6a08cc2558f411db62c027a0c3a1067a17742f188271dc2080c0fb83cd06b93cfe10687b906c21c1c06b8e829e7712cc78fc725104e17724f3cf1f1d7629e44f289a112a629ac53989e70d1a1a2c79d8f391e7b1f9442a4f3b8d161a344f289a112a6107479ccb671e6f3cac7998c711e6b19643de88469e67196c1fb884a93cf3aec53c89e710ad3bde2cf8cc90b321b6432d8ef693cf3aec53c89e710a53cbe47a888c93cf3aec53c8a6b1e3e21ac4378a731e5e279a798c32510493cbe20e841f134227943f18b6712a63cac796cd2f0b3231c2795c3f51df31efc42449e794c6215c20a841b14ba0ecc42989e712aa1f4c3ee8a6f0ede1cdc39a825b04ba130c2638ef900893ca61fa88488f6b1ed44244f27825a09da792ca6d1e4720d45324f21895617ba78fcebb14ed3c7637982370e4d3c4623e85510945082e4798b87041635d275dc3031e220fcc5a28ebb17562cb275dca5b1d7620bc5a44ebb87423aea78dc4b309cd3c66443888c9e2f1b4c0d486da9e2b16742a5881c9e2712b47874f1186062d2a784ce9d16c93c163738b369df70bec13b4e998a923962181c30316360c0c4358b1f07e621243db8e989d3f2e4c46883f3067a3a7a758c7bd10390c0e1818ef3148d3a5e193882486073bec4358ef31e0a0c0c42b86870cf63a5c1c988891d610c0e42b839f13ea22244b389b506053c1620d8f050cf61a1c74b89f5136a3204345865912ce3c22782c88907e63204424865912ce27d44da8aeb0f7e304c7144e9f97863a7c7824f0f8b6e1772786c3250f7e207a785c0290056) (ReplayFast.packedGroup 6 0x2e0c5c380b906f23da420a8eab16ca0f8c1f289750aca0aec0f0860d014606fc0a440bf92b20e5c41e82d1079611dc4c88947127e00d401880150026009400882670c2a25243268f5f12ca3b144ba86590cb619444d388350ba225e43ad8f7f09c231c4456815f017e253475585ff084230644b640bf928e25d432d80250cb2004c0088015134e20d44bc8f7f00d622346388b870c9a00d401885d10ca22594094861b0ba63f3c05f8009001a224a05fc33b128e24fc01285bf017e21ec238847509ce13b42c9812b1fb516fe41388c50ca20cec4a3893f06be211438284850b7e03d41bd8f6902622d9412386cf18993f3e19d893f004a20b47bb86eb170603d406b80ca9d8b252423b89910c2a25647628fdd1f9e25a27edcf6916c93f3e7af896504ce005400980110c1a24d47e789849d8b19347624ef987f23be27e7c76106760e5c7ed8bd3128e24fc01287b71efe3f3c3f1850916ca2d9c5c388d31fc7151474b4fdb884603e41bc4fcf8ec2251c49f802510a6215440e81b5084216542cd8b889ebf193400a80130022008c7af8fcf1d893f561df8f009d8b00d40188015002600447624fcf8c1625a27afc64d072e0cec01a8031002a004c0088975134e20d42e889790c2217ec26f893512da25f434380fd0ee6214c42b837b04662e7a4a4c615002a004c0088fd5004523861ff887f11c10b461688615802a004c008899a85a325744a4895908ee3f4436589910c2a0b42762c5d1134d0b461f9841b0686251c012884919020b447628ed90a9a3ada780c031005e3d7a30ac031005e0e441ca8397129a262430a8f5e929311dc4c8895d12b2005400980111f9e24dc00880150026106c4ba83f30686251c01289a7106220d44ca8979072e325c78088a506ba0f4c42a85091d3d11de23b885d0022004c00a899b08ee219c4328975132a008c4a4861f0d721adc0518fdb128e005400980250022269c41c8835126e25e43db875519c2212432c865b07da0fe41f18c7105460aec63489811b8a1ba43c88bb51fc315c47efc46f0a3d3f6e0088013002a266c4ae8969002a004c0088839106a24dc4bc8b4d87e62eaa4a4c011002600547ed899a88ef11dc0098011002a252403a807300ee2184218843b10ce2d344cd8023134e20d44bc8ce10c9a19146b3447788ee3f464aa8fcf907225a2475c87f11c20ff223bc015002600447e8843b013e11dc4d588670d7a266c0118fcf0ff623ac7edcd671fab33847ee48eb802a004c0088fd51902245c0b788eb0c953f5604f8015002600443268645134e06fc4ed85f70bf613527e7c01500ee3f3a23bc9591fa23f5423b4fd98d721902475c79907d511de00a8013002221944ca8fd9129a075c1cb833b0876213c018802f002a004c008886710b225d44cd802311d6177c2ee80f30202051c0e583bf02a6248423b891702de244c6b3863088ef251c49f802507e6350c4168f37040611da475c1d7072e0cec0d08031005e005400980110cfa1a1448988eb01e6051c0e583bf02de24844ae89c312f220d44d348eb928e24fc0128f6911d60de27ecc015002600444328995072e0cec0d0884f128e24fc01280fd1ed20de443389751336008c65d868511d7223c5b388eb1e6e109a7eac9590fa63f440d08fd5013a027c00a80130022219c4cd80231fb624bc1328fd91fbb3f5c4bc4fdb802a01dc3fd8fcf930214e47e74fd5802a004c00886b90d7a3f527ecc7431056209c49f801500260094008886710ca25d44cd89950f6e332c4a88fd9126e0e5c670881d0cb63dfc40f85691bf53f66018802f00660ee41b5845f052d3f467e88fd7906a25a27e8cfd71006005403b80a10a7225e400a80110026008c42c8fd09faf028c2c585851002260400a80130022008c433899b1f9f3f3c63f4fd5922616d44b64fd388020f8a7e8c01500260044433899b19c23f3e00a8013002219343208d669f9b0c4419a4179883e05e27e5c6070be13f263f18fc78d16214a7e2c69918253f0e1298fc186620c7a7dfc3f310913ef6128843307193eee210850910a93ed6739885310ae251c49f802510a20c246978fb50da93ee615d879c9f6f074436d4fb5834e2e227d9c75d1f6308343834faf8dd61bb45c14fad80ea00bc019829d05420c3419b4ea5806200bc7524fab8046137c4974fa98966337a7d3c151029a06e40f34ef5806a00bc03b85131dea145a7d2c76f09a53e8e3db80229f43160c3244f9f806200bc0eb8111028d3e760de81e69a07083c6814f9b8f921f1c03f4f99847a1bc41bd810110f51f3e03d80790f9d3e5e25a84b716d13e5623d84da9f271a146b14f9187ca0b8c1f54f8f836e1b927c6c2ff03e60a9a105c5a1041624327c5c7071f1320a41ae4f8788820f8a7c2c53f09153e0e5008019002e265a7c0c6450c9606742a9807e9eff0fe47bec7c310913dde376833f1059137e37387430fba137c3924f6d807e3db226fc7dd10a615cc26f803f10aa3ddc0da87430dce1edc784881d16ce220448588ff0e0a15cc236854309721a1c2d04f7b91aa0c9a7b6cb871ed93de62fc85ee89bf1f743a186e70f6e207426f87049eef0c1461d4f75905a0de41bb86f101ea03e45b54f7387e60d7a7b8c6bb100a21827b7c1bf023d3db62b98f6b836a2d927b4c379060a0dea7b3c5b7095a17827b2c0d70682))) (q (ReplayFast.packedGroup 6 0xd92017c961017e0054009801100e600c44c8843707120e1c03a8865132a257411980bf086e3f5c4bc8035005e005400980770022219c051892f04c2352c05084ab0bd1028e77a8975017e00d4017807704ba028c4308733100a17a62d68510814703cc00a80130022071c2f4879f014525764b080bf0062264421b80150026004403a8865071203cc1c38fd710ce1df44ba825d0e5e21840e380a31ee21e7e35b896d1ae2244a03ac031132201cc03a89890ef23ff203acfd712f20054008801312c202fc0188991086e35bc497807300461d0c373838704660e246a584ab0e4e1f4c7eb80bf04a201d401a802f002a004c03b80110faa1f444d3893d10c2071c051879f0d76143c3088daa80633f5c4bc861500e600540098011006225743b98faa8067137c0114031a0320054009801112423f5c4bc80230eb218543db807309ba251c01880250066338442483ed031a0dac49b8f7f0b7e3ecc72c806b0dd6259647b848a92a32544130495d9fae25e405f802f002a004c0088033053a09541198023187624ba039c07312d1254618d8fe880e73eb400a801300223f544b080bf00e625444b285f912ea257420a842b086a10dc0b9899110ae19ec340891312fb1704322495d92ca17e405f83890bd221ac05f895d070d25960098011002a20e449b80bf13b619344cd8c81122e10ac61b8387023a004400980151336276c3268fd712f201cc425884707da1e943d683e507c624f40ba863b0c7a0c4c2f7879b0b12028a4a8c83912c202fc4a88edd12ca03cc4c0838892cb25844a88edd12ea02fc7cf8015002600447ea896d107224dc7d689651d4a264421b83871ae225f44894edd8c1a3c024bec9651dba02fc33d86b71aca028c12e897c9dbb02fc21b895d9fae2572752cf67025234e47eb8979128e24fc00a8013004a004475d891313363dfc75289db0c1a25d434388890bbe3cb42cc887f105616e45c188a3040e3b72752c011002600544cd8fd712f21934331884712ea1f043438fb492a3005400980111faa25b47d68fd712c202fc49a901b1d4a03cc0908dab070a06fc0dc8951133625744c88ebb1ebe244a4aec8610e5e1dea4a8c0130022005441c893712c234e47eb897900ea01cc4ae899b0822270c234828512a13aee2da8eba9d4b00540098011107224dc69c8fd712f2258405f8947004a30dc1c4895d082a10dc6428991182230644cd8f7f07e6212c7528fbea03702fc0088387071610d40904fad9f5a40664c48fd5906225a27d6c9651fae25e405f802f002a004c00880330eb63f544a8829d04a20954119892f004630ec6a586e71f5a26442598727071226ac3e9811d01461aec4304fd59faa259280bcf7f133540563f388549fab3f5c4bc8015002600440118fd50f6e266a809c4850dd61c227f9c33f17053f5600a801300223f5c4bc875b1a72269c41c8937041a099c4b0870d177e1c1c242848912fa20a4376835d06c2266c0c483ed0026004400a8839126e008c7eb8979017e251c49f8075004a0fcc7bf8ce1122e31c4326842b186e2e0c4ed838701ae09744a68335028611a23cfc0bf00ea004c050857d0af221843cf8441057d3aee34885de9d4b1f0475b4d718b6a19f42ef4d3992c200540098011134e20c44ca8391107224dc1d1894d074225447eb8979005e00cc7ea892f0e8a1b9c69c829704661ca46b886110bfe2594259896c9ae33f5c4bc8015002600444d38831132a3f544978745072220e449b83a112a21b9c01780330746253469c829704661ca42558ebb12ea02fc01a803102a23a944ed81cd12da193425986db1ae224e269cc031005e119c69c81509fab0e4400a80130022269c4188995107224dc1d089510746253475d80bf130235ba69cc015002600444ca8fd712f21b9c3a28721005e00cc30885ff12ca1dec4b684b31a720a7275dc60d1fa9260621b80bf085625744ba80130022005449b89811d753eb60178033053a08cc7eb8979017e0054009801100463eb461d8ff2930302fc7cf8073002a004c0088415086e10ac219899102e6028c42b8c1910aa1a044d58913022a303c1c5898104aa1f9c49750118c82403e2c5879aa01b200435b8860a0170754804c1a70352215a803c3b112c140161878336a0070ec4800c115186d3ffe22088609ffb21947d64ffb875225827fcc3b103c211a27fbc233071d3fd6326884683b7076c3724ff3886e264205fc0bf12c13fc62cf88229fdf3c640264fed917e084a7f5c5730e493fa6189879c9fcf0c742274fe58576110c1f54fdd85820fa27edc699095e17727e8c7d710a93f3e42b8c1f113d256633e8cba817f004c0088015017e262441889a6817f02fc7e848998fae2ed223bc25f0e7d0b463d68dc48257226442440bf92b211dc4c882d1002a004c00880bf124204ac7ee4f5f87ca19141f68ce89d8b1fb45b3412b825618524a4c5810e7d224e2b88636825708343ae839706760f2c4a380251efe0d841ae83fb0b7e2e1c638888d11aa22b447a86cf0256035c0ad8fcf104e3ecc38487b708e2122c6f9856906511b3e21183790366215a2dfc7c11cb2057e2a48846825704ac0af44758176056a0afcce1130904ae4a68397041a0cec3ae835d07f60fb41b08f7f128e24fc018802f002a004c0128011108a3ecc72c86e90dda1bac4d38549127a) (q (ReplayFast.packedGroup 6 0x1db45ac501d816a02c480e86e4a03f30d44f1501d8d3e02e44fd5017857a24427edc0f9039e04d276ac43713dd3abe1c782890711351e3d6870699ef1f044234cf18caa211a5c6c3fb171a0d92660c2ab03ed32460b8864898eb364412f40b998ea02e25e7ccb517f502e666080f3016202bc0498091012a2814689901710ae02e44158bcf06de03f44f089ef029e05241dd83bf01aa33c47634bcf998202e42ec85b70b72209c6488741140a344c80b89f710ae214c18481b10126024404a89e91a8e3b1c5e787e314212f3e4c980a5128a2d9467f82951152081c75787090746120c03984ad81aa174205cccf7141228146899017179e27cc660885710a60c243e981b1132602940498091128a02547ed85dd16ca33fc25584ad1daa27a46a3873f1d8e09547bb89e310f60e8410680b906820d8276ac993128a375608083731da9351e68990171982215c20a80f317f627ba648cbcf19ee282466080f31a8e174c05880af01260244036809518ea2814689901713ee214c3e987350956134c2ee801f08f620ac2e8883901aa03b47638c91029d351e05880af1a8d330666089f69b7b05440a780cd024d33065e789f3198236f45084cc1998233dc50490170bc612ac6ea8852998331d46604dbd8c9a343c3318a010d0e3322660c74119ee2824689901710a61f4c2f185df0956209c41589f71982278c0498091012a20e439f8ec7046609546de89e89983281468980930122025466085d1107203547638d178742345a660ca0509061c2463ec20d1a512f3e67b8a09132602d4057894509ba2f3c5028d13202e31f43a0877313c6284466085e30bbe214c25588270b7216dc3f1850f0976120c47d8709040a0a52660ccf714122f3c63e877313c602c405780f3203a0e441d28cc0a03b03cc5048a110ee6278c3a08d13202e28144c980b1015e02940498091128a025480e89e10292035480f89e9020604048108e7910a627dc3f287e301d62d9476380730529408606a8093012202544fb80eb20423b1a80fc0af0162052406a814f0ee6278c3a080b50126024404a901f075a143c76384832043083480d501d81e628246899017140a02d405780fd01f603dc4f4901f203a143a80fc731196a0e3a80eca110e82120c4298993014a25143f287e316ca3a0c38287b7143131f667b8bcf1a26405c5028a090ba6264c05a80af014a251403885150a2e12ac23d8483094e31f42ee85e3104e20ac2dc85b701e6214c42b8415061206c480e89e11ac627a41c7825513c61d743848205052a28443f18b64a03b02c40578093012202540a4814f01aa03ac7638c9186c2083464889e2a02f02d4058867b0d0e1b945004c7d816602c40578093012202541c88c7d13c2053c0a880cd024e03ac488825b1d8e0a7c1d089e2979f33dc504876b179e27da6a3c391029e31f44f04cf78ba640746a39017203e27cc67b89f6a03f12cc78f87dd142133de24f8a1119ee1f7478f501d8e4202d405780950e821d4480c89f29a8f1a1c50080910126025434889fd016219ec05a8d470dc9405e80b8a04a0371c244148360a03314547ca8516a02f286426f8a10a00f023c46482449ffb1e6c2c484809ff710ac7fd819116e93fee41b807908560ea41b5838707c60f940fe818f045609ec2344fe98f4e1e2a7ebca7b155e34b45534fd5803e03ba7dcc2bd0f413ed644089329f5b1a1c42985dd0aea12ea5c7c79505de2e3c5c84fab8886200c4304f3d85f63cf27d0c84710961ef41fb8c709f3f1ad40b686449f3715840ce807e9c9716ec7254349869220b2708c6370c5a06b40c08e109f03094c39b4c9d8f8232727b5c3f307f210944618c709ec3166436986d50b2606145c44f5f89861cea787c9e90032005c00d899e9e0300b4015870c92531cdc39a84c304b6011a3e2c06b12521f1277ac7031f11311e20d8b7306ee1f4c6234edd9f42191249ac9e10032006c00b89349c2b0cec70a4ea58faa29c273cc46d1e1d00460088f809cc700447b04dfd80223e6a6f4c0111cf137660088e629b9300446fe4099802202624dfc011137d025e008809680870044021409b8022026a022c011008934e60088de8808f004402349d38022274a5c8c01117212ea60088ba880ff004403f49db833a06541f34991905a211c4448dd89313157c25149858d22214a4c0c7730e7525e6308814892eb02e45c1496d832605ca4b4c7b7177d2556008895492c30e5c19d835c92bb15ac7b549558fa61f744e9892e83e707cc123494d8d0e1b4a4a3c5e10ae6177a49fc0fb0bbe06a4098479f8402372230ac3af085635ba05fc011008a010c19d833d133e350448b4073840e0cfc1b04035886e00be1d7838c802302fc0178011200e2532012c7ff1f71004605f802f00223fec4aa4011806a004200ac1bf0241004e3488cb6802334e400a8013002200bc05f89a31fae25e41d78921041a01cc1b080db01ae005400980111346185400a8013002200bc05f83b3132a3f5c4bc83af12421d741068947127e00943cf87070dda1bac2df8b7e8f3f3f5c3cf897880e700540098011005e02fc4d183b3132a3f5c4bc83af12421d74106882900e61c1a3cfc7b7130917a625980a38b6a19f42ee407789aa17da03ac11d071d01ce00a801300223e8c4cd40359fae25e400a80130022405a018c3fb01b6) (ReplayFast.packedGroup 6 0x183e50c80b9140202d405780930122025424884c31b52120429a85fb0a3227f44fd867d0b6a1944316413193de21e450e8ceb017220f4438892d141a1bec41e84dd02621e041338a1114321edc05c8a010b3e323c649881d09121f6c3078824925b1bec41e84dd02621e045088a190f6e02e4500859f191e21e450e8cd713d2207441282fd1259335e21b8d6c925b1e0c50887b7017228042cf8c8f00da1c8443c8a1d206e24b466b89f6925b02e450084ef0aea3f6c4964cf381f204d266bca1d206e1e0c05c8a010b3e1c8466b8d2b06f504c65088a190f6e1bec03780710fa202e4500859f191e13746898879143a025440e88250fa60bf439a84ab09de139c02584890c1e04c4506460f8172280405289451a0a34f4169865b1bb501b630789f300da323e3ab8a1080db08cc64787370172280430789f30e421bec508859f203e28543c0826700da28343d38d05103a209466882d3060e0746123889d11a60c9a036c60f046621e450e8c8f0e7e1bec689809500e201b43d281318f361e7423f84d30a6e1acc662864480db21e450e860f13e602e45008a110b3e08cc647873f095601b44f49037203e139c4fb8489090a1bec39b878104ce1c844c980a5128a20744128307026207446688247118a2e1c14a82d51eca34a2668c6ed03da1c1a496c993014a3342098c8790e4202e4500860f13e601b44f48a110b3e08cc50e8c8f0e7e12ac81b84ef0f0620741838cd709ce12244f780a5128a1b6436d81310cf6408c0c588610ff210c44968a1913da3ca45c34cd7817228044c980a501f204b436c902319a33ed43fc4c8f90f2287430789f3017228043e987fb142228342cf8c7d8f4e2072036c879143a31f46688095012602444f7823310f2287421b838707523b1c1338c8f0c1e20f40948cd713da116c43c8a1d086e0e3c37d8d13012201b404a80711f0e0f9468c817502421e0435986410e6e3d9c6794cd793862862668c9e3046621e450e89ef199b10dc6314c8f87220e944f189ef086e35ba307c2330c1e27a4480c879143a407c50a8901191e03cc76a838e920321e450e8a11016a02bc4804c8f8df6344c43c8a1d01722804049809100de025403884ab0992130c4fd85e31ae219ec4fe86450c8214e43e887fb198a1e72307c60f10f228741198a1101fa27ec2648ccd0e761cfc50a87410ee61f4c3fd89e3141a1e9c6688d048c1f21e450e90370466284405a80af0c1e20ac6478a152072240639f87fb141a240466b8c92a07312ac26485e113f5323e666876f13f6323c39d5037873a31f667589ee8c1f08cc4fb8879143a28441bc84150c1e407c50a9037016a02bc50689011926120c28b877318fa278a307c879143a284405a80af20722854307876f0a2e1cdc24187fb143228343db86e90e1540e643c8a1d1422341450690378ff6218439f867b095613246b189fa9a0b1d54682503581e603f45e889fa98f331e450a50338fe621541828ed690f3407c05c8878a063083c16a835c9efb0fd47be501f906227da80ec54d0a8e1b6a80bc7410eba407a7b3c535099e24042f74ed78dce1c9a6afc25b1a1f08c40ff4d0b8f7631c2662c09100da331400e82bd02e53316049806f122205c415f4c7b88fe1352502c7e5104502e66858a1113ee02e44f9860b1a1e02c405a86e518f602540488a1d203a1b2441a8a05143219ec057806f00e2137c3e88a09099236a4429853719890d1e2da869118dd02e650c89ef10d228544338a1d1422343c4fb8993016a02c405280930122251404a80b913f617e4372901d0cf627f442988570fc61f941a3842316ca20e441a8ec7140a3be46708d318cae19545c34c138932357a1a3c9ef10ce28745088869142a02c468780b513ee02e44fd85f90dca19ec42987dd1412215c20a87e50fc602440498095203a27f405789e9198e27841a38d6d13c60e940258ebe868f28644f78867143a28444c980a5128a2d9c8189016817327bc5088867143a21a450a84dd1a1e27dc4c980a50126024404a85d30172183436f89e118261a6434d869113fa34c442a87d30fae1f943ee8a0d16ca2824320853509a60d1c4f4873f0e6a095441a8780868f264c4a280fd073a3d9c1bc8345068e0a52698c9f70122024c04a89ef10ce2874609869113fa1a6c34c8869142a02e430689e10dbe284450c87611a1e1b2c4c980a5082a214476b89ed0c82191469880fd073a368c7b38b6511ca40cc5068c7f0f521eac424818d0cb940ce0b88993012602444a280950a6a24440f582bd052a0f8c1f684011eca3b1a6c1c4b31b0534c64f78867143a286450889f7202e3cf4698881ea02f264c0528be49daf27dc50c8a1d1422264c0528945083a3cac5b38fa11dae06344248d318f6e34c2609c9f713de219c50e8869142a02e430689e10dbe284450c8993014a024c0488945012a214c42b8c130fca405c4fe85b5204e32ec5b3808f11da1094818cf2b1eaa3e8280bc867143a284468786450c8240c465b8a0d10a61f4c049809100de01b43ce9017057e00740b9501782e2405a818c9f700de01c441a87d09a1f27dc3318d0ea05f215c816c1b10bbd40ae6d18ef9171140a620a8d0c9b471f946d1502781f61a6c2ef4e958aee3a52812c7f310a9405e4298cb70fa628343ce8535202d408e2b585771039408629a864096b3))))) (q (q (q (ReplayFast.packedGroup 6 0x15243e58783202e297c530843314ba0d0c1ec82a91d3e1bb438550598c8a3c9453c84151805415e792902914f141560b483e8a0a73c9453c9051882a3062827d0511d8e07240e285f70992413a828c31d06323a14827ca6f1e4a29e420a8be714e536862558da0a07b29b481e8a76a0971f9c5385049873a29727f7c1c903821912792c85d16af2d5c21b8a6096af2d5c52f843114c12d5e7928a7714c2219c21d843914d63b1c791895313ca29cc79b8c690aca40d453a8b5714de29b46ab86e70f6e196432890490e0a3f7c5388ea5135d3c9652e885b206a29d45398a77082a27944a98a6110ce10ec218843908aa11645358ec714be3cdc799904b06863cac8278e0b07360e745108f250e6a3fbc3b685ef0bfe20ea792c4ab098e298c2cf8f249fdf1cd439f876d04660a2c41d837f1b7a03cc2e381469e4b27944a98f251fde13ba827c343209615944f289531342381c1bc82330e7e12ac26884c714ce298c5cb81030b3e3c945b384ef111a08e4443804c9e4b3c94826c59b0912139a825d03514ea1d043b08735098e298a23ac6350c5a06bc23a50498c9a19445bc8a688f2f364c423879714d1411e2558a0ca08b0a8c17950438232025a820c1c501a540fe0858096a07b137c539503b84a2318a063c0c702b540e6127829ca06f04640b680d2a06b20cc4188a64a03f07e47e08230a02f01b40b8816902de14cc29685351d8e01fc49b82b9171e1e7418e8df105da0f8a2f2c69b10ae06c42f24b8f80da14d4296816902e201fc5c780988ae3215c429862d061215c46364fe984b207fa6e3c6e91b8d3f6e52f834314b93ef62a985389f532aa45518a4118be2a927cbcaa3041a29026c0cd81147d3e163258641032a05ca7b7c0790cf13dae4328ab296f72dec5394f6795521edc5514f4b81a205ca794cac10f6e2aea76ac06d002e398a69bc6e71a6d3a965398ea514dd307660e8ae289fb13dc27e85629d9320c45594e9190ca2b1273fc2b707c5392671d864b0c820654723c5590cf138ee2bc854f0b59385e207864b0c8206542ae86789be709441c341e983ce07a40cb8053029937b603682bb1721376615a8dcd8332104a6ddc31d101934fe35d8d2b898a17ba694c06d0032006c00b899a9a3f136c68cc5130a2a155c2534d138f4a1e6c6ce4d03838a2eba67dc053054133be18d899299d704742f8499380da264a662c06d0d7a380c00c80171e1e0114021838e988f0d0c6234c5f8f6e317a3c2c2670f09205e427881699671e0c6e6480b872a34fa3d8c7b11a052026036819100fd19ce40480a1101519c6338807b0ce5082e056820a994f388470b4c8f87f63daa63dc75719111e16427878498f31d4c6654c77807e3e5a615c33d1ee5205e1a688168607213c1814c07807a38ea054c0a919f52d764bd8e46935f1ba47f447498e9226ba50ec58b1bd928663b38df2942b1bbc6534a118e923b224aec0ad12b928363fd873e94130ebc7de4a0588de3e12500c3131cfd27ee2c08c7a93ef03447b749f38a2615ec28b49ef80da006400b801b125d27b60368019002e006c4d149e9980e278a00ac0d10029278e0368017003600644e949e180da30aa4c9c0191bb101b60368c7692d3106c703494587da2582496cf331c51244606b836092033cf4502489d991a190243cc74d1f51183e2208386877b1d9472440b9970e2572059c68b189902c62698b5c812b0b6416a827280db21e450e8cb300d9024e0798d70812307ec115406d98f2285403689e110f2287437d80b90126024404a8a1914221edc4388d1f1d8e02c41c88455077e0ec422d89e313d208344e1833b13da3ecc62f8c750dd228246898a0d0ff639641b089df090603542e889f6816302e4508887114321edc43c8a1d016602c41de84311b750ef604a80930122347c7638a1114321edc7df89ec82630af43ce40b5849a0e1a057c01d01e102961de861101d63662038cb67096e3e4a036ca1113ee01b450486e714321edc3a1870512d202e45008993014a024c0488095106220e450a8ec718be083c4448071015e3c542ce85490fc21f7c36d8825039e21d2057c0b9140228640368a090e8622247bf86e70f6e1c14052894500d623dc057872508da122a057ca190f6e01b45048c5f017228043a183a3111225140528f7f170e2214028806b11ee31c444e8969040e1b9c38289930fc21f7c5b381cf091604d423680f9048a1ca2038c7b7017228043a186e7014a251464e859f19422e1c40e88d50fc20c9a037c021094d01b64fb813113e6024c0488095203e28540378a0d00da240412a89e30eba20e47638f4b142101b609889f300da21e450e89e9206e24b4694406fa03e285409889f300da21e450e8093012202543fd883914323b1c1d1860f00de120c038892d13d101c61d1813113e6264c05289451202096c80b82551222278c05b820d171a1c243868f7f0dda1bac748406fa03e285404a8093012220e476383a30172286443c8a1d0ff604c44f9806d016a02bc03784ab099227ec49689e912021cc412a851713c6171c4e1807113da1b047ff492da06a24a619d837a80e31cdc37d8d1304aa24a44f189c313da2e6c0b8867b19de034a037c60f143221e450e87fb0df6024c037809500e21cd439f87731422272c3e887b70a6e1e746628e7f03fa097c42483ed1865) (q (ReplayFast.packedGroup 6 0xa44417829110621adc207864085231c5414843c386762e52148c29107ba3b72148c6b70862110404f8021003a21c432085250b0215e420784a31dba182c2f788390b9e141c1f081690dca049c03f81e3029a0f0c148828d05e544565388c9314d9444e41f886ca2231c54253510f87220e5c1c58f0e9eeb151475b4e539eea20b42108e52a21b2dac1bb403380662492885c5610f3544260e281bf07d5441e0df80d1024d44163a28ed6a207105c20c8b64a20308ec3f58726a177006485d50ff8f6e1c1a87ecedd191a192287dc48f0a2243e62a78480a1ef085c81c50f58e6a1cfc3b6825ea1e71fec61750f184420daa877c5ef0be21344876c1131da943ae4338a8682b31db439b415782ae0562874c31904bd439e2078510a1cb34cc5e886bd0d763b52871c0e101a543464448ef91ccd0b8e0e183eb18d60b8c1604db194722d0c6d88b1ea15342a435d885d10b2331485bc25d071e43142f68deea15342a400e90b721a2111c22490aaa1a342dc4308733202d42a68548861219635a486685f6a153111c224885b215242ac4f1809b21a20e1439f50e190ce2af286fc8ad02b543761f98d7ca1b717ec695405780ae0a5a86cc251071d435e1038b82a1ab09441c650cf876a433a869c331052d434600d84cb1c0541fe402907ea19f1124088838ca19b133c02350cb823a4262862c075071e405c84c90c5008501d62248074a17b42e485e50c999de1cea859c4d1086a10cc85950c780962252862c4cf0e7d430e1d78c04a18310ac1f250bf9a0635b26d4cd330bf615f46d450bd8392162c18e90bb802e006c4b850b98b16072418e8018a16f046c2fb50b5886a27841d484331daa0e2a859c019215542c63ff87fd1da942be45f888ca15b14d482c43ab875635ba855c4cf09a2005c02350a984b600644028604a14f006c00b8019135542961d58c04a14709746f485f69cef193473b4337853e0a741738336a1432004430509f875637ca0cbc07b032e0ce43724133874a012c0994275874a012c13a509d8e6e09744f4509b888e0e1a84cc805100e3b52701ce030bed1b8e0a68147031e1b8c0f3504f8d4a413a84bc30d06693b163f78ec4a12b0ec461b440b8816102403f4fa18c8a19040b4852d00fd3d563b1881c9a633b846988f551e0f1f8c7834f55883e3cac7aa8b671f4134c67708f2b10ae307c34b8b6716ca34c47d0509380aa143a848c2b90031423e12d824d0efd4236202840300fd422e3b589e8a11310ac1c34c6d90aa307c636508785620f8a842d085149e1d4c59150858e8a1d745284f9b96561d7452c406d80da3e6a008c06d0021398e0368e629bfb01b46fe4de980da37a26e4c06d1b9100660368018802f01b400b401b80da006a701c06d1c0533760368cdc972301b45c84bb980da2ee25d4c06d17510156036805480af01b402b4baf80da2eba03fc06d00fd420e16e88eaa10301b41f183e5056a05a403f507f898e1ce283ec06d1326005c00d8019008e1ce283dc6e70e8a1c12661c3b5198541e6036866b0cd201fa6a3c6e91a8d41de176822ea0eb2fe435485f90236047443085ef0b123b5482f831707d6064c0ba5073876a38d2759c06d00363aca6a8c06d0d6e1ae46a85071950e08f458b506f85e20bbc1b5506d80da1dbc288850d0c2e0152835c5ef0bee181c08f4eb580da006c75a4d0380da0e2c39d8d030e6d41a633d8cc8a0cf1614832c64b17be1904831c19512f94186066811ea0bf110c1f1831710c131ae0e48c6aa0bb0c6c12f466f80da19b4337807ea0b719a432450598f421e6c18b82bea0af01b400c80170036245a829c315057d14c601085310581413e036852d00fe199c0b18644979b1dcc5e6501782360e3a7bcc2191be13a1e00f8120971f201c430497d837e3d2a3cbcf2514f2105442a8e8914ee3c9453c8b8f0f4a211c326841510ae19ec4be879714d63a1c4488a689d0f29dc7928a79171e1e94423864d082a215c33d897d013e30445338a65106a17e42f885ef1a56132c2bd89890dca174422c8139032e078a5c7cf2514f2105442b867b10aa1f4c4be8b8f14e21e6c299858114d230443408a6714d617bc5f7c5f914c92e3e7928a79082a3a1c42a497d94ca14de80b8a63206a29d47928a79082a27944a989a1106a29b453b875b10aa307c42b87d30cf6413c538897d1d8e0c543ce87a30f4a1554424884717de29ac5c7861f182214dc533847f1ef12e3e7928a79206a29d420a8c1f10ae26844a989e50eb621548278a71062a1f4c3ce87a30f4a21244238bef0c9a063417a867b14d2191429a8b8f02a6297c1fa8eb7193a122441486eb0dce1bb438683d914de08041548fe911a224dc05b887c97df19340c682f50cf627944a989a10d021a3432c8a6916ca19145c78b8707ea297a4becf2514f2105442b867b038a07045f78a6b0d0e1a045338a6912fa17c25f7c1c1038a3c9453c841510ae19ec5f68a6918222fbc533504f8dd2325c3d68d3d0fde1c1c64e818d05b221fc5c3891916ca1a3434b865ca02f3c9453c8415209e299c6088a6920a629ac82b8a650cc6416442a81c11d8e0c5480b879d1d11405e7928a79082a413c5338c1114d2414c5358a650cc641640e08ec705ea29dc60f89a113ca215c34d8b6511ca232c33d864102a620d453687a51092211c0c6865d00d2) (ReplayFast.packedGroup 6 0xa441c08fef1da245cc4eb8a1d002d45ce228844d0c8214cc8b949d78cf60a441c089d71fde3b4420a91a90922468a8d4cf110c9205cc03c90589da3469c148838113ae3fbc20a8b7920ae006c00b8d2910721e5c05f83f32352217c76851a98c8a054c1ea51a7a26a0e0288dcb2916922d1c88d8b3293af103c76e91a513ae287432049d7881e275a8d2c31d0f350e0638a83809807300c4b851a390ae25c244ecb9b113a19028d0c0170b06324286ecaab167643745a3519f967e2b745a28b3712462c0a8cecae91afa2baa8b8cb3b22e22d1a7ebcaa51fae29028cdc80f13c546468c88aac9d133a2453c44a18aa211f425050dd9682437453a519995562d2440b8a74a32f21545578b3f168a437453c519596362c5c58c8a8722fa29328c9caad1696464640b8a76a30b2a7440b8a66a2e32b6458e8b331ab22d02753cea7129545b655387a9155145ae59f87a9168945a655f8ab515622af443c8ac0a2a3279c5574ef38142112a1c0c291082a1d041c090fd02e222743209151086219ec779515187020a4487e8171113a19047f78415090645a42218b7713d93bce241913c913b323423e809a870345b47f78291082a0e048c2915108a222747798869090645c28a8d16b22a1463e7cb8a5ea2a3463c8a88505232145463208c8d0af245428c4c5f92311463e2198fef082a120c3a0918f232644c46e95193a31214142fe877aa31f463c3b791919e2219028c7c48322ee190478887731072279a825d04b14dd463654a839714f1462e2598c3ea31317c42f78ed50236132c023518789ea45928c2cfef070211348b5889ca2732b1489c8aba913b028444e516588f6134a371c0d102410e0642e916d21fa070414884830e82190464685510b0a11f42bc80a10b02128c04d82c70a0a141c068816700fe20e441883810896115c22982f3040208b43b98d4f22ca31721c0c1c122b210dc8a386e503c61b8c1c083b50e7e1df28c1c22d05e511de3b88476a303005c011517f927a2494649802285a324f41688924a2fb08f45c2517b96a62b0a8b8c67b22e145a633d9168a2f3279c8bbcaa715462aac6498aa893af192400d801713ae129a8bacb2b167a1ba462e517393c23b5422a838aa2e3215c8b3516f84020a5a8b3d167169145660679158a2db103c320885d22d719ec20a848322d31d0489e515f9b3a212288dc4df168142e6281855709512d5e27a847b09490a461488fef003244d45ab82911fde00642218c8d223619025abc2911fde006418a89e116ae1c640ff4b57a26a0c6418a81ff04022d5c8af8415090642e28b3cb2d167e324c5a24b57863a2d5c27a8dee96af0a44646802116ae128a89bcd9d226e2caa8b2cd9d0e1a458e424916195460fcc536515fa26a0a44646885d0c81450615b81fea27f110c2228018a27719ec89e5137967a1e9c5a1511b885a19ec20a911aa263215c42a912b0fba44c289ac31d062a1e725abc07b16ad42e66a787410e1242e288dc857158d42e689a8b2c96af2d5c76ec1c90382190a5abc01d227d0a46241829122822d5c88d850509ea140c24f8edd0a661e6c85c86409dbb027c0508451089a007420a87411dba05cc8ac8079031e0b0c41c88310f2e357c6a7913b0d621a8489b513b9a9e00742f786e5226f374c89b913b049a0ebc6cc8121071544ee1818aad14822a8c89d8aa69abf1dcc6af5155a2aa279c8aecaaf15462a9426f8aa8a2b306440b9511b8e2a446a8aac9e71559446e04f829100420074251807b02e63b725abd1410522027c00e841509061d0435b8b790c823b74292857902a605cc0c791550a0a127c372883910622d5c88d8d4f228e354c8ac911ca2b72cac8ad8b42a2b3367462a87051545455e19e8c54a2371d043b9915722b2446a8adcc93167945666ce8fbf14823964551515796722c9c5a18a550f5a39628aac0210e2a128a8a9ca6f14ce29c443c8a62a2831c548a0515188b21b928a7c6ef0e4d453657486ef15cd452e5a38b43167a29645498b350faa45263778c78a0e341c45265147886e21c28a2c50509ea17ba8a1cabd0e4e1bbc55f51418522027c207801d0042129c03d913f82e6192289ec8571ba544ee3d68fb2a27332cc55f5137967640545994dd39ba62d2a89acd4f10aa1c2459287e71645447e3848b2a85230a44418911ea2672d2c5808687163d44868908af6a2632c5c3438af8a2572d1457e86871635447e148882f223d448e59884b315ad447e1488021094e103c252807d0ede1de488f4c5d96862cf462e8b2a9a9f353c59286ef1645447e32483e1223e20cc118511f814207fc131842b15650a4638a8290a2273ee4339858c85230a440108edd2256149431f85790946141488f86e508b2444a88fc291223e3b741f083dd2256160431f80210a4a128c0b4807f0a0a17bc299848322461df410a82f3050a07fa891c7731072448c5a18b47167a2cac53b8a590f4e44b2894caff0d0e2c72891c4150e8244a46ce87410f2e374c88b8687224629341068b14a25f2ce452a8b27168229cc896c6e91f6544ae14884831f72190488e867b082a1d04894c8571ba5447e241840f223d449e5a18b47224b2cf46828b2aa247374c38691218d0e2c5288fcfb9223144765a1911b968e2cf46498b2aa2332b945748aeb19262bb288bcaff15ee2bf46498afa8523))) (q (ReplayFast.packedGroup 6 0x1df4019848323a61e743e98cf4a3a70c4c8e98c6323ee280282dc79b062e1e8282cc1df0a0e4884901869f0d42461c82c905b244e005c00c90572176205c41c8936a44f1ffc3ce83130e7d480e0ef8507244245cc14884830e82478c32086450a0a140c43685330a5a1b940c7846508c2119c03f897d238e0e24157879d05e61f4c3ff8201240548961cb83a31445480e50088551bea488c9018708a4472a8c5b98a88a44345cc3518b7923c6190432285050a0614b437281b7031e471c90fd20d00fd141e283886aa3a733d45008f059e0a1f745478db515513c165528db5151533d64298a008067005c0194a01965a3c1467a40339a5227bc00c8033217521ce157921f0131141e43981df23a6416c3bd850309ea141c282829109061b848e486b923ba48842e788391402485c6a84a01a41a1ae440191ed0f361e7404c822f0c7e2804185887101a60a5c63183bf1bcd4886253840f00f619243cd8803238d38164018e04a43f092c0ff521b9512486c536521d951e29cc90dc39706bd485e00b9216a43347b404c52179a5227bc00c8925242b008c3db907a90e721cc4355213842a07fa4bcc979029a0efc0f34e65813a204473248739c2e17244395211856607fa907caa9190229ca906c803055e1e72904c16d012d480e38686e7240521ce0ef91d320b61dec27a85030dc2385c24d850704ce0a443a086410c8a173c41c88610fa6200c3cc8871241206dc0df816302da25e403f809705920ccc10a82f303fe0fb4119824d10e6482e5948ed7166521ce4398ed724162cd2439c9c515122c8c5368a3112c21c9c1cb8f6510e5482e76b8aa516622d345375209912234a4763801920ae24945a68022a4071edc598505b8ee61c8c82c8f110946478c3cd905b00f61ffc0e191c6a3ff480c6c351d383be1e043be84f520b2120c3a091ff240620e48e952038e461ae442c8a0d0f3a0c4c4f151ff83be1df482c829109061d0441c8d8723a7464c4f38aa3231e3d9c38650598e4616cc253840f00fa1e84774909120b1077e14884830e8247740ef91d323fe19ec90186a50d421a7c64686491b8e398e3718e62a40f459c902c9d710a5480e8e9886aa3ff4774241874123c619043b9840f107247fa900caa71f7e29c28e9d1dd09061d048e991fd10721adc35982d1230e357c8ffcd4f21ba45e689b915b0e0a458a371c251070e0e3c1da86e29abf201c129873e83bf1e0427a877d0522120c3a091ff23ae20e487e81df0cf6070c8bc86a11b8e466c12e91e70e7e25f4068831700f2357c02141df8f02140c27a85050efa120c3209179191a47c4372809f01421cfc43681df08ca25f40b98389003a097a8ffc48323ae20e424d90fd23fa44dc16888070e7e37bc189830d013208b40b3807f05e60fb48ff8b2914ae396453a51ffa26e21248ad51fd90c247c432051fb8d3e17ba8fcca8909be2a3a8fbcabd15762b148fac4df158147ce7df8a6aa3a744dc2418741094a1dcc6a791d29b8f371c8b351f18b0a32328f7c3f307ad47b6848879c9ccb058c0b68e6500fd0afe03f82bf01ca02627edc641227a1922732ce65012d354e6a98fdaa3d70e241c3804304ae3b528f4c41b150144f60e191589b8f44f46e38df4a3cf09741c74e63802e398c4c9838e9beb2ab420d8a929b8f37d420d8dc68fcf2ab459a8b3d15261f9c5b94dc79b8e2a8a6facdf51511371e6e38aa69beb2a346fa8dbe984317e461051e582da005a8f1cf11094647862ae8640a3bf083453b42d18d6e1ae416851c7802e05ca8b9c6630b65287655d8d3d157d0a4638a829093af275c3ee87d7165d275e59887e716710a4614885c913ae471c50e91730522157432684830e8212a43b791a8a3bb15742e484a6a2e71c548b951db862a0c3c17951d9957e1ea45604fdd887a3f728b9c9d7238e2874148864d090645ca50ec47d0f4244d45b083e10c96072450e51d7890644628eacd4f226e474e3828ae4a3a3110c35b801aa39f2a241cb8a6ca39b0ad43d04cf5965a2d1467a8b4a9cd339a457b51c7852217248e351cb960229dc549880b14711b8635b88010dc1472635985eea38f0a448e2c7150b65470e89a82b50f3a1e842998810a3832a343d48a8e93af1c544eb51bf8c721e6c2c58810a37b320453251bb87362e5276ec01f0a6a3b728dcc66700fd45b68db916d108d46de64091b594e631fc5385153a2a629ca8d9cb3d15b62c0459a8879168546960ff8098a0532a6c578881714c928762c5801a93af275c14890290c7246940e485c90b66008450e801aa0530a442e490288e370acc38d8018a363338401151af87e629828d6c6e719e9275e14885c913ad46ae110840b06d545ce89b884722390b46694801b0032005c168513b8e7e353a4ebc2910b66103c20a84830e82275c89d9172a353353c8d3cc0318b945ce1489029881e16cc00f8edd8702192a601d137108d275e00f838110ba192a1c0c195038205ca148c71522e63b747f789d72052469c8d08381052210548d48491180546a6788864907c21e828b9c85d2053275c1c0829120422e6c7d082b522e61e748148970a2e70a441c089d71736408421889a29dbb275c1c08291082a103c76e8c910c8245cc3cd885f0b16006c60151a38ede20428b9c31d16c20262768c0171805275e38a89d69123224400b49d7a34e) (q (ReplayFast.packedGroup 6 0x12a433c80210ef21dbc03c91bf0582276c8c25173906244426e9c71522220a3431c867b0aba120c3a091730cc6475c254905b0ede48146e95111a5164444146929b8c9a4a665778aeb18fe2ba2945c5c90519287650e8ac4a50b214c5785111a2220a3431c905b201e006c35c91d710d54446146829103be157488892478c763e4483c51559066455288ed137223a2d0a8c2c83322a2279c8c292472492329455051d78d421a9400d511d967a2b6c595911d163d459e55d8f8f9f1e36fc5384f8f9b7e39645294921a11a248403f447d80f6375c324428d907e0a32168c3af1f1e318a146c2d108fa0a343204dc787362a02146c28d05a211f4148889d1b8e1a8c438847d1dd21adc00d8021003e19246eb8079058a063c4b691670e2a475c91dc4910f01459e42c82889bc32a046458a289b8f0b4423e8649051a22747ed8ee905221c54436801f1bae063c03c896d0cf600842418dc70456459c91d8de107520daa6e3c74110d619ec350801b066211a41d78dc6a477492465b924685130cc42348289063d44763eb8c7aa233335439f428d85a211f444e8ee908f60a3435b801b0e2a475c248877b1ba3357c3c0428d85a211f444e86491dd2120c38a828d2231339e15683e2851b1c54241911d226e30e40b4849500fe1c54248878105220a34563867b19cd0a36199886b0d42006c490828d1ba1481e201892099cf2afc65b8ac092430ab491d4281855a0a04179489d9dd2404482d801a8e330cc444e42d1907e0b4449081df05221c6438a8ce709064a142a8920723423eac93a4ce792420b4438c90112516339c937528b8522077c9458718a40f3ee431f926ca3434a1431f926d0cf60fac15a82bb00fe066494c920723414a66497802319a625c294bd26f251718fc1f252858c920f7c3d05207838e034a7d5c6b902e23f948d0471985a224840ef8291090619043228fa10a660ad438c83e3056a05bc5cd82ed234a05bc7d59143a42e3aca38cc1df05a23e8415a829107c60b440ef86410a6619140b78fa1056a1e7467787191736100c94289a2913b092c18f42d192421c5444e81df05a20a4424191430cf6481a916c24d070e0a340ff5143a51a450a72ac0fd125122760ef82d10e2a2484148877b245a05bc72a86b700320adc1f183ed02d2475c24d889d00fd39568a182b107c60fb444ec40322be2b12168c92103be227433d8e55192224bc49e928b03be1c5444e8e5519220264241874105a1450e32086450aa205a403f4e6b8e820ac494283e30466100c73589d7228539ae59b8b3f1cd6453a94acb3b168235f45a3528b9b8625c28bfc043008a0e441cb838d133d24860ef829122fe1c8c0128921057a00648e2c16f07d524868bf928b0e2a077c49087731e22478c648879b0cf633544b84921a2fe4a2c38a81df004a47142418741124219ec94a81711922468420781c70b9e034a94ac02312e24a3e4aa885292432e6c490528b8e460a448ff87fb09ea366c269528996762c945388a53151a08344b0517f8e2a077c1488483251243f40b78171251645fc947877323c6093c88e929100320adc1f1929387da457a948c5870b161cfa947d0fd02d21e0424d807f251b0ac41f1840310d945fe241917ea517120c8fe86b30d6e461c8bf8019100e1412944c71523ad4a1e8a08259003145fe8bf8994a50b0ac40ff428185020c7a8efd1df14b1248649b89251336008c49087b71cb144b65958a5914ee44b459e52838132026c04b919aa5032d0c3eb8b4a9cd739ac563527f9afa31fc3d4818d103e1e343c782d50dea32c293dd27b0045421e03f8403210d49f6158807ea4db0af41f551c590724714936527b924624f2939c01904964502936c8330e2a475c0ef926d192249ca93ccb1919462bea93bc01904ae450293ac9950132026c04b9216a4e73ee44d35141a2820062938cfb9013649be3cd905b102149b638a840e877b0ef4592526b9b7e2afa361c0a10d8549a604c809b012e00ca933c4df1545499612e8386a4c728f46658a5ca35b3f6c87e8c8d013e4562671d05b2022338a0efc1df235a1da43b7883109493ea67d48a5ea35b077c41884830e821c545728aef15ce46b457541df8e2a077a930c7e116cd497e011925d98fe24f292dc66310d549668e48d9b0b12135292bc867158549560888ed4a4a71a7c3205251980e1ca2927c0fd1c5d04f61c3813d071d49364c98ed50719492e6be8a8ea47f1ea440f4de19bc248fc55352339d4e48ca924caa9102e29ca923caa7102e29c2922c0d1008544a68948b48a48706fc2fb519fa33e2d22920c3ed1af93c167828852a47f32dc554523d87e62dcc52e50118a66404291dc32f05e548e684891a4a46f42440ff523580860114017500f8a66403a738ce71158148ce76c8eb680af0ebc00b825114120cc40868056a46314cc3508640a34b1e7467791a5102148be35281daa45b191432486b7191948ae1eb922987a606b40ae42d790460b5c40e522787ae0f5418082a8a443058c03f521f89661caa901c01702ce487a8e9d1af152d41665ea895299eb29fc5438a830b3e33d27c7c28508d13c6e6be8abe99eb29fc78d8a8a93ff38844ff4507a15e0842282c9e31bde274a281c0cd0085077e283917303be1a948f186450a0a140c7c741df83be141c91082910e82480c33d86a120b2) (ReplayFast.packedGroup 6 0x20d46a991e91a41395e34c8f8c9a4321547458e5707e63efc3d28d20a00f087473547e7864e208a1bac4b306ea360a168c21d0e823ff43bb87e7200e1ddc4eb88530cf6215420a88351d5e444c8a991b322d23204326864512fa03440df896d031e0b42889c4151d5e107c20e867b13ae1d0430f85d320e6046c08e8f8513f617bc30e86cb2226276450b8b35167a2b6c44f84b11429444e20a8eaf023a046c8db91130c9a19144be896d031e0b448ec51139f7e21245398a71079a444a803c9d70c3e256c4d489eb155a2a645528aa9154e248c3d48853103a465c2cf859b0b2a06d493f8301113d1f9e30f900713ae1f9c91e8b7324962a328d0ca63072e29fa8a5ca65072e2a02803c9d7135227ac5568a99154a2aa45538a7b12461ea440e8853232e167c2ca84230842227a7fec83520513e6604b89a301320ea492645a59102243c2d24d2187a621541518d209f1b12cc42a86d10e56107420f86f3200d3c6e1f9833d07a53bee67f8ed18de63e62759c3a1074a2882735c8351535377e11d8efa8b4b13b427785430b493476520839b14f533a6388915496ef4234860421d8e1e08724edc9d710a923e620182e507c5204683c86448c73120404c44a989522dda146cf0f13de3acc75a828d1d8d08a621f843d003108760ef8229043a23e449089711bbe403c31c9135039242ea10ecfb9057a33a429685330f3a087403f881102d244d493648f9845223e4807926f0a6a18e420a9135039200647684639a01e49bc29a86390a5a468494b48f983be08a447c89211bbe49c468e852d0a660af410e879d1f4201fc408913513b5377e0b8819d1736192c8e191350a5a14cc03f92a1002d34760ef892101360264408879d056a39ac7d049218a6a12043cd858924dd23e6674892111f133a67dc82bd03fe14cc3ce831b102124860b8819d0c96105489a853310aa005c2178e7091f323e42998ffd013523e69378535008e025c04c8043125e008c8d285f70fba0ad44d58fa1194646e47c1422984522d2c1e588f9106e29e247ccb3f166e2d143ea86ef22d6263c50d874118fe35f477c8ddf0f1a06342a08b9311a23e345c24229906e08a2148c4c1090108a64eb82911a3a08a43bb892111f233a410c8f1b173626548a0c6450c8205a4294807e9e3746e48b84ce9802206748b8816902de46e403f86410a521494939899491f324845998b3b0dde2d045a387a913ae23e41f184031585248638b892104521ddc4eb867303be1d04008816902de01fc6748f1b07c607fc1f682330496006429286410c9a15642c684ab10961cac59a4f1b82d201fc0b782b70032149478d4ce982d201fc0b7819d22820f8c1f68ce9166a2cf45a1899b0a5212042558cde99d3452c6748098a29733a449c809b004624bc49e80771246429a674c52919d145060b4807f058202642948f1b8c8239ae8dc886a98b32cf466f8b42924308a43bb81df044639ac41a892107da100c62c8ac499d333a43204c599e362b02490cf9102de05c41f182a3055a248459a8b3d16862b6c694899b124614bc62c8b009243048c49051138f5231fc3c78c738c9a26ce28c86409243275c5608abf157a1bbc3d4878c833b05c45cd8f9107ca192c83c91b9033a154c33c422984520a4633d920484530a44114871382de00467c880108523275c68e4229924231cc4d983e307d6064c148807f045207e44d9877f0ce61c4c00c845f063d1c4e0ef87410b4e149488990790e2531ce4d989d705da31ca490c83515da1dfc4eb81df0e823474490801102d201fc9469113228249dc6c8914b07da4672889c9d70b4e14942b19113237212ac2628ae7142a49e2946c9d71a3a0044953928c802300441f252a782e205a404c807f0a524a6e94d8640a51b4a9c1608c4492431dfc0ef807d00f24a34490886ca51b275c68e8f9102e24a34953c26116de27bc00d8ed51d6a24f41c786ef18f23c3a5b7cb6f01354a963e98c0aa543071495052a3802e3aca950c19b01a54a7e00c801b002e269a94ecfa1237319948dc528b8bee044c30e526b93f617da03bc01b1daa01da92fc83515e11ed61fc87b4a4b70fe44254f6f96ce234c194471584060cfc11b81f6895314bc04d44138a5e006a1e1c07d1edd0a461768412851b0e6c1e141df851a15748aa81df0b9212a20efc29122aa077c38a8d87051a19342e49298a3ff088420582f2a3ab497c69451bf803605bc3254715851a193438a925b23532bbc8c2caeb19c22b92691c5ef0c06348a8aad28b0e2a077c70b915522e7219c5595155851a15749458715094e077c70b8667081e192c00f848322aa05cc04f926f0e8247528aac28d0aba4a2c38a81df1c2e199c03f840f0c9a473489b884715dd44e6571859f15914446523823d1501381636188709ba7011c02185f48eeb27ec2f744a98ed21dbc25441dfa2220a3431d855d0522077c34f86b322e6374c3ba87790ede455433c819d07c9374e8b9828d0aba1c5425443bd949e2b441de8b148d8742341f341df8d861ae435b9111051a18e42ae84830e82077c38a84a9094e1dbc00d886520b644e20efc6c30d6e461c148911109061d0438a81df23fe44dc432926b1575077e3618715051a41e435c86b7052218ec31c864d09061d047c881df003638148d446c3a2220a342ae82910e2a374c3619173094e)))) (q (q (ReplayFast.packedGroup 6 0x2cf4549914f07aa10645b54d01813e4b3443891371a9e159422b8453228e115422c90db1a022cd45528f259f7e20e45374d01a59a105489b84dd236e411432288391e4a45648838d5322f2235c416802d244a11c44c88a17160234045494991805a21247df83f913d626445505045a26e1f2c3269079108e2d0c5958b3d1a0a1f5410090450f194b363318bed0c164b2e8ac85d0a59300cc40085332592272c2b08640a59314cc01988010f354b1e222819d012d494e2189252851b105421b843905194b160db818f238d4b0e0b380170a4a01fa960c5530c95403e76383f320ad27c6299900e939f0e6c11e8343139d029e50380a713e13f8600c801b12490a3600b828c996734f46598c970f5a351c016854907da063416c83e318e20a8c634878d1fc21e4295fcb6b0e5132a68e3801b19514af635981c50382192c95dcd2124d54ade69490571f7e3b1a934c4431b92026244ec5351139494e221844513d948e60878042a45f1f8476b82f9103d3c5e3f088151e2e2d92869c5d510a5401e80388faa11f297c1d18a249d9b0bb41748296936726cc4d74a1b8a4a14a426d40578b5a143a019c0330e82015c5968b4516962cdc3738ecd16421dec9588a790f6e263c50d84dd1402306c1078fe2a01f26dc9254fe390920d4c4c84ecd80662d2c02b8b2d166e2d1460d874114021b2c3db898f1436187c3f3c849108e0b640c685491d6d02e60478dfb11b21f9a019c86b00ae00cc5938b230fba214c01980570efa1dec4368b2b16462c9c3ee89c5140625dc3a0867b1d9a3f8c57286630c16191476f85d122aa1e9442380b910913f8e3ee8855082a0efc309805303c205440a7867b15ca198c93480e900fe0ccc2348645211a06fc8ac4ecd8066015c8074c3b881611a2019c86d00ae446c3be80331d9a30ec5378b3516621edc4bd8a070d96187c42388491efe3efc7a2885707da063455284151d6e14f48404c3b806630ea766cb3516621b2c13387410c3e3b3457c869b0d321edc4bd89c9140e211c424818d01721f945b388d3122a19740348fe29d9b174c59a8b310f6e25ec4e48a070d961d0430f88471092408c32683ed0172275c3f288511876227c537925303663efc643852d154a48e454540b9831a207c40e885505aa3cf42a280b8987720e45734033806630ec6698b42987700cc5a1886d00ae1dec3be867b256a49a430586630dce333c68a8c3b0ba212ac119883917da17bc0c888091dbe0ccc1df81e100a60a5c0a7894105da441c7a5897c9bb3092c869403390da015c88d877b0efa4ad4847860b0cc6137c4e88983141e1b9c66788531b86481442b8c4d0fa648c420a883914e63b345548dd91bda16ac934922f23ae00ca934c60b0cc6126c2d585d10dca20e45f681e11dbd423e33d860b0cc6137c4c18a0f0dce1d048478b39199e48c481085d117da190441c8191019e3b7c2969269077e0784029807f029e08540df92b6990f0e5c64352b9857a07fa95bd02110e600ca95acaeb09be2bba959cafd09be2c02958c83915e1415682a8169255f0c541f24f8380363e0a956c3b904420a5a6bdc3af016a35ec91a52ab8b7220b2954c7c30e0e0b6442452a7907229d23bac6630d3e17e43ba9252814f02b405389f9096613ba6ecc5d121022e448468dd89d9b0cf41f9815f19023df442b8ecd1c52232c0c5818106c6081c913492d9efa24b2950ca7107e62a9a94bc09b0a7142b601090aca51b05cc322527f842a0acc17952798a6a26da820c19d2082005a939c171033a303c1f586b50576005a938d0090dad493673c848aa49741e47d0523d8a6a0a4291cc42b210148b68469080a3b3062c1b24eb5802e3ad2485c6d91216168a73ad08d118d0bee73a885505f60c1413951c38a9a1c120afc7c102be41ea8dbc03f007a1ca28d2c52d0ac533de32c8cf6a2a7402436c4ccf8e82120c667915481230b8404851498ade3f7a847cd47196634f464b8a152066405416c8549031a3db2808c3a9070d403e41c8ae4a00f23cc2454f4b88560f8a732c20d1a8d31ce69e8c731761398e260804699c73efc8a949c7a16a0e22490c2d10f161bbc5698b3119122c5a168cb39163238c440e421d8f1629c202bd25f106e0b447318777166633a45a3821d15562d043ee8e651e9629d480389c710aa214c20a8ac30cf644a47df87a512421c5c1c38eaf211e338c91a8533022e015a803c3af1585271e7328e631e960db41688b3316821f74674885510a61054561867b1af6401c4e3922d2469401e29a892120423e3632581951bf93d2e168821d106e4372732c2d116662d043ee821d15562dcc5484e6385a208745558817106e29d272bc10d0085360e37887249aff2a945208aa7229229ea168c837043a0b443bb8ffc99c749bc671864b013e199c7a54d218bee13fc2f842d185a20874674877f200e360c41a870f0e2e24843bf87411a421054757900f1afe099c1b68f8d1a4210544298e570cf632043268641202219142968e651cc5403e08d811d008648e4299900f1f09465e7df8a609f1b276450b8b3515b62d0c58087dd1d263e32690c8551a420cf47454e5793ca26845378a631cae299a6c1cce90e822a645528aa90fba1c3c38b892110aa214c20a867b1d5e03cc6c18a9d0236047448b8f850a6648e2889c64d1a75401e168821d200e) (q (ReplayFast.packedGroup 6 0x1f745a551a7964e1f7459651858ac21f4202bc0470136015a8c0d223165945564eb87d5167d451e4328ac0a28b00648c05125a23e2aba7f0c0171fc1447e9338aa8a15b2c9c5928b15194a2bda849d0b523d5418e83185f0817320fc05c5067a3d22a6a831c5ef13f63d72827c39314e93d7632090630c950e6607e839906f5055611182f2817302e47ae81549fb310e44304fa38de221ea0aac0b916663f647d1803301720554400880325462ca43be8b41168e1edc82790210c8a19040b681630a5a1e544ca807f066630e493f504f81722ca45a08d11168d055605c815516663f665a38b291682411459d4fa381722b0a0aac0b9006621840aa8b790c8a0704951843915850556430821d02aa2b0c21c843b25453e362c285389de72b046828aba9cef2a8c6828aa89aff2bdc57e89af15f21f5457e4d01813e3bca674c44710c1315604f801f0a5e05cc3254be185463402490c54923851e6653686e714dd1c5e19e916d1cee3152387c5890b0a120404d428d813e02744064119954a2aa454c8a9d12462a9a05cc0b9023220d48b9803284ff200413f4263a372413c3204119817220dc41a811915de098c8b642858b12419a131c64d15d62b9c57486410f52248208cc28d017233a4019880110061c3c3bb8be10e2e20dc72481191afe136c30c8aef1006200494f8f8d04c63e8c32686410c8a1e640b682849f1b336443846198c32424a08cd23d1a423b540df8119023a010c32582630f3207fa6bfd0210eff0f0c6bf470f817220d457780b919d20a34019880110061dfc41a8f8d09b226ec41b870f0e8216c43e98fd915be3e8c3268ac915ce190432291a509661e640b1816d0e5601fc04b823324253e8e8de8a9a9f1b3e3403b83c30c8219140df92ba9f1b00cc03b92bd1afe135494592589aff14d48108f8d2159248628c8ddc851b0a347a380b8851b00cc3f380b917c224843bb828d1afe20dc430879707e646726bfcd7f154a2aa43ea8aa6851b02e4490877717c200cc3f38fa3106e2184438843b05193e8e29987a30f360a8c3d28fa3082a21827d1c8470c9a2a6c5408643068634060a983d8924334043a08be10172248441b916c924319345758ae715d219043d487d50a322482680cbe1017233a40198fa31a0213644dd870f10c244d4438843b1fb1442e8f69203013134060198d0110e13e8e299870f0f3537763778ddc9a03366c89292bd0872348403b4be1906a02e24d9c533136d1f9e8a38860850b07fc04b41558a66272a05cc03302aa219c05c8ab2837706ec0e2814e82ab02e45778285017234040aa87d3226e211c3268aeb15ca26cc574428581722bbc68080b900660a1440187d30e82187c5738fa320423f640d08a9b230a2bac5728f2b1e121b9c5f087b7183646dc424907b245e20743f3818d1bf53f6600b8019134d3e8e32691849e4b2b94766c7b715d5387e00b80191f4624926ddc3b9042e0daa4c8c2d911d50a164388d0100660a1470f421d8a5a442a05ccd010ef600cc05c87cb03be08745f692cd013a07044068860843b02e46a7877b043a2d0c59a8b2b167a1f544d98b1f167a2cac5a1913709ba1d0430f864d234e1e2c40e8e5d0ace28145dd8fde843b21c405c91371a9e34043bd84dd0efa1d0414287d31b76203418d8ecd0c82146441c8c631aa645e44c8821c9d9b44dc7fa48bb88762182142cd0102ab1df40198741228a218205cc77b0efa00cc05c8867050a055456242858cc619048108bed0f2a1e640ef92cd209e05b441c8097081a08540ff828524fd05565f68155081307044304155a59a20e48aa88610f2e1e9406ccfbf152d02e6680877b09ba1df413380330e8221c4766840916862cd45958aad1a76036432286410a5a21843e988031dae34a411981a102c6318c03f8a93059202e206ccd3b166a2cac3a08ecd155a2d0c26e826720f20b2470f87d310063b5c6948233034202e46318a9281732c0458f8b2b0dce1c9425a84b71cba3b5c50b89d913160d0c6e5824317462dac05c8b670b72055445d88f10196122c06c8211223d387e4308d3b887210ec694440980661df468088710e8245142048b3116462a943db8f2492eb0ccc23444098e8221843e98803239234ec81086451fb205b40b1852d0f2a1e6404b807f03d6085419982f307da116c20480b5242608cc6a98ed70e4e25dc50189c5164e2a8c58a8a8914da473c90d86f11e6e25d44944d3b90c2200c8e4864d1a76193442583ed20f20ccc3a081df24fe387c3cc82f3107208049078c1b1aae2a8a70fc84b07da1f4c32581b702da11a404b83b9241e12046ab84ab1546387c39251c98036005c00c892500461edc41c92b690eb21d4412516f9ece211a8a2c871087210ec22b84550036005c4f789930032249402080230dce45bc87f4ecd8bf634848a291c9247a14048928d9b0fa6200c76a8119037e374c322864b10220acc10a864d0f2a0ccc17983ed08b63b34119884b166a4414595512588724af476a4cbd80a632f2680cd0125922ba45778aeb15ca2b9c822c7d518e53abe8928b429a034b243e581df226e353c2b280a1013e1dec3be80330e824b344388d0110c21f4c2bf85890b0a1904325864d0cd641e40a9897d02e6469c1998eaf003a02dc41c802d0b820b1c6a9850f051e0bcc1f6882d108e11c450b8b35155a) (ReplayFast.packedGroup 6 0x18269608cf88aa700442a98609085e10b400c4609a4361c3c3b487710aa61dbc010921b10661824943823100fa0f0c655476fa4361c3c3b487710aa6486c419860900324a1c97380248e1f004490d8559085e21ba304c833259d154e008921b0c1210bc21685590aa6466a304d21b0c121dbc3b48553262649fa2a9d21b0ede1da4008855302de05c41f0870f20424b545c04553a4361dbc3b480110c9619142a9853525aa19e489a819b2082025c387d2f126291826008921b0ab220cc81e4559a61227845d7873687670114023873a823f1904322816f261211fc0234011a4362acc0ce85590022027c26885ef0bee182408f83b3070e20bc421825b1c2e1c3c39a4011a4362acc2ac8833105e1f1c63a801102de466c94382b704b20f8c1f6840304622f3457892eb223931d690d8559033a20bc99387c7833a486c99592d50c8240843ca8dc925e1156690d8ab3033a31d43e3882f264a3e842ac883f2615156601085b31b22093c8468559228241b6263906ca28345045784fa1a4364a0c70b8b6d899a2db23e3cc7524362acc0ce87c7105e3e8401091a30ede2bc42699141261e0f8c18b880ea347486c1e1882f2622203c6f8831707c610048d14fa18f8e486c0ce8c75105e44dc32692831f421dbc8e1d1c315e13e8698c84c315e22ba488e8d3d21591f1e63a921b1566067496b87c725aa4c74012876f26351f1e3b4931d0f8e48b263acab324362e6c7d0931f26464a0c63a8640a28344741f692ea98eb02842c2930d0a4a16046578771211a31d439f4fa195662e6c90d86410c8a05bc7d0919b22824a0c29c8833250e01f441791a3824608c28a0d2fd2282100c1f14fa18c8a05bc5598b9b243640847d084031b6e011402389d301321cec8d19314a657067496b80252653006c00c92f0a64f43342f7884326314c9696a8722a647028404f84130c814c86536833b15114c7e5cd87fd2042372404d531d833a4b5c012801b0032011c864531b80364c5298cc73b0e6a0c6c40753179b921ffc00c50c9a192141298ac4d30a0a1ffc94f531395d62bc4740c7d715d12c867408b20a6231cdc12c81fd238a41f2987c73f0a0a07f48e253098e7633bc39a4bb38ee2134c5d99308a61b16142c08734a6171cdc2c4873aa613134c022873aa60f4c1c91651dd8c8a192c8ee85810a194c1e03e86651f414c16377878ca60704e4372530196de124c04d52ff99ce01fa97ecb9b056e0ab48a08098a5f72a8c5528aaf1552137c55652f9856a37f43d052cda59a2be297bca33146a137c51851f5a3ea2af297aca9523f22a2a96bd2d702de06749368096a5af027404f92d6a07b027c9674a0b94de40f453c49cd80f601e43e8497f92fe27345058b88a5e725dc4e28a0317114bc602380430bed4bbe128829ea55f4abc1f452ed823a3b52975c84915d21eb457252e98a2a144c2ab85ac9f7b192c7de86449be710f46f9527f958249fc55d42ed85da08c2973c2ef04614b962f789fb0c814b8e1788ba4a5b71f7465152c7888202d27f8cfe5003244fc96d4ba58fa246145d24fb58d724b1a4b8cc9112e138863a68ff09a83264c76a8d411e1d1fde71086d30ada3ed43fb52e19f220b026c1c4b51b054b7e2368708a5bb34a4934c44525b5270e4e192db1fc23f9693481711fc94b6e0b7926d25b1270e221913f088a006c4e152d9813a1ae496392d78a6a46fa934c803057649a429a87a2a5ab0f0c8c252d38886200c6f652d190ae214c20a87d31b914b3e04e816f0c8a192c2a98bad078619e41f4819b20824b3c29c802105814b3e29a82bd012d4b369598af6a3f347e454951f5a3ea2aea964c2a1053a0c3413250d5876a435290bc0552031462e00b801b003224e28bec55b0b59088e199822319f544c624e807e8ad715dc2b58820a21f486c5764fe38f76083c5df47ef80563f8a39ec7ef0e790dd63a8837492f3014c4bc510d909e44c213fc16d04fd407e76a910e845f407c11750b7888e42da13ac76704e90b8e0e482e28e8f1d1c8c54ffb8e9e45f2203c4071ff53d861bc810302024432784ce211ec1082e780820a9ccf3c2473352038036485a4e7c753139d41060b8904092f318444bc4d759e0235d202bc04100ad09fe13f9202a21f264c887501f9282407a849c3a9212548be3a1922e9edf02ac7b74d23899e348a371c09d0dc542de40390b685c7027417141978336065a662c6bb19894af63a290328f0b0d343c2423f8de608fa70fc01b1c3d3e6604d8f98a35b172c8d64da9898a36a2880c6ef220143fe3aa90fea09b1d5c82650658d66419283ac44120e949a64019268a55b0ccc95651558e4245527d5cfab17351c563798714a3df0cf48f752bb8bf247ea76ecedd204147460e491d09bd309746f451498a7e452285ec34d22f514c605085308a6f20e429b4fdf8a7e3f7a42fc85f217901b6178806ca56f2e1c6388b65047e2e0a67dc3bf19f508fe3f0823f0e4d4ad63ef8b648fd71fac121914ea51b02ec913528b9a9e20b293fcab9157e2ac43d38c7a97332e6456f521b905e486a64cc5b91931499e3e98822a4b3059c06952239a02218290dcf6b032147ae00b801b1f0a3e3403d8553251906460c88ae6a3d3355c907419195e24ad457240ef819e064407749c3802e24921c9c393138547269248b44a387211c88e51b79686))) (q (q (ReplayFast.packedGroup 6 0x10ec98689e2858b20d416245378e22077a206c01d081a3f72162c7410a6e19343319137058a1a263e9861b908e0b465a18b1f19122b6a162c831051214dc33191d50e820a0432682c50cd241e4164866b0f02099c43088710876114c22b8ca90aca186c28c913705a2211c50b89d916862c7c5808adb167a1a242cf87db10e9186e3e5913720f219347c2801d10720b1c179820121ba211c757453790621e0414482810c82146430d91370a6e219c22587c78fa61f1c4a4cb43167a26bc595444b8c8a190443081c1089609544a489e28a6f02845c7843901b214da30dc2890c823c4428c864510621e043a0828123e621c492387d310c21f9c21d845508b2441c8ac85d113c6186c2c0814705161cfa923d13705a30b443c586e9164e2b446448b14a3e720c48eacb8f087221c23e7c1df21fa1f3c0b94289906a0a228c3c64d0589343e4038f8087272ca45a38a5715562a441c98a7485130a2441886a30d721adc1408d0f26123e942558bb910721cdc1299137225e461c59d8b2914ae3d4453a51878ebe44dc4b68e0522ca298c5368a71147a32842cf8d0504de13ba8b2cfbf154e3e5c73b4e05a3e62a824b6c4f1167a29647a88a76851319ec35182890c9a20d4162d137108e2d0c58f8cc915b50a26144885917650a2641a82811062201c35186b70d72203c3c091371abe134c23f8839003e19240b9896d00f2063c162828908721e5c06cc0d915890a26144887085030a043fd8fe5176627c46c3844513c52ece35b86b913c51c4e5b6801a8953110c9234281906a1c4c14087cb03bd0a0638988310f020a041e08bb30cc62fb43208b9b02de104c28c84a9101e093c4028948895312a449e928513a52ece418828107822ecc702864d1a9220142a98fbd02de203c8ea4e0590620a041e086410c8a2e6c28c816f1a921f4c402880f18834a0c49e4bb385020f045b68bb300350a0641a86b70e2620c43c08281230e077c4c48d5f1f490a0638988310f02099c35186b90d6e203c33d8741050235447d28d411fc2005c7c1918b004624f448388ef0b3e341466486e90f4e20e47638921104a3bb405f8397041e3102140c71310621e0435b880704a60a04269873e850320c435184430c761c4c3c088071bca357c23f864902d21f2c4388563211a0cc4140807e8c7741e4334863b055a3812389c713106a45948dfc3c123c63c440e491bea2cb1c4c35b86b922ca4c228c1cd3d168d1c4e8c188350e260f043318bed0c822e6c0b7851908264c343b4907d127a4a163e992839fc22ec46944713a30620c493f8d49100a154c3e9913707821c4c322816f0ed2462c7c1801b25463f843ad8c8900451c4e218918310623524402855307821934389928298f744dc56c8b1d168231ec59452838ed2006c8ea527f906221c28c1c835230549ce59d8b290f5a2d1a911c75b0eba29128e1c25302b1460e8a0918308621a8c6f286b90f96343c7d28cf9175a158c8d1d08d07c5460e2189246a28320c435188709b03360453d51359eba14e47de807b12f9343e35b86b91a1d44761298738a19b21840e08fbd0c9611fc39a50ad900a488a836c395185541062a184e5091540f622391e69fbb0b1c8c14f959f2a4ba27dac015071d3e9635b86b9003530366068fe51d8e3e8635b880113e13a0600b801b0081303604f92d8926f3f947da89371d8e05c46064e6f840e3262196c2af065a0c7a5bfce7916fd303635b8c0c9c931ffc7c04d0f89a64c221dbc255076e340c6b74cf9a61a11fc9844c758ffe1e8a62ac64b0c82065462a4bb3888a1c4a421cab310ca0042407c0210032134c4038dee8ed3006489f88072621179e403809909861cd21e0c443171d072640284cd0e690046417801107822acc0e4816f0bce19ec9168f910a5a2e943cd87d32509179e00883c1039205bc35a809d1566486c655809d013e203c01088431f4a4c421e0d21b00220f043b4883f1bc2156498486c7099e179c9398d39105e343c00c4769a4361a845d987691a1e4a7a5d9c6a10ab24c2498b8bb2979b1ffc6e44bb38d4231d45e643c1907e0f02252c63f0a521b0a1e0d21b002237842ac919b175a31141889309156620cc67c8021250e09641f583e3105e18ec31f908d0f960bb41e0829f09fa2ecc252869f0b62158a67cd21b002237842ac919b175a3114559886919f1385e5d68c449bc3161c2c587349a1f00943ff82bb0f4618fc97192ae99f31b1c866930899574b841f54c758ffe0aec3d18c450a6a011a5e6c6a523ae005c1d9431186220c3439b4bad86260c5c39b4b819d022baa44bc20d148921be6f08ade9087008400e809d085e203c98747c795762ec455f4011802221a455947319cde2cb2387c9d30a6a272a304c855158d154e0b88609173511de03d88968023004423b85531c921c3c417913710de210c57887310a3216042f790ad15d62ba437487d70f151cc690d8771105e1f1c398872f0b1921be70b8e4924364c2c986824f0c821934836913723851f1e41986410c960f0c1f08d0e8e4716142c08cae88ef154c050801124361c8c21587c70b0a4c342c084768f8f154c90d870f0c82192c1e1816902e201fc04d8fa1092e1dbe26684808e1f486c417870e8e47486c00885531066028404f844f105e1c3c7d0817117360f0c5d68fdc8e1f1c8c29992d50c81) (ReplayFast.packedGroup 6 0xbd43b480b1014e10e443c811f057e193441a91e8823f029c3b488790906047c4b589b915ea2bf453385991e66167c79586d909ce2e1c2588b65034e068c8ab411f814e2f2c2598d6518de0b4407988270e22047a15fc67b0d661a8c058844b02321d7c05382f50ed221e415f8afd14ce3efc3db883515ed0afe08c80b10d661adc26c89bb0cf61a8c225875f014e0bd43b488791006379435c8bcb0966359463780f3104e1ca449787a523da469404c920d0f3a442c15f80d2925f38147df88490b323ccc53983f50b3e3284277826b1bb521e6550895b13522a745548a5f0b3212cc6b28f1f18de3c4c776880f8b3e1f7c41385b90db23be40d292b68ed3276458f8adb16022d0c79d84b31aca3bb42cf87df09de1b640d2812d01511d7e35186b90d6e1acc33d8fe51f4a3e0c00b918b0032429c6a080370ea2008c2598d6501fa167c0818f1f0fbe1f847768f0288971acc35180b10d721adc33d811915a62be458b8b3113de33243b0859f05ea3f944018aa5166a34bc32c8f2b1e261b6441c897b140e223447a8b3514de112c19e8fbf0f4a1edc24684e70f3a12bc1518b5d034e0f4a388cff70e510b463a884b31aca3c4c63784e71e3e031408188270ada4afa08fccf5151d046608f80b10232198c32089fb2576046443382d08e1f1d2c3a88ad68d13090464c461b8c1a174208cc0b1106204648b841a9969e44dc4238b35163e2b6c59e8b430b3e1f5440e411990721a2408c90790592193408f80b10c36418c2ff916d166a262c50b89d9163e2b6c59e8a77155a28e41d18c8516861d442cf87d519921eac7108cdf170a1b6c5c382f9096206a45b2461b8c360464344864d016210c46cd87d30e1e20d4601470f966a2c7c56d8b3d16861d442cf8c7d09e11a2605881190c9a20d489b88472365186e08c864d106a2872161cb0115b61d1c27841198c3602c408f864113f61914418811925ca17dc2ff81bf1daa27dc2c287e6823302c408f86410c8a186c16882c30a3220c441c883502322d3c89b92471d4a3efc8d942c388622e6c0b4816f08260b0c00c8525210d18e66ad8f868c37047c93f84390c8214640588831106a21845a787d3248d170e3d280d88aa71adc35c845708864abc0b883e507c618fc31c82c088af006415b913f07c5047e41a811e889729bc1f98b3485a302c48b442c3927a008c4d5893910f224ba08fc11f106202c43598839226e437408c8ce32365047e351867b230e20c4058811f0d721adc35991d1088644fc6a889ef214e005c93d918a823f20c40588b4f1a9e1acc08f8483226e445c3828b23164e2b4443c8b24823f20c40588b4f0d661ae435b867b023e3e944f790a7002e462c00c84b3127a008c3ea8f1e823f20c435188710f9644dc359883901621dec6a78de50d6e136408f82c3255e0fac1f6845f08b60c4c4a08299225e0b1c5948b4714ae29d462f8b32858f212413e42c38c7e05c42b18099211a39fa08fc4810c7e14a484683e4816320d408f80b10d66361c1618edd23c60a043318c2117da17e40e292ca85871fec35983c113e22e844f1411f906a047a13ecb2b14ee3ecc52c411f823e0b0c41880b1058e44dc13e86b3100a19a483c864d0fa621c422585ef0b86186c168875f077246aa225c4cf226a17042f842c384fa201c40287d3023e02c416386b310621904322851923d63e7c0df8bf3099e011c3998f8d00fa0b0c41c81ff248e08042258c611681112e89b8eaf08962b543ad8b24889731cc73b8fbf14d90b461688c7a84fb02c4163827d0896134439a444b8d661c442ac8d9a823f02c4163827d0d660f048df844b100a154c08f907908ae11f6222816f1f21115e40287131772432208fc645023e05bc3b4444b8d6620c46a442c78d6630845f692bb01a206fc26884cf1772011c89a913f1b3509f63a0827d0c9a44dc344883101621acc8ea8d9b10e210ec4f184d10b8217ba13ec8310f0202c435986410c8a3c4413e91f3058e2014396924323d50b1e35986451b36112c0e0843722b2278c2e884d10bfe27dc2fb427d8d661914320883107822e6c0b7841325e200644028d48816302c413e86630d462fb45bc90211b0e070426989e1141909f641a80b104fa0a0614082c58ff6361c41890791366475443882898876278a140cd870ff62de432291f30382278a13ec6b70d72203c05887fb137e2ecc140883104fa134c00f853508fa1c3a13ecdd1261102c641a82c5051202c433186410a3209f443088670f8d02c641880b1050219a483c866b0c9a0a2422b87d3100a201c63d8ca9226e49fc21d82c70ebe186a163c7cb0fa60ccc61d8f8d00420b1c8ff82d098771f4c32592c505a20ee461d42d185a245b47ee42d1a26e45b416850ad8ec22b4222bc0b120f2193416282890502115a43ac861215a1562388c09f2199115e430883123aa21c421d845308ae41f498687cb1f0a007441c82c705e6080486e916d1d5d02c616282890c82146413e88610fa6491c058875e84fb1904986887481630a0414482c5106219048ea87cb226e146432287110fa6201492392c510ea21c48f5816302da02c413e83ed25062b645a087578eae2ca2941c8491fb902c6058809684fb008423f8529058e1cec13e807e9fbb2d0c3aa8b2a84fb0ccc234827d05e521d632281c10ab11c4632088610896)) (q (ReplayFast.packedGroup 6 0x13fc6a78b4f1bc60ba44158d53088e112c43887190e8e08cc128872722ca3a923a3c0a710620e3c666801504e238ec3244719955a387453b44ff89ba135c22391e704ba3b8c281873709fe174226bd13709ae1d047ee87370466094c38844d79aa644dc174882708e239a42ee84ab0e7e357c119871088e32cf43748b2a85d345e417485490a8645b43698b1e846302c435c80a7106208c424184910f9e026463282c2846344dc05886b31062135c6d58231088e0e3c8f3823304a2353c5a7912f04fa112c8b28b8514e108c641886b309ae02c489b867b014e13746a982310e32353c5a79179005a20b423889ff034645b48af8e050cb20ba424585b911ee2bec5338af70f620fec03541a39a9e20b459e8b43163e2c040d185b90b3a0ba2225c44b16691c6689b86b90d6e1acc05388310dc214e423f873f1abe08cc897896d0e23382c6a9916514ce28846458a5c8dc33f6c2e884f90aa70264282825909fb13fc39b44f989861202118cd530cf6137403d807d0a7a375c32485190a5202641188d4f169e0ba441685b91afe2bea26bc0b10d6e1acc05388310c2217447ed80e91c76135c223813d04ba094412b80450efa11fc28644d79c76184489b87cb09ae14e403f802108fe14342878053045a1df4897873f061a0c4c179929312d9135e71d85190c2219ec03e853d0a5202642528231a26e096439b8773225e37bc2558231104e25b48b285dd14cd12966f184618a1a143c029877c8463354c89b84dd04b21cdc3a0877305d208c47f4882d054616e43c88afa885344dc7ee83df1f7e45da1efca730eaa29b2174d13722f200b4416847113fe122c47888f5058e45b48af8e050cb622341fa83f914bd0b1e75789d91656435c53b42c39a9e2d3c8bc42718efa015428840b18d721adc0588fa51f06005c00c8fe1004624f43aa87a71a0a371441c86b90d6e006400b8fa5127a1ba448380a709ba3b1c3d887ef1a5102c641c80b083472d0c59a8b2b0faa31f2058d27f088602c48468125a0aa4bfa058c44324fe02c435c86b3014e01f424d81a30c9214a450d855307d60fb422d82b706260264117829b070e04945b18270853729c45398d7d14ed09c6912835f0676457c549422f81c618442e841a3888649fc03e822f014e126c41880b11a9e44dc3e586b90d6e1acc33d863f02e2068c240855301320fb41ef92770e3244bc13e8d7d2511068e24d85630b1e14f403d84ab09f613f427c85d101da2d3c6a781a3212a04f407982330bc61ca457c41a3969e27fc0948d4f226e068c1f182a306260c2c14d912f04fa465440e8df90db21b4c75285e3030e09c40d28ef91c31068e22d84611b7902c622186b90d6e029c418887104c6068c29c908d0161068e438913700fa126c1179287013205c462292af06260c2c1f6845b1ab6068c1618a7114da1ba416342c39c160c4c89b89df0ba203541af8829058d098e24884c30e7e120418984a483471dcc14c40b19922115c04c40a7906a029c4188b4101622aac5948839168e2d3453a411f900604667ec88708163029c08c88311fca3e8493492a2814f20d441c811f034604643318b790c8214b419c8bed05d206dc37280b10eea20c45a780a70c1a40840b6809703d649a44338263059207040d081530d961e0c427861f10c21f4c161844b09ae10a45bd9196885346bc19e8c811f7e47bc8ab92270a9a0c04465923311ce2d4421444d795322a8c3a38a9c88972cc45378aa5169a2c8a161c2c316690ba641c81a30cc604645bc82e90896200c246cd291d8e415c70f8fbe8897047c0d186630c822fb41748119204214b45bc886110ce1e5c2e1910b13d90ba641880b10ef6068c3ba8119023e198c8108b7924963f942258fab1fe224dc4e18d41056a264c4f7918b1d02429c70f890711de008c05f86e7072e317c5be8eb504020a6c901874705d212143ef83e3082a3d82225c1191fca3e8496e41a39072068a168cd9b087621c2038c0fd073a3da403841a385a2047c08c80b10896068c831848d100201dc2e084b1a042191426a81bf17bd12360d180b10896047c831927f05a204646cd843b00ee17045bc41a3889602c425887d3091a0b0c0d18ad714c62a647df87b7106a2b420d1c70f014e1f4c26b88350dc2068c57e8747164d068e799859f1852355c40e86590f6e068a370caf50e8e2c520d1caf714da12cc6c181a289af1f4c54e8747106a2a8a246c0b109621f4c5698b1716622cd43b0859f091a2072258c44b096249fc08f82d11176135a26ccc991059135e82b8d291d8e3efc41a8e1e8963047c08c80b116f214cc62a866909ae16bc370448d8f6e20d4591444b823e0464925807d24fe10c4201908085a3047c08c82bf90063f6493f411f9062047c5a08831023e2b643518b1d01622ccc08c8d511fca2aac3598aff168e284c4c392a7067a2f042cf8c810cb619643a684b30347139c7958fbf111a1edc47a848c823f20e435986a308961c3c35c86b70cf604643af811f1f4a3e0c82b8017231600648538ec71a521664799890711de00dc0118d6518de3c4c4078f3a823f046440182f50d661a8c225875f0d721adc33d80b10c3e029c3b4811f12c62b5c5678a6315323cdc79983f3067a32047df88ad0c9a1e9444e91ed127202dc3ce82a32455047e33d86b30d46450422581190ebe) (ReplayFast.packedGroup 6 0x2ecc11881a30d721adc3598831106a078c131863f0a5a0b0c2e880d501da039406681e500fe483415782f105d640f41768a7515562d1c548906d146d0bb6176843908d20c7c12983c485db354c5a98a61152e3dcc56240ed81da274c03c8ba523d90b0e2e3855301a6379c771825d09f9098e7ed87a30ba20c4c5d6877313bd08c629a84f883c7184411785d10dc203a429a852d13a601fc84891ed05de3fa20d1c6b90d6e02c44188fe51fe235447d28993002e3e0c0238023120e2834092c0b11fe2049441c8c0c824b02c47f28d2913de029c26e88351386387c90186e718363dfc3f740cf90723b7a058c0a7106202c433186a30c162fb441a86410f96033c24d8c8d03be027c05085a90b021b9428a8867031e078c03f883900a60bdc98691fd024a10340b941259a9e44dc89787cb07c20f741798abb04022df456140cf81621a8c33186410a32029c41a8bed0c161744067915910ce07043e38860819f029c05886630d46182c32085d117da20e476f8125106220d40b780cf10ce2d3c56191370c7627b461c905e824b16a42c08124819f1a8c5f6816f014e182c33185d110723b7c32083c10e26033c29c85a9098e049637281450a1d033e35183c10a4a16ac13189e2816320e4092883121ba033c2e48125014e033c24f848310620b0c0588641019e32342c080a723e2127c3e581df0e69033e41a81251062437441882310c9a049405880a709ba187c1c08b4f0172033c71d863d058e14342fd846103461f4c3f342c78b0211fc7de40cf870208c4335864d024a02c405384dd1062187c3258f5d09ae05b406782c70fce1f4c2e085f103472d3c6a781a322f212a48a48bbb14090b1e5a784dd05da25e416344d7824a02c4325838108123e12230c4dd0c220b1e8b682c6870308c4334864d0162029c1c0864b1c76170426b801f08c1135e11885c101620e043258e3b014e19a432684d70042118629c846123b9135e11885c101620e043258e3b014e19a43269297098611842864381814e02c4418823123aa19341c0816d002e20144f484618ee60bb21c0c0a7046218f427c85c1024a02c489b866920f219341c0805710c21f4c1768215049e07fc1518847167a11c43c642eda26e135a118c1251062437405380b10c8a190428c812509ba20c41768d4f081245642e886110bf612a43e98d4f169e12a4752844b226e1f9c1638fbf22be2a9c1188aa888130a3420442ed814e02c43228641024a20c48ea82ed00fa01e42308713238e05cc7c68581261a00743f3873f0ee6097a230c0b10c8a04940e088610fa6190428c846122be4a84639916085db20c4058864523aa1904176816d25850bb605380b11a6620c432291d5226e190409282ed004214a440485391f1a17442c08723261a1cfc308877304661c448964529824a02c432086450a3201ec0b981c110c21f4c230915f25422ec48b0447d877e222a230c47109510bb65b782ed00fe4a5c0b1801a85db01ec294809702e5049641c81248563110c6734125906a04920cec01b00ad04960588831024a2cec5a08b29168e06748228b32833b20c45a38b410782352440292a302de19143268c7e824b02c4053883105da41e433485c10b92352423e874d08c211040ce8871211a04947c3880d05622dba230c831014e02c417686690b8217246a4907908fa1d345a791370c9a137438c80a701620bb433485c10b9220c46a4907908fa1d3423086e310191d3640285ad04c51c6642382c7a26e2cf45a1898b142e276458f8b2b14ee28e459a8a930faa4894882881d1926090c2cb859d18b211b424588f11af20b1c5b384b90b72035c49f44618b1215fc230463b96862cd459e87d5226e18ec2c7881c8dc7029c176864d0cd218444188b4f014216b489b88470c77353c89b827d166a32f462c42ed816220c43208645173614640b78d49226e1614176880d20be0fb4438908d0a5202646f8820110923aba176c7d30782006c00c8c4084c70f045dc80191d02143a058c835016108c66a987d51bba1e4c3d48b0114ee28e45498aad244a0f345cb40b1907220c40588b29167608c43269182846320c405890dd106202c459d8b290dd23544509861f08862d1c1188807169e32ca118c83116522d043d38d5108862d1c1768231169e20c45948d5108861ba4509861f196508c64188d5108861ae435b80a70462098c43842ed8dd2311464882a30a321e42118c9950462115c1769286816321640584543940a2eec7ef44a9a26e1e2c9008948816320e405840d1a26e211c8ad40b181621adc32686b90d6619ec053883101a2005c254854281a302c432686b90d6e03447d280191fc246c469440d181621acc053883101a2193433d8543a26e13740d1823109ad068e5a79137108e2ab453b833d0345135e423912c81a320c4221863a81631ae435b86b30cf6029c26e80b101a23e947c180170032429c82b8fe1004624f447780370f4e1d543748d050e0a39e4174848b11e2135c27fc8391d8d135e3748e6f1c39034641c80d0885311fc6f142e98a92150c36942318ee63e02068c0b10d721acc33d80a709ba20c411880b709fe120c8d690fd02ce034438c897905d2111c37142e99aa6135c2148d4f05d11c6689b912f226e456c8b2911489ff08c405b801f003a44dc05886b30cf6029c26e8831045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec6978f2b18fe3efc32c8a65111a20dc47a8ae5249a324a131c7a915c626d44fa8967159244e43b08f2b1afa3efc650881d0db20fb453283210fb207342348ef7077628a20efc3cb00ae049421c82f50d721adc33d8aed12ce27d45718ae915d6048c5778a471a5e31fc6be865907da115c131827115ca1dac0ef42719a0a3d444c842638ec635f41f68ae318fe196469787a9136a27d44b38ac92272328436c881d06420c940e687d91e5a23ac2348ef716ce28a40d281a70762321c54042579bfe2aea118c76d1a1d085670e8a9683ff1dcc88e41df9c2e179a0b6cb19162a29ac7a88a4c824b015c55940e58e1e2b4c3b08b3081b7354c1bc8a9314ba320453d40b1813a02842ac8d86814f0b1c3254071888e095c1c740578162015c35186630c8214b45f68b7900e2059c7d5816d238e20e4401812510c210e42e1879680e320e405880570d462fb405388350cc62de481080711062182c06d848303be3fbc0db8d870dca2d3c2c7886701ca21820efc9930032011c506927481b702c402b86a317da029c41a866316f2408403888310c16174476f80db03b2219c0e086e51b0e21842c78b4f01cb1f4c5628ac110ee2aea06dced5132600640208047141a144c3be8c4b13d901c604e8803051e039202bc83900ae02c4418807101b6172408f8b7923ca1912092c27f241a204206dc071016e029c02b849b093e02c441886b30d6e1ae42d680171fca200c2e285cf139618fc06980f3024a036c08681e50efa485a06dc483093e07fc2e2849b0b5a19ec6a98de70252036c2788b2712ee280c58a8a6d1546473c1f98fbf1a5e0d7c3df87bd1141036e24181ff169e120c22586e7199e036c0299018824b04940ef87d105d60b9418f823304a609741c98e0b042908be3ae8a54842b354c1bd8d811525077e0ef8bad0f3904964f085591ea61cfa06dd07b0e12036c8ef820d0f6e29ca06dca590f6e2952038c0a700ae126c248849f090602c441880db024a2d3c10a85c90b8a173c08f86410c8a450c0d09269012e05cc7f781b7037e02e40ff82b310c217c43e9879510e23e541178055242608cc1268070845f052c66c847d0722116c23182f30402112c1178fa917861e64931422f96563af452c42159f4206720ffcb4116522d1c3db81fe82e748844084125814e126c248849f01620b146c387fb16f23fbc2ac8f530a09036e05380570922127c24180b110621acc35b86b9024a17242e28173042a036c401828f05161df402a8f94842b20c405880570906029c24f8491024a05cc2e785c50d721adc35982151f2a010400c909110061e743d281ff089641ec8b184f0842b126c248849f03be1df43e882ef00f221cc76a897883ff2d045948d37166505ce35c86b71fca3fc44e18d5113de485469441258d721adc3fd85051766274c27a8c6480af20e402b40cd965630fc59a40578162033402b82c50cd241e405381250b8217340b9801f042a02e40ff88010b5a005c286903709b507fe058883110e221844d9843b002d05ce41880b1019a015c16288350b820494334864d014e05cc05c819d0b5a1434255822f247a374c00c81ff05a108be02b85c1016203341628669024a05cc05c80a7033a16b428684ab106220d483c864d09b649e40ffc7d303fd08567d09269002d07fe5a7844b0e4a1b9c5938aa31aae2caa0d1cb01147229dc54983a31ca9067604f85331f0905ce05880a71f423fc4934819c824b0afc05840579072015a072c09d1fca05ca02bc0cd0c8a02c4418811f00ae05b44484057814e033432280571dbe17442fd88310162047c41a86411c7614b48108b7901ca0a0405c8b4f09b614441388041003206840b181c100fe218410a82b30fa607fc119824d241601c66a9883508961cac76b803f09e22c9c4bb8a03162a2a8c5188a8915ee01c479b40e5819a191441880b1023e40845bc816f1a923fc49518f830ff6008c483812480af029c32286411c7602c4296902116f2184411785d100ae03a47f8897d050217c405c84db0a19033641a8839019a068c05880db100626fa06dc6b90d6e1232066c83903461ae435b8835091a20c405380b10d66068c066883505861ae435b880301ca0bb400e801f1bc6036c22381e510e209c43a3917d12a1036e3598de724b2036a0f2c251199a21c206dc1e5016e02c440188310d662d3c33d80a709ba379c069863f136e416c4e587a308221e9429e8315061621c4234839101b629d45558fbf168d036e6a9823120b227fc17b8263055e036c1968e051f7e2aa455186e71efe306c3f7907a865b2d0c4ec8b2b16023f8c83d8bbf040e2dfa17bcd5314e626845358a2114be29dc5338a5d1e6e2e5c20c8070855f0d7c13182af06c20b6417b8fbf07f626a454e8aa318e232ec0398c9885ef27645958aad160241ec03983f116fd0bb61478dd7051619243be80551c7610a4288428f80f601e44e587d10a6a4862145cdd70c9214d4296809900fe0854125923681cb02c440188310d66029c0d180cd106a0b0c35c86b701aa171c7ed85350a5a38ec214850f0a1a09c4147828b246e140c04c81e301ca01fc196879708722b1485e8c2b152d0b0e30885d11fb614d471d84a4855f2a4c7df8a7a84c728e47df8a2484632cd45378fbf1549078e22390d881db48948248a20819b20e405380b10ff6) (q (ReplayFast.packedGroup 6 0x15c06d8c0f16f206740b3821c81b7090c0ef811917be03cc0b180db014e0a146cd841500ae20dc54d8a650e2e321c549411983be029c02b85812535036e0ef8243014e058c142805701b614cc5bc83c3230a1e6a06dc24302c6015c89b81a920ca146406d8ae715d2377457540db814e090c0b181df050a04640d490650a5e14942f78bdf01e6366c2298455082a015c04f82f30c0e41ac4fb9061003a191432683c301b60dac641822a81b7036c912916d14ed0bce2f78bdf00ae1874087873f252e1cd412787808353029c12181df098a160426886410c9a06a20b1c0a703be0f7402b80a70486077c43884311b36161494d4119850a34046cd40b98f021cd2053c2430232077c13180a724d20bcc05c837f089204744388c4317be17c41eb83c505ee13cc1c4838f075e119413081cb03f2058c6fe871e87af015c41d437f83be090c053811904c649a4179837f078a21c421d8d9b0fa6077c02b896713ea2b8c5778a9b15022b9c5aa8aeb14520e7479b8dcb07ae2fcc0df8645106e19348de43d7936a259c25588370e4a299437883f31eca2e0a1e2d26900ae044c1578bdf09621dfc26a437f8486029c02b81df0232098c93482f3024a10ec2148d9a85ef015c30e906285e7029c0ef81190486098c6c3843b02490abe0898fca814f077c121811904c6029c6cd82af10190b1e1b690a8855f21c408c81df00ae2b8c5778ae905ee0bca053c1c50382029c5ef4263802e4ca2121c05715da077c15783c504862004806853313661e8c829801d0339090e02b83c5055e04640ef826304861034092843710c21f4c4b389f515c62b7c5778a9b253e2b9c5aa8aeb1e663cdc6c188e9115a06844da89670c3e0cf41f98cd914520e8c7b28bc317060a260ae81ef07ad090e1578057078a04640ef81250512259c4fa89b515c62b7c5778a9b15024a7c57381a116aa2bac79b82430fbe4982121c3431b96360c64c82c71706090c20b810106fd0a266c387fb0511098e1e282af00ae04640ef8263081a21c421b886108531f4c5a78ae712ce27d44da8ae315de2a6c94f8ae515d63ccc0d08ed71cba3cac3db8c1b19a23efc733850684c710a41e2826285d71f8417542638232015c4b389f5136a2b8c56f8aef15362a0494f8ae715ca0d0c0d087450dce20b479984430e5217642ea837f082e098c57544438b7216dc121824116d6326463b86851f2622cc39281d30ada1b62214c057055e04640ef8d870ff6278c21d8ab2882307f412f440d9b0e1fec22489e2878b0abc0ef83c507bb20046a443c5a4a60f1210ec21d0cf10f160ef82af25ae015c08c900d253d0abe157805715d90bb659e8b430e96453a157c61f00ae0bb41578ade87272a0c1cb8a6687032a3c1cb8a7284ff006c13f432d911a31c443d82c702023da2176c12500ae2bbc57481df15d62b8c08c82f305da0bdc04f880510c21154229891f0dd2338487f864d04020dac8ac864485ef015c5778ae903be046494f843b10c2247c3e98c7285db077c08c80571a92100440282ed253d0bce57587a914ca3efc54d89b513ea259c218812310c2291c57587d3100a1ea43b1929f03424342176c16f088a0f92157cae3055e2bba175c2431dad0b465ac825502b2433c5dc415984aa0562163cb67170604044a342c58ec21d8c522422f85862d041178b268587369c7478a56857f0a3c5a08b270eb62b5a147c2c30eae2b6208cc0570232486c0ef8843013a201c5c78447087220fc43a411980ae0464576411f803e0afa08cc1df023e015c5758057051e077c8ea8a9b02321f4c30f896713ea2b8c5738aef15d22d543d48f37108e377440e8cdf18d2196423985670a3d0b0e3aa90ac851f110c147809d0142015c56f8d9b19de0c5c438863903be110c02b828f1fca0b0c56f88711b361f4c1e0914d1502048c63c8a468587077c02b83c115cd0afe260906a851f015c147910f00ae0a3c5778ae303be187c08f82ae85672c5c3a58b1a855f2ba457389f512ce2bac5aa87a90faa31fc8ce8ddd103e20746c186590cb60b542b38cb0851f015c0ef8b8f08722aca108c8bd04210a2e71d90e6850321944f641df8d721adc0ef8057253d09fe00b801924b909c601d8d4483bf077c0f2c0571ed5077e0ef8fe50d66015c138910f024a10e417a867b0c3e259c4fa89b515c62b7c5738aef15362bac5aa8263150234bc79b88ad04fe12dc5b382810bbe209c64c81e514ca427c41b8a4715ca081487f41e580ae3f9454d8aef10063efc3d2879d0546079438a8a46850303cc0d581b11886455c532427f936a259c2ee85e3104e32640798729141208dc5234263868634bc7958f3704c612dc5b381030832177c344837e84e3015c57681df00ae1acc4018fe50cf62b8c56f8aeb15de2a6c6978f2b04e23b8c25585e301e640f2138c0571fca2a6c3598adf136a27d44b3880305ea1ae435b867b15020d0c13184ab141a357c1198313148e1e743d1839b0f4a14d431f886f06f63efc28280f321c62992131c5e31ac6040c6538dfb1d51077e092886500ae2bb402b86b315be077c33d80570c3e259c4fa8ae315d245345758ae716aa1f5478f84b7096a2bbc3d48d2f18fe35f43c5923f0cb20b5465841df80ae1acc56f812503be015c21c82f50cf62bb45718ae915d62a6c577826309ba1ea402b89f512ce) (ReplayFast.packedGroup 6 0x2d6426782550eda4c2c0ac9017076635a47bc92ec88a3146c3f4878a889722744b844498d0e19f454a8057150911163288ac48877160c087440f95e2015c1e1440d87d20f8c0e08fe68787361456f43b7960e2c443d68b0a86ff094466642f79f2237341f2429190622bc2145c7b91a1509ee54a8b37047a24a2110cbbf103e334416982690a0d085e720838b07121aac35389e082871dc41db41278e624602087c1c701a103ae1119130814b30d45ac8435175d0116075821700fe014c0878773077e089409380e105ee005c0a1855d014a01143088613098e20dc1458de101a619040918176824f03ac10b807f021e0efc029877321ee089402286070c2609ec41b81430442130c093427b8ee61274247809b024d0886075821700fe043c1df80530ee643dc11280450c0e184c41b81430442049e4cb80971356049c83e80570fa6328c85d4221808a014c08787730c22184c41b828b09f1085e087877306fd049e4cd89250046359c670410f906e01143088191008a1844309845281d702941df80e703ba235a022c0a5077e014c0a68c4b08fa03ac07081cd03ae043c02281270442085c148827b243600cc9744291842e0114052847d03ae014c1df814d01d61dcc41b82250036346213dc27b25d1085e052847d00a60efc0a680e118961114075810f008a075c0938221008e130c23f8291039a085a148d21b006619047239018844317d42608dd2808b043c0528c570786043c02983bf014a053407584450522486c0198045066601fc2d3852523c2145a022c3c3014a014c1df814d01d6486c01980e1088a0a7c67d81f9008a088425f90fb00fd0f0e22280530ee6131c28a85a700fe0dfe110833319f50a46052847d039a014c1df814d01d6312c10bc837042d09ee3bb821787860dfc10b8adf15c2176c051410f814a11f40e68053077e05340758c4b0cf6043c70087770ee61de4019837f042f1b5409fcc1d15dd043e052847d03ae014c1df814d01c2312c06881271cc6014c052847d03ae312c0874127842e376400c410f8be60342085c4c1097e034636080570d8d029609380d1081a044c087810b014a1de4019813f088a05d408a83bf00a609ec207833106320a5c956821700fe010c247852b0521103e76a8451098a10041f482b5057a01fc021848f0c8d09ee21c8d3f1da90346093813f014a1de4085840d0eee20e4089810f00661d041df80530f9609ec021843b042e120c85c8b57081e376476a8d3f1a9e446c339858d0d4e034460e8c5c84f704fc222840d022a20e408580a50ef200cc3bb80530042130413d850f091e102c03f8221255a476c1324445877e039c221c1dd1b3109ee85c84810a9e15e429d4127881a044c087813f077e014c093843b0982143c87c813f077e09ec6cc81dd07b909ee1df80e7027209ea21dc043042e376476a84c50a1e15f46954127881a044c08a810f021602943bb8741027e0efc02981270272077421d8ed507ba123c02182171bb110ee24180a1087600842478265255a01fa21dc0431b76100469f8d2b140219ec7824127881a20e4052877716ae1de4089813f077e014c6cc80e704f6123c28182171bb23b5469f886b0d4e049a206c0a5107210ec3bb810b081910ee41c810b014a1de4019877701e60f0a019c05700651036433819087870dfc56f8d7115c10dfe58d8b1f162a307467041278b56143c2d986e4814b042c09f8053024e027c08981d7106e02941bf80211a3d0dfe09f83bf024e075c6cc810b0222014c1b492c8824f042c09f83bf00a6049c6cc840d06fe3b5426284bf07860074086826508ce0a7a1bfc13f081a042c1df8053066233ec14f821704a20dfc08784c10bda4bc2093c10b027e0efc02980eb01c2039c09c84430a0610ec28984bf09823b54093833125dd110e0108217106e2f5c00c83c3098a346221dc503091e102c03f83330885042e09f83bf00a61dcc112810b1daa131c206851501c215fc61a8c2f024d042e3b983bf00a643dc09f810b038a075c04b8d990986039c28a85130aae09ee205897500fd08961298331053d050e26385a70a2104fe09f86130c2e21aa09fc4450ee604fc1df814308920daa0a1c617088a1dcc1df805321ee18443098201044a050c1f6843b066209ec22b443b80ae1dcc14f825308c210ec0e38d870896449a231cb0d163635c457e4461a13227a20a1c4450ee60efc02990f7028610a422b827b08d2216c21d89e888af41fc76a810b1ebe025a222c4450c26184441b845380ae2bbc60e91a888973074425444988be33ea222c8370c220642221c429053e11a41c282648853028404e8331053e2784234440d877e014c6cc85150a2607742ab83dd881643c403f437f84ca028404e837e87af20dc41c8190878b4b3458143c38086049c10b824d05390dfe26d801f024d0bde08581d711ad0bce1d1834112210a166a382070f621ba469e8c9712420d4c1fd882d111a392c75b41ed8be2044c13141d183da0be416981d0848729ec7df8a5c843b16d44ac41e590b2216c0e541df84661ce20d4c1a7034a0de20cec01b2289059e4018ce882c7219c55f41258036005c00c893c8233408c6ae881c814f219c562405780ae45cc0f280a681b711fc26940a780ae2bb40b181df0486029c1428d9b01b610dc09240db83be029c1218163050a))) (q (ReplayFast.packedGroup 6 0x5a28dc76b0a091446177822a8a0b378498444b7896e2c1a27fcf0112ed13f63d2884889eb10bc1f144f38ffa1ffc00b44f1a0ce2bc226bc42f002d134e3488b00898f17dc2f884c90c3912de3aa8b0c89531f5c5a0409b960e2c2c6828b0c813342d41d54097812e026c04c8016894b26e44fc896b16022c0c54e8afd1a622bca20bc1e10c2611f21d9c4c91abe4392140c23d1a9509fe02b8af283d30b7c19a419d953a0d0c54141599b6a175c717412597fa38ba081c207001201cc1ae8189114102fe5638057156d01de0298e41022a330c0de81e8808f05641d9825516b22ebc0e2838a806f1e1c3164035807600f449489a48047214c184885680372a544c28a828033380497440178032006c00b899b017e3f8403b89ef0036067485d80170032011c864876b231614143e9802309a6015c4fe8993141a049401a8eb505024a8c48388ef006e3b543d4827f1eaa21240c68d670a8a16544d38f0d247e2fe45c3832313da429c5b285b50d26177c08180fb133e24d41d884b6817f067485d8019002e006c011804700ee27bc4c98a0d024a00d475a8f51017d0676427819d00ee466c4f743ef8eba3992131c7b3108d06760ce88530cf6098c00c80170036067442a89ed07de214c33d8415130a244c916807d2496269a1f7c0351d6a006c00c8017122e0fbc20a878508363b1c7cc899e87df006c00b801900ee27bc02388550fa614121b8c36106ba062416e88e0833b1f4c00b801b003201dc4f780470a0901de4f68017003600644cd801b0032005c4d3837100ee0cec27f407785024a8c01a8eb50ea601dc85d8371047a10641cd819d0036006400b890711de00dc41691bb0d9e1bcc378842107de33fc20b887a883331343f885730e55105e85380351d6a0a04951801b002e006411e839b06f6011c76a80f517ee24d21f7c6cf1da23a4c67f43718036005c00c899f006a3ad403b90bb1daa264c8498ec706e21e1448b437188560e3a101c82b104e1d4c6658851237506764138281254600d475a875300ee42ec00d8019002e241c4778203214e3a4c2dc85b7033a1a6c2ea9250833b01dc85d8cd30339080e14092a300ee42ec01a8eb50032006c00b8047120e23bc01b8ed51a722f145fb92f10bf2462c49a867b1f06012c1d2885310ae1fcc75f84a5142220d47f040bf9d8e20e44d340778032006c00b89a700ae27f44278721006a3ad414092a30036006400b890711de00dc6948077079635044f6886700463e0c6b38ffb098e028c6b885b517920dd4081867d096a1f84254407780ae27f400d8019002e3b5403b899f082e2fe485385b513da015c4fe84190cae195400d80170032245c14092a3006a3ad448388ef006e3b544c98371188612dc763900f076202fc1f78bc306be24d4416888d0406035c7d144198036005c00c89171daa32044d18c431d8d105e02b89fd1daa006c00c80171f062f744d18c43201d01de00d80170032245c14092a300ae27f439080351d6a011c48388ef006e3b541cd823d1c0e106420b84d7214e2fe45e280771f06359c8c5867b17ba0fd478444d7873608f4703841708320d0c5e48efb139d131e02b80190036005c0238ed5214e2fe45e280771f06359c834918a86eb08f41cd87530e4e20a41bd837703621bc43958f1d06ea03f40808c7717063b4c6ef437187220e6c25b899e806b27b426383711f0600d485d88530cf61a1c131c263214d131e0ce80352176006400d801712a90a5e73980a90da90106328925a806b264c02b89fd06e23e0c00c801b002e011c01a89ef141a008c4cd865104fd00d602084c723163b544c980351e1e015c4fe83711f06006400d8017008e13cc76a801b0032005c23e8611134d0106263918b1daa264c01a8f0f06e20a04951801b0032005c02084f1126a01141df8ec7017e0e5c26b80d506c20804233829689af131c26b918a89e33c3c02b89fd1f06006400d8017008e3b5427844f3926a13c610e90a7178a269a26bced506e2006c00c801703ba25e44d344c780ae27f41b88f830bd2429c00d8019002e098c33d80231992359c4cd4371833a0dc4853801b0032005c26389551816098a269c2812546006400d8017008e264c3a0874b0e7627ba1b8c371098f219c85d437186e2135c8c586cb0032006c00b80471daa264c39d90c30eda3c3c0118fc51336131c6b084d289af006400d8017008e264c4c0837193de006c00c801700460dc409287dd0036006400b8cd310aa19ec3488415122648d47878b7309ad0dc614092a30e96006c00c80170dde32dc64f8a15202a175420a882d246a0dc478744d7a60e245a269c2671daa006c00c80171c3e2124269899f214a185480744d385024a8c70f88490036006400b8925004633840c6875b120e00dc6d18b6516ce2394469865d00d2166c74b44c78d2216d400c801b002e011c48388ef006e264c60a8c1110a63aec20a81b10fa60c2491a873916ca3c3c3b68dd512490a064f6828110d23e0a258c69119a50a0614090bb0962429c34380190036005c94780228963006400d80170962269a25bc437071912c62fe8d3889531b4c36a87f716ca167445788cd02f6148431744a58b3234bc7968eab1dca2d9a246c601099217d223fc66d1b9d11962f681c7261111866f09309038e17ca22bc865156d114e82e873a8767) (q (ReplayFast.packedGroup 6 0x1e1c552876b0ee62a6c41c877b15591e1e3cc8a410f421e1c55747a18bce1ddc88f8aac8f33179c0e982670e4239ac3be47938dce20b460d83531091179e55685e7154a39ac3bfc7872249085e1d882168bcf1dfc3c98c2f0992179c5b847938bf62a6a389c4c90e251dfe73587870efe2a7426e8aaf1ac22ab454d916f155e3d9c424818d03a62aac5548da315461d544ad89eb135220e452f8f7f0ef6099c2b0854517d62e222b0c81d104a1f8c193856111b11dee5518a5f1efe074c5558aa90eaa29048c785bf0ef51e1e54b8aa910ce2a8402b8a9f0f0e365455647879cd62a8a3bfca7b152e2a6c5568835154620e452f84dd03a62aac3ba8a41231e1d742df8f7f0ef72a8c4ad89eb1ece45bc4248d75031a3cba3bcc1b110ad1dd612a8d6d075e340a3b8c1c502411da626491fa8ebf29ec10b808a8eaf167c644882520460bf45b3474d8d56044c2464747903e20843b085a08bd7057c95e8b888b473654554408b8116104e55581d390622a6a045caad154229ec4ad89eb13522a6c41c883514be2a8c38b864d0ca2196432d8a9f00ae2abc0e983a31efe2e1c638888d110a23ec47a85a308262a743438c19004617ac04581cf01f63afc81386d90bc616dc64c84e32082081c0288ebd097517ae47384248b47015c557895b13d626a420a885510ae2a5c33d868d086610d4320873d20ae14cc5534413907204a402b8aaf106a2a8c2d1841323ce09743a18d330c8219147888edf0ba217ac39f87d30ffe31cc55347438cf617b488c441388261ac435a90568827190432287430826415c2688723023617da3a1c11d0bee35a426792088b47015c8ae41d394f62a8454d8aad0e2e194454f8057155e28943a1865b0cb220d4551883914be256c4f589a9152e0ec47bf885700462e1c63884151d5624341c381b10466074c71a8a9c83a722940118f7f03a61b6461385df104e20ac64c820703ee43fc15585a30eb6351a3a1c67b0d0e390c54e47198d1a402436a4717953620d48b78aac814b1db40528d6c81270e240498a9c80ef0ed43038076890f3a0c3838705040e121a38aca890eaa2a3a389c6010a9d1c460e390b08af70ce42bd86a70bdd1b8e58f859f1685088603482208897015c225440983861022370c75518f9114637784508d8f1fec4f446c18e863f8a175c74305d505c602b907482cb1fec3cd409782ca025a0b5c16b012d046e08d809681bf037c04b40e381c6025a070c0e1012d03c60b88096816f02dc04b401f803e03c20bac01f02e9007600e81748243007409046b994b209d456d46b78142027406881668d67014c5af44db961a2c4c58492db15e5008601084da88c7392423146afa06a29d2342c0f308f919ce8488c748c7332d41f5453783c2184c3724463802e1ff44f4410d8ba61b2c33e8673225502e656b864716821b2c2e98129141e27444c180b91662448c34240b9951e0ec436585d301722d1402b8b0d08c603cc61b8c43155229cc7608b4281731a1c1d886470a6e03cc42985e3021a1f4c25580b88a6f30dc5e79248821b1a1c1d886cb0ba6214c2f184630fa612ac39a8ee310ae32bc29b8415021a30dc5fd9248821b044408686388d5b41446b646a3830a063436a468995ae448c3238b4116621b2c2e98129141e27444c186858bd22c3402b8b4522561d4436585d318de3c4c2f188270b723134394910d00462e8c0d88d44842f045410b467981e624a2339c057161919ae7888c1313121e6a334c08901161fd20f3c389029e05340dd80e903cd191e4188aea8c7742cc21a873b0a0a0e1485146179c2a2cc2165c8f111ee22945b38b8300d60b2c34185bd1dd50046418801088932a1c2248a82828704446024011a436015c00881430c2e2a6a31cc713012d18be2f88f9d0291185e5788a8117022dca302c4cf0e6917f64008803002d0c5618a8ee301b631d22faca830b6a2a12069c0d3012d077e7468a6c822f12ac0ef4043822e010a2f3c58b0a7115864f589a9011d13f62b782a711a2240c04786972291074e3438c190046402421288ed117234bc0e941958ac201b40ca449994b213f452683911c16383451e83a3143e17d402b8a5b0bce279c5208e3514921a1c52a883d19a629449328cd9212a0e1c00b810d04b645fc5b685fd0c9a4c8c5238de1093248ea2feccc919c229149808a4e8beb28f42f38e35149a292c524867d147a179c52c86510daa212c64081cd07da0b7c52044fd947a38341c88e0b0746296452a886714b6205c52085e7143e078416f83ed080642342028cd9212a0e1c08684fd02ea17d46be8a528beb46e49188387002e33bc6f644fd87d607f41898261195613f429242df88d217d416f83e28beb425c1c345e7886e10ac52d88171481114e22987348bb7299c709868700ae29e22e7c6ad0b9d17662c580d08b9f1abc00b45cd8b0e071c00b45c98dce1bb41234487852a121c5c345858f3a16143d045c78ffa18122e2c3af186d113e04f80a1089908863a18fe30f7608820e0c3e907c6070422745c38d7a005a0cac3e511f2065403f45c18d1a3ce22c6d0211736025a2bcc8651571159e15e83e8883b1fcc20e88548ab31bc471e4557802e096484887ff063d076e35581da8aa7133c2a7c5ef0d4e14e62f984650bdd06e60dc86e48a53005c12f92908a4b42c43cd80250a4e) (ReplayFast.packedGroup 6 0x247e1f9884b0cae3efc2a68903067a247c49a49379d3e3c6a497c3f3067a0f548f783011d3d20464978fbf158220445594935922620b2497c867123524967df8783106a367248fc6291c9607bc8f7491b80ae0fcc425813f123620d46c5491b80ae246a152c2a50f21246e1f98fbf0f6e2c6c5ee8b0c922f3dfc3df8b2692270b6c85781f0920f20c448d8b4d15d5136610981f10f6e274426c8afc9207017c02d8083010a01740408f5b25e63efc3db8a0e83e31c0c0f848ef80ae26f2474c8370455238602b88bb968a2d2c02b88bb1a222cb246bc3b5002922f601280169177015c92f48a19fea2d2a43cca950736296a2cbc5970cfe1b4a439c77304aa42fa1f8c3f1244d21361fd865b1099218e216905b0a5a48b225dd00709750d2637683488f9f165c3ec86e08f8f499492a8388826f06140c481368d930ebc50483890f8e1dec3e785f68af316ac24e851688af353456f444b8896473483c430d861a11a2206c3e3081a070418c8736888b0f8c21f843d002d03ee050809d0d9103de07d80f716d1004600888690889004622b88a110c621e48b585791b260044589445780ae218c2bc88a110e6115a43cc86310e622ec2bcc579164121ce43c88a122d61ea443948bb914222ec4188057108620cc8a848bb90c6228422bcd9308ae2c4a45cc0a1013a03441e0486391423a445a5444591422b1c43c805710c62ae4417844490f321e4450c83117011d963b283250f7e3282448cb0d0fae2c2a222c891088a2ada448cabb19c22b12445c839156522168aa8b3690f3451c5a2487390ca2afa387cb3516861f5459e46ada36e2cd2344c689255e19143248583002d1a260b78b9c8c8f1f5c4d740b9876202e457e8cdb1c86161c3bd8e34817321cc5868057168a02e43238b1b0d5a1a22323c0b910e62c3402b8b4515ae283c4e883b10d96183443c80f31896012432388530046215c765841503620e342d282552245191e3238b410e1e3014598487995ae35945988d8904aa446205cc873161a015c3238b4107620db452a805901722c6c0f0860d1072053c0a891c914e603cc06a842b05be0e842ef83ed10560d7a439c3b106da16d4439805901722c6c0f0860d197121d6306884115f921ce56b85b518de2cc412a8d6d199a10546088b4490b71dcc6334841822a1ca47218a090d4e005a17bcedf05ed20fe40e882505a60bf46ed48218cfa1a1c05f48118f6e3c2a06ec0dd00124a32407c5210c5920363b98c348b2319fc32785910da5146e73d86070226146c2f748099686226459e48018cae22323b4c7e125691d664278a6d14e61edc8cb8f4d14e6200453687b710920fdc6ab8f7d109e282c4f289a112a6279c41d87590ed234c45344759947a298c36587590f6e27944d089531a6229a475b92bb0a92166c255870d104a09bc2754801909e2fbc4f347f7822a331c73d80588d2716d434980fb0bbd1ca63558cea8b870d0c94543078e520c1c392414d81c60532061c67d0ca2212c16e80c2879f1aec2e140c38b6a177c35186d51d9e20b431881a5018631c41e790de8fe70ebc6f947f18cae21023f4c42f1a4d1f3e2c385810c811f1e35a86b1002d1e861da87868f3317cc2f781130a091e1e08a8c048eff1a6c817477b886610d400b475f8686389a203c407075210ac61b8b750e2f1c5c0df801c8e2f49140df81748c4b17e42f3c4d10bdd165662687f11fd515866818386842f180c10b435b8c062d6a045ca9b106a2ab4045877f154905ce1038708817b0e5c19d86ce81171c5c0e98aab153620e452f8aad06b62a7c02b8aaf017a1b2c32c808b072e0cec7dd89a913d6256c0e98aab155a20e452f8057155e1b2c045833b072e1b3c41a8aa31efe22246388b671f922aa205ec64d06b62a7c5508a9b155a20d455181d3155620e452f85e715321d6c4f5895b13520a1455392311efe2a5c2ca80bd0c4a29ec6a9875f040205cc75b83fb1b5905ce0e98aab155a015c55788390c9a48c454b8595017a18946a98a7b0d9e20d45518a5f1efe179c54c875b0a7a15342a2856120ae3ba435281730a6a1914904824f2421158613382f50ac22aa23afc961031a211475b85490e1918963128d6c817b2ab441a8aa31072297c7bf81d31556179c54c875b12b627ac520918f017a16fc63883fb23b11896219843520ad165652f81d315560e441d0908f072e290453d8d6f19b210cc82b435b86b62a6a05ec64d03a62aac2f38a99106a2a8c3ad883914be2ab44ad89a91482463c8098595108a0d941ae80bd1fe516560e98aab12b626a47d98e5910523ebc241836105e6035430d8a2486b72ab43288aa10cae195432681d31556179c54c883515461d6c41c8a5f12b627ac4d48aa91ece1dec520875f1df22124103835706a60d6c4468c71152e392c4168faf10ce2abc2ca8a7b218635b4079841510ae189406545959072297c41a8aa3155a3be40e98aab0bce2a643ad895b13d626a43678da30ac21654815475f955a20e452f88351546074c55585e715321d6c5548f670ef629044ad89eb1352404c38687071df2120c41486ed111a2a5c43d886705e62abc51283bf0c1a174406a8361072e29ec3af8d6d153a1054608477b83a62aac4ad89eb13520e841068fb310521bb43758e591df20d84241888d01aa21ec2e882f30c1a28922f3c4dd0bce)))) (q (q (ReplayFast.packedGroup 6 0x102c0d087e902572a6c02d80350c3e0eec1a18af11c5e3eec20d896902b22dca06ec277007e00e41dd81e10c26021c205827510721b2c1698b4b01ba103c5578b3f0ebe04aa169c05b006a0eec205827505ea187c54d83431c5e25a420d8b730d9e05660798c1f1f9e052c447808f02b2039c45888d1105a01fc0fa82c90f1206ae1e983d902fe06aa13bc3bb0d421a9400b81e10cf620e401f92b11b6a09dc200808a84ef2a6c13ac42d07c60c2c234413380ae3492043c5ab0cca1b9201cc039073600fe41c8a80807b1a9c355801680773aec1b78c10807320e40228a46806b26d441c8039072200d44d68e5b13aa0c744e489a107420e5c4ce8873134900e61b18039133a26d43648810807300ec42f403593a226c427689a1007a267401c8035133100f672d89d513b226b418e89c900760e5c4d2861503e226a201dc9d9135a0c7440089c8806b396c4ea89d907c227044d687610742001c4d48035212a219c22689dc8073016c72d89d50ec20f8401e8039010e00ec49d803f074a04cc13a827709de04d4169859b030614aa42fc4ed1341204641c89a09003001c4d486150069189635386248f3336746c947118ec23222364c9c51cb627543ae8f4089db20e44da444d936a00e401d803f022a26e427684ef089a178c6d284830b1e270433d89bd0c1a198c344c6e502721742023c3af008d14ae43f8e9c87c3396c4ea876107c1117e3548f42889f1dcc26486070f31113601d803f0bc635c434388ef13b90f8626e8e24863b0c744ea844d0e8a0f82226c03f007a30f41f0c9c506c720d44da431d93a20c744ee882f138a137c4ec431d90ca26b218ac44f089a0c7418a42a18bb629aa0e0c2bd056a05ac0b0852b00fd02b604e809f088a0702055c1d7207e11f2042c84b15dd020e22f8081853e0a84127907680bf1edc583405d879e43ba028c7b71629009e02d80271e32014202dc05b07c2284a02dc05d00be0204041808500b63d6c97980ab0eaa283a055ca0f00ba017c0408083010a016c7ad92f3015602b41b1451b8992146a04bc09700fd13661c388d7071d112e0f083af0c261ddc20b80531b32088c088857900fe06640cd8429002e16a47008536885f1a9c69543e1906227d21edc11d21610d8e4938a168607133c39f85ef0e2217ca16dc73f21620e2a144cf3d064d04ae41b8b2c81bb4ac406e8aaf000e29e206ec0dd0f4a0a2415d842d02550a2606e829105b60a240ca922d0b1a14b4324886b23ae03c2144c2db01ba1e9421790bb0a660a243d183db07c2228434442898a660374148885f10d6192c94e828901e10b6e14882bd05b642ec43588e124610b6e21791c481bb037457842898a6a49e447c885f11c219020c0c535113a47348dc40dd90c603742968533211a1fa400b40dd9f72112a064c4830ba1001e40881f1168a032436483f301ba212c1a68e0d06061e1400340c98d920fcc48380dd10963efc1b1833d04ce03240c08ed907aa47bc1c883a3217a10540f78a27156626b471a8ab509b23c2a064c0dd1f7e0fcc425854d06c60b6c0158903067a21fc48988b1105a21d420f89ad10020324004828890eb0fcc42583631e36455c0f7862901911b2648380dd158505766f4873681bb037448381f1168103261b18fbf05b60fcc425854d120600ac5c988d1111a22fc43f88b1067a084c64b92270192057404481ad126d037648b81f113a21e1440080dd03e22c6c4e883cb10220d348e48fbf07e6212c2a6836305b600ac481833d15d63adc0c58181243a47bc43a81ef123e136616d802b192e1c0c913882d11a216e42db887c81bb07c43c289d110022c341e58811069a47247df83f310961534326836305b6245c094802b12060cf44448aeb10fe22345c98c71114622fc468891f040e325c26c80dd243a0454364491f906a2c9a48bc363005607c4483890307e60cf45a089d1146a1e147df884b10020e8c5e98f6505b6153443f888d1d6e245c45888bf192e084c0bc8288922f3efc1f9884b0a9a0d8c16d802b03e2240c19e83a317a621fc5c98eb70f8a22c44688207244e05e40ae40079db20cf4481836300560fcc4258fbf0a9a244c41682db172623443658eb7100218a400389b5124a489a400c3631f7e0b6c1f9884b0a9a00ac481891f1001051e0a3814b0c2601621b1c33d07e60d8c0148d4303e2241c4818b411f7e212c1d1854d031624bc6ce89170f0624e2497cf5703e3241c48183f3067a3efc4258d7d1df215343db8935127a195c0f88d4306c600a443f8b931146234406e83a31d3507c649e83f3102235f477c884b1f7e1534481865700562e4c468892f0c52230449a87b7067a20b40f887851d7124f61f9881110963efc2a68ef912060d344a3893d005624fc13383a113ce3b643658eb6927f251c49e8fbf0f6e0fcc4258ef91afa24fa4a3c9071b1d24d64838aed126a20447df87b71df20fcc6be884b127a2bc43c2893f927e06048f7892f03de3fb4467493f80563efc3db83f31096153477c8d7d12060cf443f8b93122622c446088d1105a084c49780c903de48a249ec3f310963efc2a68ef91afa240c19e8d4306c60e8c014818b127321fc5c988a311a2037249ac3f3120e20444258fbf0a9a3be46be8903067a195c5768af112ce26d443f8b93111a228c4688785123e350c1b183a301b9) (q (ReplayFast.packedGroup 6 0x18cc1708653027114367058a57209e2a42283d2390be114060ac812a80b7016c3e244fd80b6386207bc05b1ee900d601a805b01ed13c602d883e89db00d402d8fce898b00d402d8768859700d402d82ca894f00d402d8756890f016c01a8486894b00d402d8be4891f016c01a85ea88cf00d402d84fc8443016c110428b80b60a2a081c05b0205118e01a805b0b810dd601a805b06e90a1602d803505090dc602d837088af016c283432d806a016c196427180b609c2226c0351931102e02d8dda87d3016c01a892c87c300d402d8f1687ab016c47543d380b61fba1e1c0351edd0dce02d8035113d0da602d80350b490d8e02d803518d90cd602d80352205055e01a805b02ad0cbe01a8fae863f00d402d90d0863b00d402d8e52861b016c01a8d30861700d402d857085df00d402d8e1085c300d472542d380b6323a158c0351e110a5e01a895c852b016c63b428180b63db213bc0351d0509d602d80351c5108ae02d8eb6844f00d402d8eaa815300d4054421f806a37ea10dc03500b6386a007c035001d07ee01a829483f300d443d41eb806a2e0a0f4c03500b62d920c0c03500b633fa0acc05b006a2d9a0a5c03500b622020a2c03500b6223a047c03500b6023a0a0c05b10fd04ee02d8b9280d7016c035413980b62232099c05b170d04ae02d8c70823f016c60340fb806a016c6aa40dd80b600d439e408794a2293c26f8a54810b2ae44108ab480f7488c7228a4e80df0e2c3b88386807f1dcc23140198032219c01cc08700de20e401f803900f610042648af1188e2a6a03dc087003201bc3a6883900f619ec353801715e201bc04383bb008a00640f084c910a61f4c39f8def21d20c3203dc4c901b901be00c886707ad006600c883902660fb404240198266021c41c8607007e01141dd806f00320dac07d84ab0992130426280e1106e047c09d85f1210a20f443586bd00f5047e84284ab00f6075c089814e80f701ec00e8017255e37c40458ae70686051494590910f4615548f640fb877600641b5806f010e20e43038045107a03ec2f785f30276047c0ac88371a321df443588591bde0f3a08fc48f21f2143a00cc06f00fa01144748201043e07ec0fc812b06d201bc03d8133010e181c41c85d3007e00e402283bb025204e400e811f07d20f3c21c808b0686052c2f6801921321cfa00cc83d0c0e42143be8141003211a4024832115ce09e452a8a591836293a0a5c4390c0e052c73d85f3210a12ac57381452516200c233831e828b209c64a8a468273075c089814a825707ec10f806f00f604cc04388390c0e174c01f8039008a04a42f782af1a562dc4255801d002e0fa409c84ab087204ac4308827148e2b9c3e98c78825710e4430812b1006170a08fc1eb003a0fa436285830b164a443d1818080df021c09981e91a4a181c41c83bb023e1aec1e786bd00de077403f85ad028213042f682b102ee086c0a28517106e129a10dc36b0436034a0a0c6070be6050400c406f879e10e435d8607107201141dd8469065e16b403f80e702960dac2f6850d106e01bc115411f8c0e20e402283bb0bde0abc08f85f1098a005c41b8439094e16b428b814108d20cbc7e6886083d304cc043803f0072011441e82751a4a09dc0ee807f008a20f435d83cf087221642d681e9065e0eec0ee8607107a03ec2f982e105de089c10d80f302821c5c18f92390a1e2dd4119848316c20dec1a1917684ef03740f4c4c903d103ee07d836a84eb021c30383bb107a09d42628501029e054408980e7002e01fc1978469087221aa13ac0870c0e01142f783bb107a34941e7843908d2216419790970e7e07a641b877c830342147eb80c515e105660709239029504e602d8035210a3394095834316e636d420d80c50d9e15dc0048e1a82572a9455182811481031602d803506862dcc6da841b1c5e3eec36785771c36023c06280c111a220b46b583d9059e1e2207dc1390be5037630385ee810f021c41c8045077604a44338057027e2bac06e80fb1536100421883e3021611a40e686d515c5042e18581e881f72b7c02b80fa81bb037456f80fb95c219f457140dd810a04fc1e18aef1e560fdc56f85df12ce329c5714085827e0212043c83900b600d407d8087007e00e409484dd15e2042c06e8adf15d235840958fbb15c62bbc65286871946196c32c87ed1d8a02a4485412b95be2b8c415868718320dcc2ef410b82160fb420584010a5a03743268a9b0686106c6da83d50cf6054c321410b82562b7c57186871812215c54d84150fd24b4484083e50b1a03c4085848f137504ae32680dd95be2b8c5778d610d0e037207dc087007e20e457881291c1204fc42b842315de2b8c06ec035004634bc14b4087808a0784043812b00fa16ac0ac85370cf603ec19a8839077603742008469082a215c5784159825614f4043834d0c9a19b406e83cb15de2bc402d83c31096211c4b3845715c2420c0bf8630825720e404381e1008a102c1dd80dd15e22b7c575845715c2004c429885715d21f4c20a8b9108d20aec0f440dd894a2bc42788c1115c1021e30981e104ee021c41c86cb007e00e406e8159002e16a43728181025622ec6b0819d0d9d06060f082770c26037401c803f0d9620e40438159002e16a4372883715de46e43268017108e1e946ce85330e360604078864a82b3) (ReplayFast.packedGroup 6 0x21cc53484411ada292c3558b0f12de21a438dcf7f041a04ac179832f21fd1aee5868b1115c220d435d431f828e0c7c58841bf828e2c440df8a9f063f246c4398a68837f0f042208fff100a005c18f860f071e06fc619845b156d0c7e7ff83c1100a005c2208d8704b632ac0df831f14d22fec55b431f8d562c3c7ff8b0d04aa292c3b181470782201400b84411b0e068458587d3160a25bc58887a9063d051e0a38ab68df308cc03a46f58fba3f1425986d10e561bcc12246e1888a17b638d83ea8ad723b42134147828e21fa0e0c3b10f8d051e588814703822c320a3cb0d028e1f4c4398a690d96211c77c884907f615aa298c33b1f75051e0a38b0c88b31d4c88086ef0b2a34b480a8dc303e306d42524147962221cc5348867162607c477c814683e30fec42481c18f6e09320a3c459028e21cc4b781f1153e37242f687a50f361e74370884b07da0f9404bc2bb056a070400b85270a62025a370c96f0f7a1b2c11545ed8d562c3c4398a690d962124423856b0fba1f8c3f28b090dc2151457086f9150a02f404788d90dea0c9c2f688248deb1aac37a8b0e8df31aac587861514961bd641a87630b7e2c1a370c6cb12de16322b5c6ab161e25bc42988550dc204cc2b5890d011a3cf43a346e18d562c3c2a28ae1103a17b641a84b688b321cc5348b0b10fe3be46be83fb08b115ae0da812b0266056446a82970ad63d54144446b8f1a1e3c37a85410ade17b428f445996161aac58786cb12de224463f8ae101ee1b844344455918e005a126cb0703eb20d4570414790e6051c1268b10828f1aac587886716262c4420a887314d21b2c4b7845508b22c345f381f1153e21547e88857183e10ac44887e5150a0cec3678c8706ee06040f484ed01e608cc5ec8cbf0202175c41681f504ee1be4123846b04ce051c06a836115c2080495c80e289af10b426b489d849a21ce41c8ae089b7167c3db887719420bf4193437f8dce1654247424d87221aac5878a6907420e5c1d18a4b145a2b8445586ab160a2a1455b8a69161e0dfc26e8b0d049a1dcc3bb8b09160e21cc3db907b21fe083c1e9424d8c22063c12681bd83ae06f21bfca85156e22745828a85156e001c54f8b0d20022bcc21586ab161e2b343a887211a12248c26d848316160dfc9638c3719b2005c72b8deb214122ae57086ab161e0e8c5168397150a0e845258ab7072221045798007153e10ac6b78b09161a1d2c4558acd0966219c5898fc50fba334c42a86d10e561a6c3798305048922ae3558b0f156e0e5c54283910742292c1d18a2d15c2001c54f842b1ade2c24586874b089621cc58388a58f6e1c1c451c3571091228630681e100a61dcc0c7847f05ce01fa420c60d1081227e01e898c913b2c2430a8007153d223e182872a911b173c438434599a20d141bb47db8f6e31fc6a38dbf0dd21f6c2a4812b114a31a47ef879103de0a9a440ccd1048d21fe4338b1290fb15142c6487b90f629a441c8d73160921ee37386ab161e1d2c38386ab161e1b9c58283f907f61d2c4b7922f10f632841e9487b9f66102c64e83d290eb207c78a840a90e71b9c434c835160d219638d83e282333a5408c480f960e015c5964385870a340a351c76b0992047408d849319f212022fac2190eda40e20dcc1c70371164e3748efc806f19446c9803701850b7654980570bea2a0c53f8783150a255c3288e390da6164c43186511b26212c16e86a300b601ac48480c30dd6203a431c65119910c1e3738c3d060e0912228c8691d910b2e6ee84510a3a0b2a04ac7bf012a212242fc3a51cc120fe0f083ad080210ac16f41f183e20c34534483d86763da22c8c0690b2239743dc859d0c9e209436982fd0d060c9c410c08f11b120464338b3684c7196413148018046129206dd30d01b507660ec8111029d1fbe00f92388fd342dc1e747d59b2a2aea3e2c69709491e260b583e48efb3ab41974771804607a23b4c83115dd08e611c83768ec307540a288b68ebf122c38447578b4201ac487474d8cde1742013c0270269104618984108e7b232c0f4410d821a2c6a38dc1930e2d03fe83d922f05d2122c07f88f08d6704cc1f0418f81d2063a282cd3309921ad4282400f90520cfc1a08709001e2592221cdeb002d063e1df8442829305240c780d28b4f04ec46c427f96022bdc57e83c51b2a09fa0dbc1b7037e053a165c7d51bba4c1472e881f05962812126c053076a053400b8251053e0cc4187813d1f4d06f608886b2829b014c1da81bd00fe27cc24882e7049a395c0a642e7853a0b9c14f41bd8936169c28b410f9c02043c06881bd029d1b261da8d988d7b1f8c0f446ab90621aac5c5813e8d77338458346ab962220bc58388470f6e2c32336c5690815190e050809d01a109160c08bd9048918c647981e8897b12f4311c8fd030117ce03588f68bdb31a409545eb8d76436a2e1c4411f6a30ca2e0c7fd0f4504360868afc8b5b23340f441978be2065c45545a581d2067a07fc15901fe07aa167cb010bf22c7a002c74b000a1f748118852800b32dc3a585a517ce06d40a5890903d21f746ee93051092211c0c682cf0a82188c09980050a3d16963ee881f05f2327a254c7dd1e7a207a008c0110951082610483f912c116360c6822a8aef2cec5388397151912a62548b3a8ae32c7457f91290cfa015c587452b8c6e))) (q (ReplayFast.packedGroup 6 0x64c064929508c62caa0c9c773175904f609e82f68193074c2c5883b00ae01c422080a10dc20c5c7ff807d0c86219c36f86dd062644dc6a78b4f10920fb455d85c30e0a04f4064407d83a6015c038844101421b8418983171ffe0adc151858b226e013c86286a91a9e21c46668407032609f489785a7108e19445d3407183a601c4220838f04ba35a465582550b160f2c02b804f226e08bc1718fff0fa61ccc402801702d607f44338ac5108e457c32b865507da3e1c160807d0a7612042419167069a095a0fec1d30b1601c4220838f03c6095489b8057009e07f443842e383a6162c0388441071e09740f18255226e35a402b804f05c6173c1e785d9096e07f6203912f02da364c89641e383a6495c0c9c1d31682015c2cc804e80e311041c7805700e207f41f5840908f101c60e980710b16353c220838f046632ac13085c5226e102425b87d305da457c1f68ac315763e1c88282a30f1a2cba038c1d30b16353c2208389071e015c050809d00e2078c18d83131ffe0f8c1f5845b06ce064c1e48477107605d407184d50c861b7436f9137169e2aec2e884830e09135602b8cdb0bfe1aa426a862f0cea13dc2e845a79a9e1e345298b251f6629c22bfccab0afe21922ccc1d3168e2cec6cb8b1c8b17015c7a3858b106a307494c458b90ce160e41a8ab28aff32ac16080790e2d14ae884847885db074c3e98b4708820e3c1198cef100a0bb459a447987c611e41f544f18f3a025c3cd44db88620db47ff8867182e331421d44b783a62234430414b829624ca231d07b166911463088ab2863f074c561426983a621b20e8c26903a1074e41888330ed20c7c0e9800714c910e6345846287df055c1db43d380ae013a1dbc52b0c9e18ca153c73d054d095e521895f1582095c78683d4863f114441788311086013c3b4829195c609e65728ecd1b2509362c5857f0dc9087e0fe85ed1b21086e968920483930a445a44147852a0d0495540c59a5e3b9c0954009983e0d0c06280090435013e0278ab681371d8c13c409585d2122a02fc34103f1013e0a38b050d562c3c4398a69162202540038a9f00be2c2c0278b130862218458687d30f523be43888d73106a2c1c04d84b703921ba41e9404f909e013a06ec0dd0d1607a202fc87314d22c4402f8b09012a001c54f81f5009f013c58641bf8d1a19a4429413f841a0bea027cb11028e2c1479a805f1612051c0278e09160a2c4c3468b1110e629a43558b0f1df23f244448007153e25bc09981e91b462a1430a9003149628b438d824c809f2c444398a690d56051c587889d00be2c2477c8b0511122c4c0038a9f12de214c01181bf09c2402438c8a851dce1b64629813f0c2a04e440c881b1496221c5ec88351c662c1c38d804e837f051c5888b13004621cc5348ef9160a22244b781bf043e04cc32c86d283eb10c46c341bf828e2c145898fc90ee102560fa809481bb0374429409590e629a45888007153e2c1c04a8b0d0f6e21241f68c6a812b19ec3558147161e0c7c0df8b130d8a159404a8b07096e017c58486ab028e2c44587887314d22c144b7885710a60c240038f7f19ee222454f813b026624c40f484e1150a18548018a4b145a399438d87f4812b051c0df86c50b16017c584856501422c4c33d8b11113a2c144b7908b252237845668b0d04661d043b68c531992215c4298a4b030e069c32c8309012a14020dfc05f16120c7c33d86ab028e2c4444e8b0f10e629a4582896f037e0f3c542880706760edc37d91c31db6292c5668767041216645868cc90b3e314c32d81a9027213f447a90c6876f2c444398a69000e2c1c02f8b09063e0f3c403843905ea1aac0a38b11161e21cc5348b0512de2a7c58684b70f6e21346f68b0b03920fbc3d888750fb21f6a18fc67b0d56051c588805f16122c3c4398a69160a25bc57986bf0c86176406881bf0aca161c2c18007153e10c458684f1160e0c7c25b88691efe1edc133884d076e00fc4e58acd0a7a169c26d44f18b0e2c4402f8b0921ea4a442788d9124822c2a434c6ab161e017c5848b0d14961d8c21881bf162221cc5348b07063e399412f8a0d16151df620a8d6c841f01a4107865f06c22df43be89148fd3087c27e86d883e707cc0d545c784aa171c359c77b1ad91776393872b0de212e202fc05f16210f8618284a480bf2c3402f8ae085f31f7c1f0405f85f2177402f88488bbb21cc53481471df21fa43ef8b0512de17743de88450d65177643481470bb91fa60a3888916090be63f482670d562c3c4398a69028e1d2c582887f10f63be444482f890f7167475842f98d562c3c4b7840b05f221ea43fc6ab161e1d2c40f805f906a017a3f4c7e9149521ee88288688fd321cc5348c5f10d11d1e07a831c8d77108481245dd90f634da28fcf871ffe0aec1e744f19b6e49b40e18479832600721dbcb0716161ba40a38b0512de2c441db884907da34bc1f18d3d05460b0432c8791059204ac634851f08f211cc2ee431f8d56051c5888b0f160e2c144b78dc916160edc3748fb31496093c39b8b0d096e1dcc6708b7d159a196c32c859f09e107265838b0b1b3a36fa0dfc1470d5606fc3f48643063e2a7c2208ab71ada1aec09f8747145a0ec484a81c10c1e17342c1825b1cae20d40e4923b09011d1e0a38b0516221aec32c865b027e0c7c54f8ab7161a) (q (ReplayFast.packedGroup 6 0x4143f0834101821cac11982ff060a0e341ec8855152e11045634077904e16d439283d30fba2b1a019ca610746289c70684d500ae01241c880770066085444f8ab4842b184c02981d9002e12fc2c08215093e2aca10ac21506562b1a10acabd15821d2c55d85cf042a1f4c61f4581957a2b043a585b515660f4c24f8ac7157639c461f44bf8ba616a428785170b1212fc2c08de30eee08542da8ab306a314cc19b4215957a2aec373832b158e3ffc10a432b957a2aec68a8ac080ef13540248a610746289c30983911c1a014c0ec8057157a2b04255835b156a19941a8850f1ec616a400b8077065519962da85d519a602fa1a8cab3093e2aec2418ac100ae2af4373874b14c21c241a8882c8cc70aec222432ba3ee2b1a144c2890655018e032806280070cfc00140c79056031a16fc42b05bd13c629d9174870b04c4278438387060e12002c7a9000901e603c92f88c3f187c362464b8c3e19da00ec61f003905d630f81748c93187c33841778c3e05da027c649009d1916322804e81e303c4027452f8a5e013a31ec63d009d18fe31f804e82d305a4027416f82de013a321c6b5009d1906352804e8c731a84027462f8d3e013a30ec667009d14d6332804e8a67198c02745318a66013a296c6b1009d088629a804e820714b4027406380c60882001c0030205116e1cb85308473108411c408388b6020a243cf01090d0b7e1d882de87d333dc1f445058a0a38da0a6c611029916be1e591e88af715ec2d746198d720b8a0d1c1a305c509f613e82e289eb1d9c42f44bb874a316a236c46d097502b63b38e5e806b13d40564001800200d2075c77701d5115e01584568bdb00f48c44599886640ea0e0c77b0381063e308818e8aff1dcc3ba447f8752271a1eec60b08fd088e3bb822287730ee41ee442f8c0210ba04bc2bd012d13a62748be88aef1c5418b43df87be1aba159c2b306cd0e4e1c982568a773f7417144cda11e104a24cd1a1051911468e78192887f452c0fe43879a3a104a18ad18d03910c3e7cd82e285a312641d6425189263d8a03bc4d51c1a2984128839100ed00ce26a8e0d14c20e8c51380490a562ad4128805300ae0e4484d8ac7070e1054187829f00663044027414380ae2af43a58cdf157d021633d80f31c1d015e53083a3144e383426a839100ae2ac41c884d51c1a29841d18a2702860e4426a8e0d14c2021456382d11cda215420a8d6e85a30e441d18a270f0e1374042825505a22a5c6b78df3180a0b6c80f8cdd1e9e13345db8e5685a30f2c18a8d6e810b095403bc60f00ed015e029853a8093383426a839114c20e8c55c8a2700922af412a8ac10f0e2ad4042843f158e015c02782d10c1e16d40518abb152e12ac19e8a0d1c4e2afa21fc787156a09546528abf087e03cc08890b1184a178a21fc255196a0e320f3ccc918a6196c32c8ef9004640241134077952e001c562404994c201dc55883a3144e135456081e7009219ec7218ab2866f1904027404989aa29841d18a2700ee2ac456081e71572167c3a88e0d18a6073419b84ab09de012466185ff15650cde530807715622b041d181e7144e135466d8ab283cf2ae43a88ab5010a359479d8eed18a61f843ef81a5015101de3908a610746289c70684d5072201dc0298ab5010a0cdc019804f0b6a177c0798ab30c22079a19bce0d09aa29841d18a2700ee0cdc0798085156a2ae42bb8d71017d0cde5308e0d0746289c0298391066e027c2288efe866f0cdc70684d504a210fc4c9457799a62b0221fc4d514c22b140038577087e2a5a2bbcc3109a90cde53083a3144e0e4426a8e0d00a60b9c14f8077010a2ad419b90050142435407985e3156612ac30892e88a771dcc29d45718c96013a29dc25510b60b9c8028d6e8a57263401e8251022a0ed41c5450d8e961c9a27bc2bb0c71074e0e9857689ab074c8bd44c783a61432117c1d3045d12de0e985708947074c26344a183a63bba15fc1d3057d0a3e0e9828e8587074c161447983a649ca23bc1d30fcd118e0e986188067074c019440983a6446a203c1d323310fae0e9919e8793074c79f43c783a60f1a1d6c1d314ad0d9e0e98b1c8637074c59d431783a62a42189c1d316810bde0e9886a85db074c41d42e383a62d1a160c1d310e10a360e98ad884af074c57f421f83a618720fec1d315d9078e0e98a36835f074c599419383a62ca20b8c1d30f0104f60e98b4e818f18b431a81af018d04860618d9281b7036c39a40c9879e2174463407d906a1282038c1d300e2162c2208057226e01f42bf821f0a560a8c0648121168e2cf4238827d18c612dc3e9878c8243074c0648057088201c403e857f043e162c89b8121199a04f4897412183a6078c2c580c91076015c220807100fa15fc29582a3043e183c89b84b703260ed40fe828d024205c443841fd8c1e0ed48658c390b85064e0e987d30792169c0889098827b015c0278ccd10ce211c328816c8193015c203888a80fb01c4220805701421b84189860f00fa03241d683670b8503260e9805700e2110405086e1062e3ffc03e864310ce1b7c36e83130c1e0adc2c59137107604f42e881931cae0ed423d8ee322760c7c064827c8327074c2c5883b00ae01c422080a10dc20c5c7ff807d0c861b7c36e831310ce04f42e884830c1e027489b8e870b860f241f684770946) (ReplayFast.packedGroup 6 0x297c2aa855f087e1e8c5db860d0576174437280e318d6110a214c545031a29dc53c895302820f5448c830d0cb9084616a840b0512327424488d50dda084438642518b3e1c4441287e519c2196c32c840b05aa21220ccc0531b3211f42fa8503098609420a8c39f002d02be303805309f6143c0a88017015e06642144395803e1abc1ca81e309aa07840038847082619340b085a5087d157626b8515800e104a287c11309f7181c23e44a78ab60ce222ec2e307a611266c9836685cf193407542d78a620cda14fc0530eee16a43098d991c02367a0eec44101d714c404ec639066d007e0cd801e8103180c2a9401f803e126418b8a5d01da13541c884510eb602741c080eb062a07740f0829f082a11a41908a930f6e3dfc0408851103d06b601e862503d9020654987b7062e1d6c4ab88250b360204011835906ae0d3c1fd82d30e0e04ac0d681b1104e032c197429f81d60c5442b867b062e0e042288a930f6e03ac97a81dd062a02740768a5d09aa3f440e9829f03421a6c1c98fbf0c06348c53d85ef0be248e426884d71b6d0a7e18b838101d60c5452e801f093211445498f7f12ae131c13388550fca307c0ac88d303d21edc3ad8289104a166c099826587f621220eec317070203ac18a809d003e1264228875b14ba0e8c4ab84c704ce13541c88a8703ba2a4c42b87b719ee3dfc444868d094e04aa0eec4150b3e1d6c0ee8cc918a607340c381a708d20c8441288230f761ee43f287e883bb1a34345885110460b5c79e81b990420a22075ca9307a60c5c1c0845109aa365487540d382060cda04ec3ed062e11441c0808197562a4a00fc31701da131c26a839100a6007c04e8a8b0ee6066c132845d0101027604e80d30e421bec97a401f813a0c5c07684c7003e113c1c084d50372075c0ee8a8b062a1f7497a874b01da181c263805309aa0e443bb80eb1ec627cc25580170662250c14f401f862e03b400f8449072613540dc81d707022a1c04e8315098e32940e98cd30b1106e604e826503724bd2057c0af0fdd06e613281b9062e03b4263805309aa0e443bb80eb08520b9c303847d13e643b2173c3170702027418a8a8b01da007c2248cd284cb0c5c076801f098e113c224839309aa09942558a810bc618443424265862e03b4263844f0ee6007c0298391087e18446de809f25d106e618b80ed098e13540c7843e82ef14c43cd40e9906a2a0204ec317013a03b2069c19b08a102ae0bb80d2813b0f4c18b801f150e0e045498651087e20d4010cce108a1007e26a801f10ce2a5200fc84f0042131c26a83910c26014c0f081511896007c4c092f50eee094414e82190a05007e26380530c260e4426a81e1062e007c2d5815109f60b9c03f80e9087d008626384d507220c5c00f85a900a6184c62581e1013a005c08980ab08f6008413240ab898e014c26a861318960c5c00f85a90722078404e801703721dcc12785130156092e248843e83734bd40cdc835087d0276029809d04a6092c6de92f5033648e200fc0ed098e014c26a8613189607841c8850f062a06e400f809d04a6092c6de8a8b247247e40cdc4c104a1007e02986131896078400f81c7007a36f200fc61300a607840a8801f0a6e066c23d826525ea20d4057447b8c260784029844f049e130c0558dbc8373184c02981e102a2312c23d8a8b0ee6113c11282e70a2a145c6de85cd037222840cd855d0c961102287c86709a911ee309805303c20544287833323f21ddc2bc8515053a145c03f821908f6037a287c29f0eee47e200fc61300a614dc28a850f0336172c3bb801f0b65162601f8a8a8b0316d44c280230efe3eb474a86228ac313743eb8855196e19ec0da8d3322421ba43d387050c8e2ed48118a05060218c2266c74f0e960eb225fc34d07420b4224fc257074628aa240ca9300e22ab223cc88516890e2693292ed071111de0788644888f133c24044418a6a187403f402f84aa00ba21dc39503c50e6611e8398881f0a8c7e942a786020a9a0e1c1fd038620d40c943c9906a07f2070c519066d00760ba801d01c10f0660f81e8873f05bc1f2421f843e17ba1c7c6430a5a005a1c6c39f03c5070e37d847882ef070c0bb435b866e44f4027432b85c204e2162c2c514aa1d9c56b42ff945e35c4515424582ce091441b91368573186451c425d86361ea418942458f4a059c42787fb0f3a091412e84471dc60ae4862838f095620e4079840f0bc22b7a122c7a5048a1fec0b282c108ee310c1e7843a848b219c41b8f2915890856354862517420f0400b41b38b3e314c31086da82cf04145304143820207ea082c86714e629ac7918a6d07a6365453b40378b6a00dc3d98d9281b30d341d184cd000e28e205fc25b0ac101de40f85471045015e217801680931a6c3bc8d64806729841d18a2700ae2af426a804900662ac403b84ab09660d6c55a407794c20e8c5138e0d09aa012403b852b156901de1c88a61009213545a88e0d07920e8c02b8abd00662ac405f82f515821d2c0a1807718de33f433d81b302ce1bd456340bf95821d2c513889f156a01dc6378cfd042a005c06c8699179202fa06cc1b3144e0414441804d09de0364368872b0de608cc12290cf060a182210ac0f3036615940828883009a13bc06c8bf50e55036633d87d30fba20545638fff01b10416079889b02b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca00fc43f035a007c0e484d5106a219c0d6801f0196072200fc1ad003e099426384d50722213c010801103361024227825703fa01b4651836680db18440c7844f0ee6014c0f083dd082d00860cd80210c9a020c33d81ad109e0994263801f09aa10242278257096e1a4420b91070c8900860d682e306260084041801f035a01b413284c709aa0e44057844f033212da057c2e30626213c3578391035e320420982f70eee20d4111805303c2184c2bc829300fe12c414f80af04ad020e0d68313003e09942638083089e070a041c1ad05c60c4c4278265098e007c02984d5072205440f08613082e36f40e281c7036e193437285ab0336114420487b70ee6020c4ba839500fd06de00f826502a2131c1c884d5035a0b8c18981b70f6e064c0cc81c399a606ba0dbc1ad089105460d682e30626213c13284c7003e014c03684d507220d9c21f8611106a114420487b70ee6089408788470c9a19440bb8645036e005a03ec2b5239a135c31e86c28077093401287fd09ae054200fc01f035a0b8c18984d5007611443db886708b900ee00f803b09aa06b4171828d062601b413284c700fa06bc0e181d31ab20f7a0e1c867033e055421883d305c60a3418983670ca2341c12b83cf10c242842fe85b103ae044c0f2816100fe070c935821987a6158c41a86488387154424b8fb902d5067e15d88030f3901f626a801f007610c40d6806d098e08c43b6807d03861fec0b28d87079e036a03ec01f07a606b422184d4807706b417185150d5d007e0d682e30626007c357806d04ca131c26a831505ee0a643e980110fba06bc03e84510076180c0cf85150103180c01281ec80770b8c18987b704ae00ec1268fbf082501f63b6879b00fa1c7c10c8e490102036a14cc1ad05320f2415f429983360c540d682e30626007c35784510f6e207417187b7051a2fa42cd829910920fec09982979b46214c14b885485333be4171424f8432093c14c40818c0600f40408506853b030431a41558666100c15a8154852707840ee84d70526100c4ba429383c211041498103211a037c03f4293a0b6005c320833683bb14c403c81dc8507023434e424d804a04c43cd85310442040c26b8017211a1e22125c7e50d7906ee6d184e10d7a214a0bbc7fd02ed06b600f8397035a059c17b41ad803e0e5c1c08a5f08760dbc1f684c702ce099426a839103c210fc306824b08d20cc40dd81ad072506ee1c884d5098e09941b783ed087e078400f839702ce10ec1c08a5f0376092c4ba866f08d20cc453c803b073e005c2e9860d013e09346de829305061ce42558f4f0b0e369419b424b94f2105426b862514ce215c33d86910a66215419b85311d1106ee00f83970702297c263843b06de0fb413284d50722014c3b9844f084629ac0f08613082e06640dd8dbd220e0f9c4a0829d049e11ec81f824b0a25108e26a84c704ca01b421d801f072e113c3b980530702297c0b38a790d96176c21f818f0c22108c4294381870210fa0ddc053089e184c0dd8dbc8333078430981988703007c1a1839702ce29e420d843b00da09941c08a6b10aa36d43e98e890cf6111c5338c110a6619145f0879c888f183431285ef0be2133c08991ed24710e061c0801f072e29dc0b38a7912a6368c21c8db48877007c1cb81670336282a211c7d31d121e743cd82b51c7601fc2a8851687bb36f40e381c507ba01fc041897486df066c228801f072e0e045d58a7683db00f40f6406d80da0992178c4210846089a132c01f01da10ec357419f8d4e179a036c26506de066c036819f0d5e131c26a839105ee078430187cb05c610240fe8625094e0bc48c287d103b615542af8017088e174433980e285e30ccc178855d08d109960cf836f062a007c0cd84510d5e01b412b83130f4a0b8c6b08da311460c4c7e282bf0f4a1c34171828d0f4a12247bf815917d20994095447d8fca0c9a224c84705c5110e433842988920b8a1b7c19b033e114426a836f07bf219c1b3436f85c60f4c1accd9506250a8696983ce80db067c26a819b00da219c065c36707a60c4c2288d9505c501b6263819f033613541c880cb00da1022065c4c7003e066c228819f06ce014c26e86af06762fa43d282e308121dcc2278257019620b47bf884919ee22242db806b06ae23dc245870a8197095c1b3833b17d20e4441386eb0dda364c7bf8847109233dc44481fd027219341ac861103f2043c322810102a6032a0cfc129033611443d2801f09aa131c1c883970702059c53c895307be29dc505844f14ce01b453582a119c2215c32d865906de108421187e90bbe212416c882716f901b6227805303c2184c20b8dbd0376071c0cf806d12ea46120cfc7730dca020c2d589750fa1037e0b48567033e037c110804e87bf126400f839712a6131c0b38a7903360f7c1c084510f4a099c53b825114d610a4306843e88530e4426a84c703360e0400f839702ce29e453b82670f4a11441ef89530932094453581e10852110c429885516e619ec20a8a5f0dca156c3e8908d12e9110e036918510aa10544ba442989320e04263801f072e059c53c87e514ee254c0cd83df08a21e9413388471092063410888250f4a131c00f839702ce29e41c08a77033621241f688470c9a1f4c26a826708a20f7c4a9825114d607843e589cd0b1e10a41648f2b00fe) (q (ReplayFast.packedGroup 6 0x409f8b43045e1c8452a88470cae3c0432a8f7f027223d409d88d9119204ac099820d1f66003417d8827065e02f462481e901761a544498852846b06244c5813b11c61e141ff40cb9316062c065413f80021c841178247005a2d0c09f8a550f861fc43e0813b11b20ca409c88f5119204cc3d6820d001a09cc4b080bd046a21140f482e10d2a0c2a123c36d00021c840168b430fe21f0c3e0813b0272232446c88f514aa003610682fb065209cc124800d00061bb450c875e8317062c0c683648197032c33040018e4229dc4a98a6d14f2000452e82a904ce29cc16a8ce10f6e21240c68da30eaa06ac128865909c2091c2b182d911e635d216acce10f6e21240c687551e0e19541238ce10caa368c3db875505b20b546a38b7d103e209c41486eb0d9e158c0c088cd04ee2f6429085c906ee0dec4288e22848f04cc1ea88c50686106c4b48fbb068a091a154c00114ba29b45398a7719c228f43db8849031a254c53c820b1b461d740d586cb0cb23f2427089e703020f5447a82d90eca35d20d5c18d0f6e161441486e90dda1b3c2b188af1196237c472865d00d20aa41fe841b035638ba137c41b0d9e10ea000ca7914da29dc53987b719c2193442483ed00020954137839323a6125c538879707ca0f8c26c82bb09f50e4e53b87b710921d544a9861514be3b841c984391f920fa442b43938c2a297c7708a7707ea099c0c687b712a603dc412857f0422298a137c95314ee0c3452f861514c100065308a7914e60bdc53b895314da28f41058ce10f6e21240c687550d960004531817104de01a478687e3013509be670818d0f6e1d542c680f70a920e4c43b870d04de1f4c5f884ea800329dc4a9820b0eaa1edc4248ce10d96161437586ed104e06342a88a671f8a1e5c0008069013500067e286cb14ee33840c683ed0f6e1d544a9858d01ee152471588250e1a0c841378ff9144200043bf87610269082e67087b710920634783830d1b2a19541ea809b8eaa0b64192870d104a026c272820a8b0b0634383892105b208aa2b3c33b0d9e368c2b1c1e904962fac43b448f9c421772239cd170a420fe605d86970c6d0da60468f3d00ed0c1e00f857f097d0bbe3bf84a4852b0fe44244115822a282444f411f8e8a4af42ca8f7f096600c42db85b9187a20ac024848f02b20da408f837d11060e8c02642719eee4af47bf815f000e1a443f88c110256123c17781eb08e617920b9c5b70b7201ac09588f703d6122c0b940318e8a4af42ca8f7f105a3ddc3bf833b06820a5424785e1060e09c410683a10061157675f8856827f116c09f8a3e8ab718bc2f84555866e088423b45518c5e3d0a23dc7ed10a5018e373806310ea1c1202bc60100ad114e3e787a7072a081c3aa87b10dd20cec71f8e270b6a16f4229847a84631d5471f85911c4e16f417081eb027223c4118859f0915153e2cf833b0eaa1c4441285092062102a2a6c77b071101f603e853100f114ae05c8aea8387070c28bc77b0f8d070e048858503861442289ca2907462992287c77d10ad141e1e68fd089db13b451e44fb871e0c52207cfd10fae10542078bb489eb29345298cb70fae191c64987a71f921a04388854289db3a2c63c8a6e89d3083472c82e91ae907ce72789691c5e0d0c20d81f289ab08842b8431585ae0c52261c773185d12462488a808013174c6da8b73083619ec00444b78ee6141202bc72900ad12be75982d087a30c1427a42cd951e185c53941ef8fae341464986471fa232dc5da8e2703de0c0416683d108cd128e1b686910efe30440118415094a35b440b4499865e04aa16dc3af04aa430c6b6859905b61dec2e682d6892f32dc323867b01c107963d381e4853f3b84367841b1b6a2dcc71784ed049604042eb829e892336d4623867b1e9e0cda0cbc6250bf234cc0cb448d83f6041a23dc1fb020e06a634181a90da9041e45381e9020e20f2230c2330cf111761208cc088a7188431486271242000c1db41998cfe0662228c8ad08e9113e02f882c888f03cc25140099c5e00240798129094500b601680290056406c4a9444389d2254a21fc741186a08ba21ecc931fbe191a21dcfbb06c5108e0b786410c89100e839843d113d0fc608f850c87cf29042958a2487c306d41f043dd8c5e17ba1edc3dd07b61ffc01e43db87ba0f6c24643dd89923b8c1ee43df8c021d0409e84c90a9d0cfe3a08c2f027901de03b833e828f17540a341ff899207fc1eec03d1e850e563748b7c83cb3ddc3d881e48727166c2a68824870305a403f43338ffa0ccc1b7c641002d0cfe3ab882286671ffc3fe8315802e05bc32242cb857610f45c8414b82961fd214fc2771059079665b8fd10fae408c0da81e480272ba4575801315bd017e19f805e85330cf41708157119e0fc409c428d90b217f42f784c10f11099610382ca8463194c7db411d97a234cc2648e7d023a32bc641861f023601546d44151844205420a3cf77028d002e005847305dd088e0c4835c8143028430f41e5854e2ed20e9cf0715ba2c0c257868f1a3507165a28c1115f9054e0a98c5083871c8c2e041b7930a214c3408af4813b14bc04e40cf819e17420d6c6e70fbe2f6a0cdc1b5205901be12d806e83331a0c0f44151892213e2027c04f17520f9a065c141123102be3b584c908a5020e23085ee8077100401d40219efe) (ReplayFast.packedGroup 6 0xaa44bb8ad1154604cc088822715ee2aec17685f911aa099c15f861501020a2454487d3052f0a5c41142a982ba099c00680cb057e049413980011df21fc40038f070d960bb43db81a31e022124142814302660fb446a8289103e1f4c12581a1017a1a5c42b841505522a5c55f8ab514fa37243128445057617b2154c2ed02d608e42fc85c7010229ea11cca9d0c2a2a0a0b5caa70c2a2a320aec125001a032c15f800105da05c40b5800d019605c415f812504e6000477c87f11e0e0bb44bb8a4f15a20444095822715ee18942fc853902ba2a2499082390d9e0562113c5b50d22008c11342738f7a33c2088c977164a44dc398915f022232dc7e887ab247e1a5c0edcf3d05a505ae77c87f1000e3c1c36587b719c2068c7808655050a04cc09588d502d6050c0cd82891492207c31285f90a72092c0ae80bd147d066e6348f01041a3ecc17d9013104e20a4197847302b1050e3488f13028505ae3f88f01025631a45298f8f041a3ecc24282fb104e20a4197852112fe0fe468b4125958a00340658adb033605ac5958f070d96000417681ef16020b3c31285c715260494556823501021ffc3968197807a17ba040c2ed0c4a19ac04084a709ae37b40ca81db002d0206312802501021e7401e8197056a1d3211ac5531c9200f400b85f120860af488441258836049442b41ef93161a446088f131d7610540a180f3079600bc6fa419b96562cf43238cb70c5607ba0b5c0cb15b62cac00682bf1e0e00041768171102e29648ef91911ea2404c59e8ac513161b2c0a18b01059e18942a9853909ae0574549896107da0f941f18db702d60aec855415d8e5213cc0ae41438b6a1a444c28c111eee066c0118ebb0496050c25240cb8d96003400084dd046a068c55d82ed0002003436584dd046a068c06587730c1601b4518857f151209cc0df8af683471d540d14235846a2b12139c625099214e211ac0cb0ee601b451c857f152606fc3898b00837f1a4467640cb89ba1b2c00680010586205c06581a3149e2aec55189771df21fc478384dd0d9606fc11a88470caa04cc48685a1103a092c05e86971512215c1ed81b11d762bda11ac9770f4a1ef4012812b026624342d08e2b02b2068405e84f3002e2a2468983850a4e2dda0dfc977164a44dc3988cb71fa204441b487c483473be43f88f070f6e33847808655027604cc09c88d9121a23d42d08d7510ee2094106847c81972cac00682c3000229647a88b3d23be205c176860b019609f472c8f8b104e20a42418d1701aa06242e8864d0cde0b241ff823511ba14fc22840cb9316137436587b90f760dc4065882910560cec0078709152611bc1ed84d30c5900365a2800d158105360bb88bc81bb211c7808f7f1092290c2df858c809f001c045400d964e05340068001009e2d0c58d81a3037e260c39080071efe33dc4448847155204cc3268615151e138422d80dd06c62ce420a84fb0ffe0aec7e141bf83462c6c4c187a51b3a1f0c3e085c7151e0cec1be800702562aa4270845b049a05643e98fc683472c6c4c1810d15fa328c0038d2f1efe33dc5548857004604ac30a8a8f1ac20bc40ac85751ac5045e5808a931472068c08b8d62809f0bb436585331686260c02785510c5e18942fc83dd057e133c003828515522ce426b8477179a13ea027c98316860bb429986cb15fa001c7bf8aa90c2a06fc547884710920cec7dd80bd0b1a14f42a08549009e1d0415f806d146a2e5c20a82731672052c47c87d084e71ba45d8870b0f221fb410382a6809f3dfc3658983000e2aa40df88471092163429e83ed0e420a1459c8363029610544e687d1073e36dc02782e509e603c411087a2829b053459342278efe305497941bf8f4a052c6ce414d801a0004390814d045e2d0c4c191c914aa2c6c1068e651efe089444482fb167204ac09d81391256236447a81bf1b1a056434588530fa609343d282271ae9092644b8d74844f012c113422599ee16fc52640959092211c0c68f7f044a1d744a78a49149a025467b812b1af2092438588270dd63eb2124c2070dfe0d4c226882c844b2124423818d1efe00b41128a49041a16fc2f98d74844b2124423818d1efe02543868e590e0a081c1a98a4d104e1bac67b8c1919461dfc196830905a502560c685490b1a04e434388f51cf202520ffc8530fa6477c52c830f0e4207fc13e84e9104e1bac4788d791f5907fe556898b0f4a09342388b3d0e121ebc73c800f06e10536176800d0a661b2c000822f1686260c8e48a55041a0a147bf85bf1672052c3d28847031608aa0a5c24d004a0cca006c00d164d044659587f1108e1ed422d80bd0caa4bcc34a847a801b00345a2406d85da0efc0c7841700a601b41128111029a005a006cac1168600047bf87f1000e00340a5898315522c6c30a86510d0233dc5478023026602f473981e88297001c0ff8aa9057e18542bb833b07be2bf42c9814a83ff1b2c7bf87f1000e1c84176802d050a2aa459c8615151e116c05e8363082a052c31285f90492211c424864d0caa0fb409981e90d2a214c3e981ff0cd637b41f281ed019d09263d287c1004a04cc00b803d03d217bc2f88695099e4b44821414b8e422bf42da8691130a30543bf80230295002e0058580801b003459342479b262c52006c00d168904fe51d80d50c3502ee4228474801b))) (q (ReplayFast.packedGroup 6 0xcbc68b82f3027d002e006800105da002c026805304ce00fc02f806512ee2c540348741051e14140368af719461f4c4098d2f087e211c77c85770cb204cc0dd4069962a25dc0038ef911122a8c7e4808f15a2167c4808083108e328432c840a80cb0bb4000800d00160134029803f04ce1d543db8ce1000e13fc77c884907f601940348cf704a204ec0998a991562236430a828914fe209436681ba80d33be43db875504ce381455c80f70c2a21dc4128a870fca1f8c14480bd104101963db884907f63be43aa826709ba1dcc25b806519ee04ec09c81330256236447a82891aea209440f82070d9a1f4c1258857037630d40d88a83089a177a032c7b70b0a03dc57a882710ee20947e2877f0fca06e202fd13700be2c54398871119462b4425b8af680bf44dc133875519c2019432c865b000e13fc77c8fc9027601ac09988d912120a2421e8825157e1b340dd816a807f014c026800b001a0004034809500be0a3c01f8007154500fe1768533007d017e04a897700d20bb400585330d96014c133804d001a00040038ef91546108c0a687a5108e212455d83fb0c2a03dc5449321103a017c4124095801601a4365805304ce013400680010eaa1edc67084ff1df221242c283fb0b1a03dc29e854910ee209438687d30fca1f8c19082890402272c46982210a62056419781a1017a02dc00b92870aae474c219824280d30bb4000800d0016013402986cb00ca25dc3988069051e154457b8b25226e14cc65b8fd11f8a19ec34d809507960cdc28c878b0f1e1bdc77c82a6812b2aec2bf812680d344dc423881d0a8a3be42c6915e80cb44dc133875519c2001c27f8ef922be16142c682851052151455f8877104a05ac02fc7e50fc60a24367882080a70134005800d00020bb416188171df2014c0328069149e2c5455188891f92023c568859f1c56020c423865900be4bca041c7a50f7a020a047cb1502a201b4011885725a2105407883e507da212c42486590f4a020e97981a1029901b633d8d33224101a603280530002003402682c31df2205c00587b719c2089478088490c9a16341fd8139026623d4034824904a21c4438d824b0d1a079a034c2250e4213746ba8095041a3e5c27d8a430ffe10b46f6406580a60004006804d05863be400582ed226e05b460184ff1112196409c806b11ea24240328b250ac20ef2032cfc911123be427a843d041a0bec6ba897f00bf167c346915280a70134176800b001a0004365853300a61b2c77c881700ca25dc551842309e605343d2884710922aec2c6853d00bd019636582c31df2205c3db8ce11e020374424858d0a7a15142df881d14821f4c0a5805f93961f4429884d711f1014e1618ef9226e457c60184ff07f6163407b8549103a3e3c398404d85da002c0068001165614ec050804d163e01b4133805315b61b8c02f8b01158a099c7e4898b0b8e2a4c19d8da30d9e023c0a288c911b222c40f98aad01062094144806500d2153a041c7a50f760934144926680bf3f244c586871dda253462980231e264024047815903022364145805f104a083c1444053963e1dcc25b8151160244cc60c8853082a1f4c4068ac5022e37d4126861100a60efc9688195021e11da036c00d1656013458f8fc9001614ec176800113ce29648ef919100da2b6c0b886e31c56026c58080cb0bfe020c255904d158a38ac4c5900315260cec3678961189207a40c4813306e23cc2065cadb14b20ae45e38db081373f244c586871dda25346299009028a056448c828b1d32197a036c00d2322002c05082ed00da2c046998bd1071e1d0c3ff83191bd901b60058b2b09ba01344f38b1f00021a1c0ff8ac4809b003400580a100020bb404d806d09ba032c7e2804c819714cc3658b01059e18bc2ad83370c8a040c78880cf0af61a22026cac50ba6137413385330d962cac050853b13161c840658a930676368c367829f011e07a40ac8aad1192220c0a587a5110224a407e8101009a09dc5be8207193607ea065c53301420954065850f0cf60cdc3ca8f4f0e7d032e0bb86b281432cac59e84f11012191c65b8fd1060215bc8a481b50b5901b604d800b001a2b6c2a88b011f8a028456282ed0ee61544299857f00da472c6fa803f884600fa050cb2b167a13c42a1864681370bb400585330d960034595853b1316000452c91df23223d442118b3d029a1e9413e8e591f1602844138829059e18343058d17182a28e456d818901ae122404d84988143296459582ed04fa39644148483095a345a005c00d00021c8417680cb0142044408e8977162a19443408cc915a212dc57b81b70fca1f8c186800a823b1d543db8ce104e6194432b897315723be470281330c2a159c543411185863c1c13987f11df204743db8f011b2a0444142812b0336293208ec27312ee2c5409986510d0236e46c9824b102a49c2088cd9503450286065800d00020bb44c58b2b0a762c7c6dc8f070d021f4c94087e5167a0284133811115b6332462986530c9e402456281590516143c2a78a9282231c8426e880d09862a4c5808c090015028658f868113161c844f38a5923224b440508adb19921b8c6298653201202a40a184bc81432c7c39084dd00162c046998bd1023a071c050852880172ffc34085b50016028a065c00d0002032c15f8125000e1fc477c827302ba) (q (ReplayFast.packedGroup 6 0x23d4103823f00061c2424581ad0366073c0f4406396861d1403086e7226e1c3c9178fb300c61432032caad0d821b9c3a283d30f06014c549833b05d620b42de80650b3a1ee4034cfb3090e3dec412406586761b9c09c813b05c22344103845c80a710c4373874500d2356c119850d0542142a016c74500020034030805f02ce0f4c032802d00a62c6a016c78302ce0f4c3a287f10dce4aa4003865119ee364c6ca920f109604e409d80c307da234457e8069005a2a3c41582e1040e09046e5837703ee0c2415540698a3e1f4c2fe86f91dad01966ce8d93050a2c6202fc00d05ed00c68018a3a801b0004365800d02ce43843a2803100c2017c0298ac080bf2b14018c867001900b616687b70f250036365800105da0034016813d141601840328053168a00c48fa40538dce3dfc3db8ce10f26306c4248921040e0634195858c80630194365813d00c20a1400392fb09be2ce4026853300da04f436580610dce0f14029837d105600c2029c4df02be3dfc029404d827a1b9c2ca800725f63dfc030804d0fe24acc02f837e80cb1b2c09e8061050a001c97d8f7f04ce2cc459b8b2f0f6e33848fa8849031a0194115858501ee14f443b88250fa60a244e588d3044214c419784d71b9202da032cb3119c204f43db8849031a2cdc8fa800725f63dfc03082670d963c1c0d18273028604ec0998af911b20a2440f824b00bf068434b80bd04364bd43f985ec807f17e42cc8196805b000453b82ed166a2d2c01685f916861ab468a8da110a500b659a87450dce2d2c819898b16022d0c3568d1517ce214c0da8146801b00fc0068001005a2cdc52d820d18362d12016c00d000247d417680010d964214006802d0f0600fc030805f09be295400392fb00ca0f14034853300db18bc27d8337057610b408191a280d30bb42fc84df14aa083475e84830dce3ecc3d2800725f63dfc84280610fe20dfc0d080bd0d2e4bd410d9003045a17b427b92070cde033a032c20d02be137c7bf80610d962e34029405f9efe2cc452887b719c208342df818b045604ac783819b0345014e373811f02e600c2026c6e70b6a20b41a08270807f0004505402d801a0004365802d1b3a353c8428fb3129e0a14529402d9b3a000453c8a6f14e228f4825910510a6169c11d823720f61d244248bb110aa0f34233400d80022cd43738b4b14b229dc84290330b2a2d0c3c286ad17ce31e40f8885280170cec1118c488003002c000802d0ff60f4c595800d162a19440b38847000e2aec3d28d13154607d401285190cf60f3c31685b515ed00b600083d300162cac006879916290036005800110ce2aea005c00102ce0f4c427872105da00343aa802d00161edc6708273000e3be46ca87f110921934142813902560fb447a803f1572381458c81f508621fec6db805304ce18540268a8680a729341068fb31cb235d4197848309ba0bcc05b8deb02e228bc39b8605038222e412f403f82561d54427872102c6219c3fd8a97042a00fc5218053009a29f2029c2550c1e0ed42e1403f841a3ecc72c8829065e120c68b82f301aa186c513400b801a1d54016800102ce0f4c176803f163e017c133800b00a601941d982c705822b6c549833b00d212ac268904d1a76153c6c3865320d101a65068d5f04660f3c38e40658ff6099c58f83d3160219f405184ab141a320c12a8adb05ba38e4776854e80a71fec3c18b1f0eaa0f4c3d287b90f7605943ce85190546014c1d982c705822b6c54986e30676019441385bb036601a414c8aad004a0f3c0fa4069840e01cc00181f7025e08cc82384ee80cb0cec7bb882d0dd61c0c77a870118920dc4273818907de055c2b98133066a0f62029c7a502ca14643fd8b1f07a62c0402985b50cfa028c38184ab105a2834641833b04aa0b72005c2670eaa0f4c89b8471167a13c4383800b0f62081c41585b504622c0451c87a108a62a4a02fc03f001a1d54016800102ce0f4c1768a5923be3d4459e87fb00be09f472c88271052345c06a8065058e2a4c034805902e2032c39b86050e6a17fc02e84d1016209649698465029202aa034cbd108c23a12032cb1f0e422c0433e80a302320ba4255846d0e6a13740b8405f82ce29647a88b3d0ff6477c1e987a502ca1e7428c8053058e104439b8e8502e1014e58f8755160216d433e80a31eee18b431b86531d460a2c19792df03d500fe0538000801b00041e98b43001a00fc58d8d93057e2c6c4c183d31b3a1f0437e87fb067e030c57e403f801a014c5a1800102ce0f4c0038f7f0fe200b45548b1b0ca2364c60187a50f822b040128165025607d430a8519115a19ec1e78a8f0c66031c57e81a9007d014e117800d168600040b383d3000e3dfc3f8802d14aa2aa458d8e650b7e19446c98b390256212c3d287fb115a0fb45608165004a04c41c281f50a3230cc33d83cf0a5218cc57e81a1007f3a8c0ad400d8002219c560400b905a387419d848080031c841768001001a002c5a58b2d0eaa1edc6708ac7000e3be44248aaf07f600fc2a285490b7e248443b88250e1a296c41482fd03a218541938a9511a60ddc49488c30362109a01fcb4b000e2abc77c898f0eaa0bdc365828519c2193456387b70e4204ac01f8a5b0c2a2a54026c33b009a19b440f404d827624c4284840b1b821fe201fc98f041a39647d984831052) (ReplayFast.packedGroup 6 0x35ec296852f0996031c716821e80c701e453b8063097e045a03cc0630126131c17b884f07a6041403c8973162e2c6c1598a87149a41c41398209067646ec003837d0ab204ec035837b11da23fc0d880fb084e0dd4395808d0ad2377c25c807f89c6208a03cc12900c6024c17b810507a6131c0018651012a03044bd8a8b14a20cec003837d108e212c1398209154a1e943d483ed165e01e457c81a909fa30b203cc19f086236dc1e78861214217f40eb8113055e1e240e58e0313f616c4627821902c201e403f40c180c6024c09482f7020a02541e98651109e131c423884b04e61efc1fd83f30182110c09d806b026623b447f82f90222165c2668a8314920cec11e91bb0352177421385691c4103060318093098e04a417b810507a6194404a84cd10960fec42387bf0f5209cc00185d30886165c03581390266242417c80e90676372c2ac81a905c21234054c52103d218d40608f68812b0bdc1e98651109e131c00186fb1662260c5478a5501021d4c19d8209047a46ec1e5884706fa0dec07981b1012a043406586d30a8e016a04ac3d30ca204a457585ff17ee17c4255867b079e1cac36a86d305ea15b4054409380c60bdc08281190126025208cc437076201c4801860f0d6e336413085fd1b91024e17b8105086e0f4c1d88119000e024a08cc4371d4102060038aa880c7018c00f8081022f2bbc41a8002822319f46538d7081030204031801f021f033c00141078ca20ac433f819901524074099408185ee04141e980630252020404a80c38ba6354c08283d3003e194422180c3000e1fc4020920f1b2e29ec55281a90b2e1ef42ac806b026624240f481070a423da42de829c816b04cc205829680c70efc17b83d3020a10dc05a810f010201c46f9909519b2395c2fe801710c2018c091408181022cd45568b01067a16d441686e71e9102060888835010104460038aa30b462a82087c437077e38d2080c4b3111d03fe1c08b7681e33acc1c686ae81c3001c55240dd800e2aba04bc123012d035600f84bf108200ca067c8350245032e377865104c6010422187f1024204cc5418a4911ce0cec3f581a9084e2e52063c4c11b5d00de33e803681873efc6c98aa0816f394452c40b3954a2a741a38a9881631274249908d16ee3d2c0b4927d01e102ae19d8398814f1bbc423878b0c9a0382051ca4708b22ba204dd08d00fe0ab42224097800e2a6a04ac00715410206532808b000e2bba036d0151b860f8464f403d807a000c18f403f807e10ac00784cb1af500f600180690d961abc0c982e317d201b4001803d04ae072403486af03260b8c5f482ed062610243db82950102020c42483fb012e0c5c22486550129025e171819306261edc04d83ad041a21241f68be9085643041f182b50216025c7fc81e3014614f44e5807f02c213ca051c7b710920fec2da82950256028c4168911065d028e3db88290e0d026e171819306261edc14a8be90c2a0c5c22486550cae0256099808f930a358412540838a66108c07584f3002e135c6f6408180060b8c0c986af01060c4a039c53301d61aca01ec00300d21b2c357819305c62fa401e806d850a0c6a01ec2ed00d2000c357819305c62fa403682950812189404784d7005a0eb442483ed1b6e211c01e80730bf2195432b812b1f620cbc05b855306061cbc6f6825e807b17e439485ed09e637b2016c2ed0c4a17e40168235007a1dcc2f7872d0101023e18986af05c6020e5a6841280e718942fc85330c5e0d442a8855b0c8a040c78883390ba24c0c067406d8006064c17187b7062501a617b83d300060d9c171806786b2064a031cc131bd500b612987ff085a0aec7e0400f8b8a1664976400380062aec016886700062cac5938001027a00b41e9827312ee29b45918ef90fe20504458800715460bb458a800f0ca236743ea884b08620fb40318ad100c209fc032cd71185a05ec62840639656194442583ed12ee3be413987f1027223d409988630b3e1a0c0cc82f9112a1b6c71081cd09fa04b4190832308d220f452783af151101866db85fb0bd60a3402fcba108a900b60018a6d00020bb455d8b23164e04f459691a7005a2c5459588530cf600145928be7082a001c551805f15ee12c4029405f96462c9c09e8b2d234e00b458a8be71656214c0da867b000a2c9420a800715463be42fc805304e61fc478392f3060a3c8439540538a660d4418a81031ce900b65f38b2b10a606d477c89770166328c444887b25e604e479e830511fa123a007c247165500366ce87f118061ed43c5865502721474313844e80171d1c1bd40038002003402f83d300062cd458b865119c22cc2001c00d058200b45a1800d163e1d1400080610dce017c0b383d3000609fc6b880a30bd216d45e4867d01e612d44168f7701fe0cf419d87b9155a2a4c00785c523bd000e1e980530f061d145a186c100c21b9c031806700162ab419e8c85105a1564001829880a71d145a186c100c21b9c89b870f09e22cf49178b7d0e220992005c3d30ca6019c36086e70f06014c549833b05d6002c4168559040e16f417081fb120a0664032835f02fe06141db8e4d0dad01963298067030605f436b8ef1076d018e3a28b430d82018437383d300c61e0c032833d105a16f4036859d0f7248bc034406d8e8a0cf42ac86e7105a1b0409c81330532)))) (q (q (ReplayFast.packedGroup 6 0x1a6425f836d000e03642258855153204042524071800e2a72030c0072249015e00f800b0c5e263406c404d809a3c8c001404f882a0f2c1b68057094a12a43d2804e80a7026c2208535032a01f2027c1dd24de005c081816f16ed0136001804d00e100ae3e989d71bda2e4403a82b5088100a6014802b1892255a026c0530016013c02680270d96000c37d83cb00c2219c92f40618fe21d2c1398ef9000a1f745f384b11e0e214c0da896b026604ac09d813911ce07a44568c691182368c254823f060a02ac170850d042620a4378835d06c2148405d405387a6014c92f800280a702a4013804d009e000c00587dd17ce014c19d8bd5106a291c1ba8ade80a70f2c3658835148e259c3ee8853036a1d2c029837d15be20a41a08e931b060fc2029c7dd10a606d477c805302662b7c3de8e9309521292029c7dd10a606d447380c1084a0c1490f8368809b002c013805300c201345458867166e0cec1398f0706fa3be46d180bd16b90186005804f10ce014c02685d30796009c365874b04e63be43f880610146296c13d898f152a08f4099833b06ee239c47d81b1084e03ec04685691bbe1cac03f85dc81471fc477c82730fba3c1c429869701460cec35d8bd50a01028e4ab8a3f0266239c055406190ce000c92f82670fe23be43a5827307961bec00287dd17ce3c1c429867b0d2e028c54684a500c212a448081e10c061e942c786e502aa19bc09140a39df2028a030c74b12ae288c252823f060a0184378850c80a7014c038800280a7002c317804f07a601340018027015202d452d8a95014e0cec8dd841500a62bc205ac74b0ba61b2c3ee8be710a620d40da91111502106421083728153043c02740a787a611e48b580a7167d028e19d8bd5015101360018071009e400c005800310ce0db41e586fb004e1b2c77c80b5009a1fc4139925f0e961f745f38f5910a61a5c252823f060a143441486f117aa04ac46180ab00c2287a026c00b004e013c05a800310ce20d40268af0813718bc322816909f6034c075809a809b18bc3a587dd17ce214c523900306da0f2c051804d017103060da88e7123a0a0c21240b9836a28a4564804b1bbe34d425240b5807e048a027c003009e3c8a055c74b0fba2f9c4298697084a240411d83691bbe138c39540a98e961f746d180b4812b219c5574075884601ae075801680af0f2c17a8ded094a3432026c42b18460a1c2178057095613046f682bb02361f4c6f884450e4a08041f68f88804f29cc02684bf004d01365398b310016025400f8397074628d4026844b01ca2b5c0038aa910ce400c5a28afd1d260d1c0368093167101365398095074628d400f89831662002c36582ed027a2c9c3068285000e2ce4554886708562d140268075037a014c33d806a812b29cc003810f1551024e1df81e105261f246fe8441080a037a03acad715520db4801842b01722bf433d8699068e01b40298b3880d714cc902885301d61f4c6f6801680c71a6c20f885680c304ec09c88c10129002e0058a7700c6003e51c83a3022d002e031800f01da01d40058a6b12e62c5c58d82b3150e29348388a2f0676001c10491bb06fa0dec07c80f501f6332c6e586f103f204e43de88470a8a3d52005c07500c6003c076806112a6059c5378a5d144229cc53c8a3d19a613b411e868d0d16209c414800a80c3018c00780ed000601c4031800f00ea0bdc1e9865100c203b400184cd04e6211c42587bf0f520fec221859700d604e4099890905f203a419d8dcb0ab206a417080a903f1018607680030df62cc44c18a8f14aa020451a8753067608f48dd800704120df420a80ab06f62bf407c809305ee0f4c3288d9310962bac1f680c104c6152c2a38b391cbe018456b40c180b604ec3f5856a812708f41bd80f501f246ec3a9841908420c740ac83c304063c9c062407580c6003c07680030df6099c17b83d3020a01d44b98b1716360acc5438a2f04e60cec2ac837d1df204ec09c81331182024c04ac21305e607e2049c2411b960dec07c84c480eb0bdc08283d304ce018c00780ed00061bec32880750126110c00388891df2364c6cb85970f7a04ec0358141027204cc46089091162019457c8a830e960be419d8dcb0ab20b84109852108ea0d82049c063001e03b40018071001e018c0768003019e01d4031800f01da0bdc1e986510e96211c082884b07f61efc139844302660be409c859707e6354c0618a7b0ab206a46e581e903f203d47b4407580c6003c07680279eae000a007c06305ee041421b800f095e000c76184af00060f4c3288027000e01044448d9310963a9c1f680750f7a04ac4568065106a2b7a03ac3d30ca2020457e8153186501c641a8ae6804f0f4c328884710961e941f6809500e236dc28f895100ea17f2007c2f7020a0f4c0318027074628d4517894b0ca2003c24f867d1a5e364c3df8ca705fd003e0828063001e0362013c26705ee04141e98063012603044b98b17145e09cc0038ef90fe22a8409985c5116a03cc0078af50b6a1a4c67e81d5004d003e1d78df300e210dc00783cf2141030617b810507a6018c32880c1000e212c1f680c70b8a005461940c79cd6000a060c2f7086e0f4c328884b07da0304038800f01924282060c105012b0f4c328884b07e6022a049c00305ee0f4c58d8651019e483a03cc42b001e) (q (ReplayFast.packedGroup 6 0x14f43de908d108e19342a2881d0fa62e0412680df1bf900c60548817000a009c018808a806b3ff400040318762078461b81c105be4224846825b0a6a027472b402f8062001200dc05304e62a0c2da8ef90fe2006c3bf81330495002e013800500160e4400f800f097e12bc53c9003005e1d6452f400f800a009c02382ed0c4a1532005c027000a0004007802b009a016c02b895314f22974510806d00aa28f43b1830d04e6297c0208da3006a298c025806100be002c32b8064806b18043b58edb015e15e427982bd211a00d2036c953000a000418680cf14bd015e02d802b001e001402b800080a70cec1be8ef90052014a02dc005000220d402d8a6480cb04dc42540618f7e0c9442482d91431017e8048cf280b700140138001009a20d42a8800f00562bc477c8443012e0b1454080bd1b461f345148a471592012c02d813300bb1ef42cd88470a9202b202dc24b03d234d4429404d800a0004791800500020134015800f00af497c01b8ef90fe200a454080539b4602f4005404f861a2a6a026c005000220d4532800f004e0014000860307ba133c2ad923909a207b4027883515020134814404f877e1db4198824e809b180c1ee855b099e1344089923903da135c15b928707c608044a2400f800a003c018404192a63a248da829b1e1a195c1ea40319e460002007c005004e0004017802b008e0db42e986cb006200dc5148af112ce291c00782731592012c77c87f10272050445488b7201612ec09a80d7021200fe34b855c806f0104002403180563be40028001008e009c01788351d4e00ac3658af12052291c215805315d22e043d48c7f1afa21f47aa402f808e1fda015c0051eae0002013c027005e001400f802a805f009c53b8005005e28e41d1802a801f3b6c952800e805f00140138b43163e29dc4c5812900622b6c17b83d3086e0b1c580867d1ae2314c71c8eed01e6069427e9095155a00bc05b4031804e29dc0028307000a009c015cf470001009e00282f707a604140158037003e000437d80310886009c01b801f000a00047618037003e001417b8105000e00041e9865110960fb441a8a9b08623dc45758d9715d21fec02f4031803e00041e98835000e0124018876b106a3b6c26490f3100e1cec1e7803e8093364c571403f846647042238928806f0bdc21b8105000a013401b82f7020a0f4c0028001106a00fa01bc2f7058e0012015c2f7020a0f4c002802b0092007c00086fb009e110c013c037004e2b8c020c835000100de3f88b1b15ae043457e80411b2638e401b805a809f0014024801f000200ac09482f7020a013c76181051df20f4c3f88007088600143288d931b2e1ef4099805705ea02241e784fd0db6167c71881f51531015e328859703d2066436a8863194e069c6438a7e809f0f4c00f87f1088604a458d8a8f15ae19440208d9306762bac42581a90bfe041c17a805c8093001417b8105086e0124026cd6d097d012600282f7058e00ac08283d30002001c024802715422bd42c59095010a07d2013c3d3000e000441a802680930434295402b85ee04141e980050056007c00088350a3600fe003803195d6009c571402b85ee04141e9800519ae12fc00088350ed639f40038aeb004e2a8445c858b0382027c36340278fe219440208d930f7a259c09588ad00ca2b7a011c0050b6a128a007c4c90ed632b435185f680173c1c1398500800b001453b800f0016219c01583cb000a2d0c53b8023097e000c52c8b350e96262c00586ad1696214c42a867b036a00c458086911f8a0dd40368027152500c63019003152608f46d9892880570014011800b10ce464a013c04f1679008e0028f47000a2d0c176800b14ee000c06a8b010046007c43386ad169600ac59583bf166a1d2c4338b4b0796079459e84b100f9008e002800b00460014556803f004e2c045a18b35001600c46fa8be68063099c1b6844b00622b6a01fc005004e2c040058867166a2cac3738a77067a2d0c3568b4b105a00ae59a874b21a60332013c00b000a2d0c59a81151526393c011c86716950016005800510220014005804d003e29bc25f83a31466045457c836d004e00fc22580e515a6001c7e28aa5085600ac34885b51822008c177402b92f6024c0158b2f1e8a276c91f87ab1afa1a6c0ed403f800a002c026801f14de12fc1d18a33022a2be44bd8391004e0bb409e8b230f6e00fc1e5804900ae2b4c7e2814280af10ac30681e114de25ec36586c9031e06f41428849165e0fb46db90c102ea038a024c53300e225ec3658285165d00fe00280e114dd00160028a6502ce20d450540318e96012420e86f4800b009c026801f001612fc1d1800500ae00fc018886714762c0c2da8061165a112c56e8cfd01e61712030c6e70f6e21241a7882c8063219c018403f809a015c25f80cf004e013425f800500ae00fc3ee8985259900fe026801f0016400c01f851280af015c00580070129015e002804d07460e8400f800b00ae018425f800701b2112c0594061800e0f9a02bc84f00c1001602683a3097e007c00583d300ae001451d840300fe024c22583ea80ff001402680270e96203c37388a4800b013400f8057097e009c1c8800509be033c00582ed164a01f629980719be601d202bc3d301ba0f4c02680270e96007c00587dd00ae01840388cd30d36) (ReplayFast.packedGroup 6 0x3e36585d307a62a040078af080330f4c17b4017868609ba009c0010752005c0bb85168013003400f8001004e00240098019000e0f4c0168867009200a4015402d87a61324016803d00433674010403d87a6219c3fd8a0d009210446bb402d87a61dcc8798d9d08be0122014c0290f6e28c457b821d1511004e00283d3048a004a010c8670091004e4338007009100260008837000200240098019000e3a9c0184013804e004c00487a50afe08bc27f8007006100260098009000220dc3e54009800220dc00080070042006400440218002004c4e68027000e1e941d4857f108e193442483ed004200f4037851106d63f541ad85030a6211fa010c0010752070c28b836b0a620d6a00dcda30355004e00d80071d4e00c40104009801200b436580128013009c2a880088043000441b8021000e006c7538d9d1806457c0458aeb007e2bc2020c34b1c4d00fe1fa818d15d21f5c65b8fd1079a11aa01ec55105ed00ce8af8a9b15ca2bac574850711310086000801b006600f4003802115d620dc7538a9b061a00fa010c02709922bc40138a9b188e008201fc98f155e2c0c5968b4514762a542da8ce104e603f41a18ced0bc2195c7b483791e560a0201ec01b004e001c01982f70d961544009ca9b15e2004c540924f145100be32691a8805b3a9c54d802f005900ce013801b000e3a9c018801780020ea40bb877b08fe40449328389002a096c00b8043038e135200dc001004e00e41dd8517000e00cc00f801b006f022c01ac96715e20c34575401b800200e401383bb0a2e3674423864d00360bda019c02712ce05dc018caeb009e2bc2017c02f15e2493c5404009804e2bc454d8a811c5e28a407c8008805f2c0c57a8af7150606747be817919ee3ccc20d8fbb02660f02016ca3b145e288c6048a2a804f001c559802710ce008a015c10d15fa2a3c6768a34804f0044000883700460f4c0038049004e00a60288b1a804f008c13c83d280470f5c000402192ae0c34547401f906e0002009c00f150500460038aee801f106c1a18db51f76307c3678372801b001c559400b8322001e41c8000800b0d34000400387a609a2000c001063e00040198583000500060068867001600040028007003e1abc171801101e2003c1d6401185da001c00f8005001a0e4400081e10022101c16f81c1211230dc846825b1cae1254291876e802300041718005000e007c357800f8c2a1452002c00d10ce0012006c007003e0004357800d05ee003c1b382e307a6194421487a504ba32040b287fb0d6e104c1c284da801f001c163801e801b00040fe883500020d9c171800d00ce0f4a006c001035e0d9c18981c908121f740068ca304ad003600082e3062607243ee86af001e003428a400f9b720d9a006c007003e000480180f100f20eb2003c00103fa20d4003886700d1001e003800b80020f22003c00103921abc5f482e3000e002c18d801109420032005c00700020b8c189803d05860bdc0e480050d5e0afc2bf831703262d3420987b7005a095c22486570caa2fa41718021011d001e00082e306260bb417b81c9000a1abc0c98b4d082614cc04184970635001600081fd000220d420440018002219c0134001804e00140008a7716862d2c0038391003e0c1c25f800f15b6029458082ed16563f140f780730141001e000803715dd00060028001003e001c53c84bf0c2a0372003c001003e002c0038a670026299441a8027095e183453982d10ec607844a98005003e0e443658a6d0f6e008c02c817103b2053c079838319c219344248ebb07da16147fc81df062201aa011ca6d004e12bc0f08953000a007c1c8802314be30dc84481c105be096c8468e570936148c27c4023800a009c1c8801f00463df42d786570caa145c2b282751821008e2998517003718e42d485368027001400980a505d9004e41a80050c2a297c539895314da0c341c98ce0800f000400f800b004e001425f8615014a0bb40408013000e01cc348850e800f001c8af8aa3154e0d5c6824013800a0db40038238800300c400280011e46004c05480050002002c01386cb0052006c41a8adf177a2bac60a80230081006e014800b0152004c40b87f11d4e00bc0e982731df2006c099802314562924565804b007e00aa017cafd146a07142da86910d2606fc60a88008053001401386cb001602a40098035000200dc5758ef9005e2b7c0208a47159200a43e68a8080833f1477c8ea709ba1dac540833b017a368c0ac88b31452291c5cc886f10162f4c3b1823320162e7c09a826b00ed00be5758ef9102e001400080270d962b7c0208a47159200a41fd837d171a212c5148355005d00a67538a291f8a012c02e8029026600aa020cef91d4e1dac058804d00821d8c523404189ba0104023404d87f61e7c5c640479f8a011c3f28368808f10ac1b684a503d23f4442a813315d21f4c29e824d11f203fa020c1a10d36335484e402f830e12ea015c24b03d2215479e83d080531a6c2ae4013800a000479180310052002c01580130037014c4ab801a802702a4014802703c2002c00283b1006e40a461b82df19b20fb4846884900261e942924029805e0014000802924bd00c6002925f000100a60158031004e078405480050002002c41a8ef900522a0419d80bd1b4600d456f8fc503d2291c3b1837d0266))) (q (q (ReplayFast.packedGroup 5 0x82a000c40f0001008601d8000803b3f4c000401ba0de000200cca470eba2b92004c00110722acc00088370002000c41c801500320024577401980020eec20083d3180210c47e9809102160dac23480e703ae0072004c001002a000c41c82f7107e0064575800512ce291c5788ae50012082a00cc001002a000c17b883f0d9620e400c4017802e260a00cc22f12ce2bc4572800915d62a0467087b71092001400d40158002000c41c8122800700340008837000e2bbc0038003001f003c1e9400384d2000441b80028027291c1d28a288013371c52340038002001c009800307220bdc0158021005a37dc0148023006e002400c8ce10c9a00cc3bd847f24ca00540138644803328d41d28a5480131534353855102e2002400c80bf1806046c326809c8057000417b86cb0026001c0018031070e21e401780391b8e00aa018c00715e2001c577800712ce00c400382f70026002c00183910a2e00ce57591a905ce08bc5238ae50f6e2ba45c0923f04da0e52011c02d25ee0e9404340138006008c00380130002001c17b86cb04ce011400f8aef15362bc4015c96715d600141868ee11e560afc8d48ac915ca1edc42483f7042203dc4124023800e2bbc0038af1000200cc011800705ee0eac4b38a9b082a026442b88550cf62bac186802b170100ce0008005000e008c04c856506da0bdc13380030252085c1d388db15362bc45758ee102b2018c56f402b800203ac298861d0a6a00ac2b8402f94b20e6c549402d94b20e9451c4029949e0e9451840278c720dba010ca5b074a28ea009ca81073a28a2004c0130b8e05c2001c011003e00140018d9d004e0f4c010915f108e063455f86550012099c01683f515763bcc374845700520d22004c00900f6008401383d30006367442386570caa13fc4248abf005a0fd45588abb148604e46a38dbf040a1214170804103f100b654b8021800e009c1e98003004100a631382a4804f000c003803315e1006600083a907162fec2fb84351bd1000e001800c802f2f8c27f40038006001c54d800f0069004e00083a9017e18ec5fd838902361ff4302400f90ce0a42001c00307a6002415f8783004e1c8400780130f4a13fc424884707da193400c8171000e005c00083a9017e14441b5835b0f2a036a00cc00107a6002415f80130f4a211c32684ff0f06009c3908839002e00041d5843505b5005e17b86cb15362bc400b8ae515020d0c14f4017802e2a3a009c007005e0f4c00780270026001c004808b09222bc2007c00100521e944e688470c9a001c04580190c5e03ac322800f12fa11fa015c0ef077100a6000802707a6004c41c808b05ee) (ReplayFast.packedGroup 3 0xfb4326800300360bdc03a82bb255e18fc63a401b800600243228315066e03bc012810300361f42013c0071e490086001800b1e4a212442383ed0c9a009c01080eb0cc601d2010c00318d6034401081711bc1009e2aa82d7045236da010c003001231ac06885d9029a14c42be85871396157c231401d8006002c00e80210f4a211c326807505ed008e0058003002a00240038023004e3c94424884707da193427d87ff05764abc3d1840d13ee18fc6908170804f000c0058f25108e193427d87ff0595005600a826880470074010911309f5002e0058007001f003c559400d802a003200ec42d05760072002ca47000a)) (q (ReplayFast.packedGroup 1 0x9a40018005000e2bc45728ae900022baa002c0150012001c00b800b00262bc4572800515d5002e00a80090016001c011801d00420f1c0138849108e) (ReplayFast.packedGroup 0 0x1000e07f2000c01f001a000400380188003007c0088007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  intro h32 h42 h44 h58 h59 h61 h120 h122 h126 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2846,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z4000,Z845,Z845⟩,Z1508,Z2254⟩,⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,(R Z4066 u42 42),Z981,Z981⟩,(R (R Z1687 u105 105) u113 113),Z2385⟩,⟨⟨Z490,Z3661,Z490,Z490⟩,⟨(R u7 Z1124 7),(R Z4130 u126 126),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1835,Z2547⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1353,(R u71 Z1997 71),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2883 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4016,Z882,Z882⟩,Z1552,Z2277⟩,⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4082,Z1003,Z1003⟩,Z1741,Z2410⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,⟨Z1163,Z4146,Z1163,Z1163⟩,(R Z1875 u5 5),Z2594⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,Z1390,Z2033,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u122 Z3090 122) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z4034,Z913,Z913⟩,Z1573,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),(R (R Z4098 u32 32) u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,Z2430⟩,⟨⟨Z558,Z3898,Z558,Z558⟩,⟨(R u57 Z1226 57),(R Z4162 u120 120),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1914 6),Z2647⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,(R u122 Z2155 122),Z2770⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3263 u123 123) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,(R Z4050 u32 32),Z947,Z947⟩,(R u128 Z1629 128),(R Z2355 u42 42)⟩,⟨⟨Z450,Z3602,Z450,Z450⟩,⟨(R u70 Z1089 70),(R Z4114 u42 42),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,(R u128 Z2471 128)⟩,⟨⟨Z609,(R Z3914 u32 32),Z609,Z609⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1951 70),Z2664⟩,⟨⟨Z784,Z3980,Z784,Z784⟩,Z1468,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2853 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z4004,Z856,Z856⟩,Z1518,Z2259⟩,⟨⟨(R u7 Z295 7),Z3372,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4070,Z986,Z986⟩,Z1705,Z2389⟩,⟨⟨Z500,Z3670,Z500,Z500⟩,⟨(R u7 Z1130 7),Z4134,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1844,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,(R Z4021 u42 42),Z892,Z892⟩,(R Z1559 u32 32),Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4086 u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1745,Z2414⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,⟨(R Z1187 u32 32),Z4150,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1883,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,Z2042,Z2755⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z924,Z4038,Z924,Z924⟩,Z1579,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3505,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,(R Z4102 u42 42),Z1057,Z1057⟩,Z1780,Z2434⟩,⟨⟨Z575,Z3902,Z575,Z575⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,(R u122 Z2160 122),Z2786⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3309 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4054,Z952,Z952⟩,Z1634,Z2360⟩,⟨⟨Z460,Z3609,Z460,Z460⟩,⟨(R u70 Z1097 70),(R Z4118 u42 42),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1821 u44 44) u164 164),(R u57 Z2493 57)⟩,⟨⟨Z616,(R Z3918 u42 42),Z616,Z616⟩,(R u122 Z1315 122),(R u7 Z1965 7),Z2675⟩,⟨⟨Z790,Z3986,Z790,Z790⟩,(R (R Z1479 u89 89) u125 125),Z2203,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2857 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,(R Z4008 u120 120),Z866,Z866⟩,(R Z1532 u126 126),Z2264⟩,⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4074,Z995,Z995⟩,Z1721,Z2394⟩,⟨⟨Z506,Z3697,Z506,Z506⟩,⟨(R u71 Z1146 71),(R Z4138 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,Z2579⟩,⟨⟨(R u70 Z664 70),Z3938,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,Z2013,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 (R u121 Z2975 121) 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z4025,Z897,Z897⟩,Z1564,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,(R Z4090 u32 32),Z1035,Z1035⟩,Z1752,Z2419⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3824,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1194,(R Z4154 u120 120),Z1194,Z1194⟩,Z1890,Z2630⟩,⟨⟨(R u7 Z703 7),Z3955,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R Z2062 u120 120),Z2760⟩⟩,⟨⟨⟨Z164,Z3231,Z164,Z164⟩,⟨Z929,Z4042,Z929,Z929⟩,Z1586,Z2332⟩,⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4106,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,Z2444⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,Z1271,(R u70 Z1938 70),Z2655⟩,⟨⟨Z752,(R Z3971 u120 120),Z752,Z752⟩,Z1439,(R Z2165 u105 105),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 (R (R Z3316 u120 120) u126 126) 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u148 148),Z4058,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1649 1),(R Z2376 u126 126)⟩,⟨⟨Z472,Z3632,Z472,Z472⟩,⟨(R u70 Z1103 70),(R Z4122 u42 42),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,Z1333,(R u7 Z1974 7),Z2682⟩,⟨⟨(R u1 Z802 1),Z3991,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R (R Z2219 u105 105) u123 123),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2865,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z4012 u126 126),Z875,Z875⟩,Z1546,Z2272⟩,⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4078,Z999,Z999⟩,Z1727,Z2399⟩,⟨⟨Z513,Z3746,Z513,Z513⟩,⟨(R u71 Z1153 71),Z4142,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2583⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,Z2022,Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2982 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,(R Z4030 u126 126),Z903,Z903⟩,Z1569,Z2304⟩,⟨⟨(R u1 Z370 1),Z3473,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,(R Z4094 u32 32),Z1043,Z1043⟩,Z1768,Z2424⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,⟨(R Z1214 u120 120),(R Z4158 u120 120),(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z717 71),Z3959,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,(R u57 Z2080 57),Z2765⟩⟩,⟨⟨⟨Z190,(R u128 Z3245 128),Z190,Z190⟩,⟨Z937,(R Z4046 u126 126),Z937,Z937⟩,(R u128 Z1623 128),Z2343⟩,⟨⟨Z427,Z3550,Z427,Z427⟩,⟨(R u6 Z1074 6),Z4110,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1797,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,Z1281,(R u70 Z1946 70),Z2660⟩,⟨⟨Z772,(R Z3975 u126 126),Z772,Z772⟩,(R (R Z1454 u61 61) u157 157),Z2185,Z2809⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u148 148),Z4062,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1658 1),(R Z2381 u126 126)⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4126,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1830,Z2511⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),Z2693⟩,⟨⟨(R u65 Z821 65),Z3995,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2250,Z2832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z4001,Z847,Z847⟩,Z1509,Z2256⟩,⟨⟨(R u7 Z286 7),Z3351,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z4067,Z983,Z983⟩,Z1693,Z2386⟩,⟨⟨Z493,Z3663,Z493,Z493⟩,⟨(R u7 Z1126 7),Z4131,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,Z2548⟩,⟨⟨(R u6 Z644 6),(R Z3931 u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1354,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2884 u64 64) u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z4017,Z884,Z884⟩,Z1553,Z2278⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1742,Z2411⟩,⟨⟨Z524,Z3757,Z524,Z524⟩,⟨Z1170,Z4147,Z1170,Z1170⟩,Z1879,Z2613⟩,⟨⟨(R u7 Z688 7),Z3948,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,Z2034,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3092 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,(R Z4035 u32 32),Z916,Z916⟩,Z1575,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z382 1),Z3498,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),(R Z4099 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,Z2431⟩,⟨⟨Z560,Z3899,Z560,Z560⟩,⟨(R u57 Z1229 57),(R (R Z4163 u120 120) u126 126),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),Z2648⟩,⟨⟨(R u71 Z727 71),Z3964,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1423,Z2156,Z2771⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 Z3296 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z949,Z4051,Z949,Z949⟩,(R u128 Z1631 128),Z2356⟩,⟨⟨Z451,Z3603,Z451,Z451⟩,⟨(R u70 Z1091 70),(R Z4115 u42 42),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,(R u128 Z2480 128)⟩,⟨⟨Z610,Z3915,Z610,Z610⟩,(R (R Z1294 u58 58) u154 154),Z1952,Z2665⟩,⟨⟨Z786,Z3982,Z786,Z786⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2854 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z4005,Z858,Z858⟩,Z1519,Z2260⟩,⟨⟨(R u7 Z296 7),Z3373,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4071,Z987,Z987⟩,(R Z1715 u42 42),Z2390⟩,⟨⟨Z501,Z3689,Z501,Z501⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1845,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),(R Z3935 u126 126),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z4022,Z894,Z894⟩,Z1561,Z2287⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1746,Z2415⟩,⟨⟨Z529,Z3818,Z529,Z529⟩,⟨(R Z1189 u32 32),(R Z4151 u126 126),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1884,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,Z2048,Z2756⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z925,Z4039,Z925,Z925⟩,Z1581,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z391 u137 137),Z3517,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1060 6),Z4103,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2435⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,⟨(R u57 Z1235 57),(R Z4167 u126 126),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,Z1428,Z2161,(R (R Z2800 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R (R Z3311 u120 120) u126 126) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4055,Z957,Z957⟩,Z1640,Z2362⟩,⟨⟨Z463,Z3610,Z463,Z463⟩,⟨(R u70 Z1099 70),(R (R Z4119 u42 42) u120 120),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1822 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z618,Z3919,Z618,Z618⟩,(R Z1316 u89 89),(R u7 Z1967 7),Z2676⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),Z2205,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z4009,Z868,Z868⟩,(R Z1533 u126 126),Z2267⟩,⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,(R Z4075 u126 126),Z996,Z996⟩,Z1722,Z2395⟩,⟨⟨Z507,Z3706,Z507,Z507⟩,⟨(R u71 Z1148 71),Z4139,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,Z2580⟩,⟨⟨(R u70 Z667 70),Z3940,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1377,Z2016,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 (R u121 Z2976 121) 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z4026,Z898,Z898⟩,Z1565,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,(R (R Z4091 u32 32) u42 42),Z1037,Z1037⟩,Z1754,Z2420⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3825,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z1892,Z2639⟩,⟨⟨(R u7 Z704 7),Z3956,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R Z2063 u120 120),Z2761⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z187,Z187⟩,⟨Z931,Z4043,Z931,Z931⟩,(R u128 Z1617 128),Z2333⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3545,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,Z1274,(R u70 Z1940 70),Z2656⟩,⟨⟨(R Z760 u32 32),(R Z3972 u120 120),(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1450 u61 61) u157 157),Z2170,Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u148 148),(R Z4059 u120 120),(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1653 1),(R Z2378 u126 126)⟩,⟨⟨Z474,Z3633,Z474,Z474⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,Z1827,(R u57 Z2503 57)⟩,⟨⟨(R Z627 u69 69),Z3923,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1334,(R u7 Z1976 7),Z2683⟩,⟨⟨(R u1 Z804 1),Z3992,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2220 u105 105) u123 123),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z4013,Z876,Z876⟩,Z1547,Z2274⟩,⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,(R Z4079 u42 42),Z1000,Z1000⟩,Z1730,Z2401⟩,⟨⟨Z516,Z3749,Z516,Z516⟩,⟨(R u71 Z1155 71),(R Z4143 u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,(R u122 Z2584 122)⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,Z2023,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u122 Z2998 122) u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z4031,Z905,Z905⟩,Z1570,Z2306⟩,⟨⟨(R u1 Z373 1),Z3488,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,(R Z4095 u32 32),Z1045,Z1045⟩,Z1769,Z2425⟩,⟨⟨Z555,Z3895,Z555,Z555⟩,⟨(R u57 Z1220 57),Z4159,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1902 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3960,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1413,(R u57 Z2081 57),Z2766⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3246 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z4047,Z939,Z939⟩,(R u128 Z1626 128),Z2345⟩,⟨⟨Z433,Z3581,Z433,Z433⟩,⟨(R u6 Z1076 6),(R Z4111 u126 126),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u70 Z1947 70),Z2661⟩,⟨⟨Z775,(R Z3976 u126 126),Z775,Z775⟩,Z1456,Z2188,Z2810⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4063,Z978,Z978⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u7 Z1118 7),Z4127,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1831,Z2541⟩,⟨⟨(R u6 Z635 6),Z3927,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),(R Z2694 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3996,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2251,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z4002,Z849,Z849⟩,Z1510,Z2257⟩,⟨⟨(R u7 Z287 7),Z3352,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z4068,Z984,Z984⟩,Z1696,Z2387⟩,⟨⟨Z495,Z3665,Z495,Z495⟩,⟨(R u7 Z1127 7),Z4132,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1839,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),(R Z3932 u120 120),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,(R u71 Z2000 71),Z2704⟩⟩,⟨⟨⟨Z35,(R (R Z2885 u64 64) u184 184),Z35,Z35⟩,⟨Z886,Z4018,Z886,Z886⟩,(R Z1555 u32 32),Z2280⟩,⟨⟨Z315,Z3422,Z315,Z315⟩,⟨Z1022,Z4084,Z1022,Z1022⟩,Z1743,Z2412⟩,⟨⟨Z525,Z3769,Z525,Z525⟩,⟨Z1176,Z4148,Z1176,Z1176⟩,Z1880,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3949,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,Z2035,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z4036,Z919,Z919⟩,Z1576,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3500,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),(R (R Z4100 u32 32) u126 126),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,Z2432⟩,⟨⟨Z564,Z3900,Z564,Z564⟩,⟨(R u57 Z1231 57),(R Z4164 u120 120),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),Z2649⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R u122 Z2157 122),Z2776⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3297 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,(R Z4052 u42 42),Z950,Z950⟩,(R u128 Z1632 128),Z2357⟩,⟨⟨Z454,Z3606,Z454,Z454⟩,⟨(R u70 Z1093 70),(R Z4116 u42 42),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1812,Z2483⟩,⟨⟨Z612,Z3916,Z612,Z612⟩,(R (R Z1295 u58 58) u154 154),Z1958,Z2666⟩,⟨⟨Z787,Z3983,Z787,Z787⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2855 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z4006,Z860,Z860⟩,(R Z1529 u126 126),Z2262⟩,⟨⟨(R u7 Z297 7),Z3375,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z4072,Z992,Z992⟩,(R Z1718 u42 42),Z2392⟩,⟨⟨Z503,Z3690,Z503,Z503⟩,⟨(R u71 Z1142 71),(R Z4136 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),(R Z3936 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1373 u123 123),Z2005,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z4023,Z895,Z895⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,(R Z4088 u126 126),Z1032,Z1032⟩,Z1748,Z2416⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,⟨Z1190,Z4152,Z1190,Z1190⟩,Z1886,Z2626⟩,⟨⟨(R u7 Z700 7),(R Z3953 u32 32),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R Z2060 u120 120),Z2758⟩⟩,⟨⟨⟨Z162,(R (R (R Z3184 u58 58) u64 64) u190 190),Z162,Z162⟩,⟨Z926,Z4040,Z926,Z926⟩,Z1584,Z2329⟩,⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4104,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,Z2437⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,Z1269,(R u6 Z1925 6),Z2653⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1430,(R u122 Z2162 122),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R (R Z3312 u120 120) u126 126) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z4056,Z962,Z962⟩,(R u1 Z1644 1),Z2366⟩,⟨⟨Z468,Z3611,Z468,Z468⟩,⟨(R u70 Z1100 70),(R Z4120 u42 42),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2497 57)⟩,⟨⟨Z619,Z3920,Z619,Z619⟩,Z1322,(R u7 Z1968 7),Z2677⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2214,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z4010,Z872,Z872⟩,Z1534,Z2268⟩,⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z997,Z4076,Z997,Z997⟩,Z1724,Z2396⟩,⟨⟨Z510,Z3742,Z510,Z510⟩,⟨(R u71 Z1150 71),Z4140,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z668 70),Z3941,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1378,Z2017,Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 (R u121 Z2980 121) 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,(R Z4028 u120 120),Z900,Z900⟩,Z1566,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,(R Z4092 u32 32),Z1039,Z1039⟩,Z1760,Z2421⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3854,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1212 u120 120),(R Z4156 u126 126),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),(R Z3957 u42 42),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u57 Z2076 57),Z2762⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨Z933,(R Z4044 u120 120),Z933,Z933⟩,(R u128 Z1620 128),Z2337⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4108,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z586,Z3908,Z586,Z586⟩,Z1277,(R u70 Z1941 70),Z2658⟩,⟨⟨(R Z763 u32 32),Z3973,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1451 u61 61) u157 157),Z2181,Z2807⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u148 148),Z4060,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1655 1),(R Z2379 u126 126)⟩,⟨⟨Z477,Z3635,Z477,Z477⟩,⟨Z1110,Z4124,Z1110,Z1110⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨(R Z628 u69 69),Z3924,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1339,(R u7 Z1977 7),Z2687⟩,⟨⟨(R u1 Z808 1),(R Z3993 u42 42),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R Z2221 u123 123),Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2880 u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z4014,Z878,Z878⟩,Z1549,Z2275⟩,⟨⟨(R u71 Z311 71),Z3388,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4080,Z1001,Z1001⟩,Z1731,Z2404⟩,⟨⟨Z519,Z3752,Z519,Z519⟩,⟨(R u71 Z1156 71),Z4144,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z679 70),Z3945,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,Z2025,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z4032,Z907,Z907⟩,Z1571,Z2311⟩,⟨⟨(R u1 Z376 1),Z3489,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,(R Z4096 u32 32),Z1048,Z1048⟩,Z1772,Z2427⟩,⟨⟨Z556,Z3896,Z556,Z556⟩,⟨(R u57 Z1223 57),(R Z4160 u126 126),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u57 Z2083 57),Z2767⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3247 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z4048,Z942,Z942⟩,Z1627,(R Z2351 u42 42)⟩,⟨⟨(R Z443 u42 42),Z3598,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1077 6),Z4112,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R u128 Z2464 128)⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1949 70),Z2662⟩,⟨⟨Z777,Z3977,Z777,Z777⟩,Z1457,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2811⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,(R Z4064 u32 32),Z979,Z979⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z484,Z3645,Z484,Z484⟩,⟨(R u7 Z1120 7),(R Z4128 u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,Z2542⟩,⟨⟨(R u6 Z638 6),Z3928,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),(R Z2695 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1502 u32 32),Z2252,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2850,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z4003,Z854,Z854⟩,Z1513,Z2258⟩,⟨⟨(R u7 Z292 7),Z3353,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z985,Z4069,Z985,Z985⟩,Z1699,Z2388⟩,⟨⟨Z496,Z3668,Z496,Z496⟩,⟨(R u7 Z1129 7),Z4133,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,(R Z4019 u32 32),Z889,Z889⟩,(R Z1558 u32 32),Z2281⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,Z2413⟩,⟨⟨Z526,Z3816,Z526,Z526⟩,⟨(R Z1184 u32 32),(R Z4149 u120 120),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1881,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3950,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1396 u32 32),Z2038,Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,(R Z4037 u42 42),Z921,Z921⟩,Z1578,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3501,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1056 u69 69),(R Z4101 u32 32),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,Z2433⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,⟨(R u57 Z1232 57),(R Z4165 u126 126),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),Z2650⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R u122 Z2159 122),Z2785⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3300 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4053,Z951,Z951⟩,(R u128 Z1633 128),Z2359⟩,⟨⟨Z459,Z3608,Z459,Z459⟩,⟨(R u70 Z1095 70),(R Z4117 u42 42),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2490 57)⟩,⟨⟨Z613,(R Z3917 u42 42),Z613,Z613⟩,(R u122 Z1308 122),(R u7 Z1962 7),Z2667⟩,⟨⟨Z789,Z3984,Z789,Z789⟩,(R Z1478 u125 125),Z2201,Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2856 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,(R Z4007 u120 120),Z863,Z863⟩,(R Z1530 u126 126),Z2263⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,(R Z4073 u120 120),Z993,Z993⟩,Z1720,Z2393⟩,⟨⟨Z504,Z3696,Z504,Z504⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z661 70),Z3937,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1374 u89 89) u123 123),Z2011,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R u121 Z2974 121) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4024,Z896,Z896⟩,Z1563,(R Z2298 u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4089,Z1034,Z1034⟩,Z1751,Z2418⟩,⟨⟨Z538,Z3823,Z538,Z538⟩,⟨Z1191,Z4153,Z1191,Z1191⟩,Z1889,Z2627⟩,⟨⟨(R u7 Z701 7),(R Z3954 u32 32),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R Z2061 u120 120),Z2759⟩⟩,⟨⟨⟨Z163,Z3211,Z163,Z163⟩,⟨Z928,Z4041,Z928,Z928⟩,Z1585,Z2331⟩,⟨⟨(R u65 Z399 65),Z3521,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4105,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1786,Z2439⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,Z1270,(R u70 Z1935 70),Z2654⟩,⟨⟨Z746,Z3970,Z746,Z746⟩,Z1434,(R u122 Z2163 122),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4057,Z963,Z963⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨(R u70 Z1102 70),(R (R Z4121 u42 42) u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2499 57)⟩,⟨⟨Z622,Z3921,Z622,Z622⟩,Z1328,(R u7 Z1973 7),Z2681⟩,⟨⟨(R u1 Z798 1),(R Z3990 u32 32),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R (R Z2217 u105 105) u123 123),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z4011 u126 126),Z873,Z873⟩,Z1545,Z2269⟩,⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,(R Z4077 u32 32),Z998,Z998⟩,Z1725,Z2398⟩,⟨⟨Z512,Z3743,Z512,Z512⟩,⟨(R u71 Z1152 71),Z4141,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1379,Z2019,Z2730⟩⟩,⟨⟨⟨Z88,(R u122 (R u121 Z2981 121) 122),Z88,Z88⟩,⟨Z902,Z4029,Z902,Z902⟩,Z1567,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z368,Z3472,Z368,Z368⟩,⟨Z1041,(R Z4093 u32 32),Z1041,Z1041⟩,Z1763,Z2422⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3866,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z1213 u120 120),Z4157,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),(R Z3958 u42 42),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u57 Z2078 57),Z2764⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z189,Z189⟩,⟨Z935,Z4045,Z935,Z935⟩,(R u128 Z1622 128),Z2339⟩,⟨⟨Z424,Z3547,Z424,Z424⟩,⟨(R u6 Z1073 6),(R Z4109 u120 120),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1796,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,Z1280,(R u70 Z1944 70),Z2659⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),Z2183,Z2808⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u148 148),(R Z4061 u126 126),(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1656 1),(R Z2380 u126 126)⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4125,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1829,(R u57 Z2506 57)⟩,⟨⟨(R Z630 u69 69),Z3925,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),Z2689⟩,⟨⟨(R Z814 u145 145),(R Z3994 u42 42),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,(R (R Z2222 u105 105) u123 123),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2881 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z4015,Z880,Z880⟩,Z1550,Z2276⟩,⟨⟨(R u71 Z312 71),Z3390,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4081,Z1002,Z1002⟩,Z1733,Z2409⟩,⟨⟨Z521,Z3754,Z521,Z521⟩,⟨Z1158,(R Z4145 u126 126),Z1158,Z1158⟩,(R Z1874 u5 5),(R Z2590 u113 113)⟩,⟨⟨Z682,Z3946,Z682,Z682⟩,Z1389,Z2028,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u122 Z3089 122) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z4033,Z911,Z911⟩,Z1572,Z2317⟩,⟨⟨(R u1 Z377 1),Z3491,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),(R Z4097 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,Z2429⟩,⟨⟨Z557,Z3897,Z557,Z557⟩,⟨(R u57 Z1225 57),Z4161,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,(R Z2086 u42 42),Z2768⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z4049,Z945,Z945⟩,(R u128 Z1628 128),(R Z2354 u42 42)⟩,⟨⟨Z448,Z3599,Z448,Z448⟩,⟨(R u70 Z1086 70),(R Z4113 u42 42),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,(R u128 Z2467 128)⟩,⟨⟨(R Z604 u5 5),(R Z3913 u32 32),(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1950 70),Z2663⟩,⟨⟨Z781,Z3978,Z781,Z781⟩,Z1462,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z4065,Z980,Z980⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨Z487,Z3651,Z487,Z487⟩,⟨(R u7 Z1122 7),Z4129,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1833,Z2545⟩,⟨⟨(R u6 Z641 6),Z3929,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),(R Z2698 u120 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3999,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1505 u32 32),Z2253,Z2845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
