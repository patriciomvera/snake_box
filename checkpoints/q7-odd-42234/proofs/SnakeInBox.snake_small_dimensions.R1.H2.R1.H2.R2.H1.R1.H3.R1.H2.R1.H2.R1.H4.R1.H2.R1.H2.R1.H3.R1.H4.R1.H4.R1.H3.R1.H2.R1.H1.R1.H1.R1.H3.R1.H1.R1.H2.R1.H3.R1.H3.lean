import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2458308 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (lf 100617059360931) (lf 140200551833775) (lf 128108608659625)) (node (node (lf 1695889) (lf 16912523388) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 58829979623499) (lf 69826438324327)) (node (node (lf 2214797335) (lf 98966247473176) (lf 2214797335) (lf 2214797335)) (lf 105015642742935) (lf 981902380739608722) (lf 2072769)) (node (node (lf 12819095703) (lf 128655746220096) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 69825364451359) (lf 3359031))) (node (node (node (lf 873787397950718084) (lf 3539321) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678582280) (lf 12953460897) (lf 16712016041)) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 5167996997) (lf 17114718383)) (node (node (lf 10404224882845128286226) (lf 105564391079976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 991319) (lf 3383707)) (node (node (lf 1335331) (lf 136353804124246) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 6778806339) (lf 3440961))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 11953940561512599404548) (lf 130857723322570)) (node (node (lf 83417800140907063963435012) (lf 17046757502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 6376005711) (lf 1071986469257216176)) (node (node (lf 4093911069) (lf 125356405981236) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 1810525) (lf 3227925)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 13134568224772871192612) (lf 3424597))) (node (node (node (lf 1417349) (lf 12885991488) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 14430101703) (lf 16980484331)) (node (node (lf 84023517438318590189256710) (lf 14362484822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 16040845519) (lf 210015244632158)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 139103053766813) (lf 3424553)) (node (lf 8412490009117514285188) (lf 69823216672799) (lf 131407277777063) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 9371810785588483047582) (lf 16712016103)) (node (node (lf 1433759) (lf 1187975) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 12175256455500821782594) (lf 69826438324271)) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 1531274456545656852) (lf 3187075)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 140202699612319) (lf 3522871))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (lf 97318121824393) (lf 5033746499) (lf 61030211084331)) (node (node (lf 3422773267) (lf 14362402902) (lf 3422773267) (lf 3422773267)) (lf 26941189365801) (lf 7315628109) (lf 140203773485263)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 696345) (lf 3195149)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 6913024035) (lf 3178821))) (node (node (node (lf 11342651529) (lf 1187973) (lf 11342651529) (lf 11342651529)) (lf 102816082649251) (lf 14295867589) (lf 129758144315562)) (node (node (lf 117108257235091) (lf 11275477032) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 6375989319) (lf 206716307046456)) (node (node (lf 6241624093) (lf 138550545711156) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 51133398294605) (lf 3277079)) (node (node (lf 88253503491431971867082756) (lf 139653681234026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 127558718357668) (lf 3424599))) (node (node (node (lf 1679533) (lf 14362386518) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 127008023044291) (lf 130307900350637)) (node (node (lf 100615985504407) (lf 15302008932) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524836) (lf 14027448525) (lf 1720444884026638398)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 1135028616763637916) (lf 3195179)) (node (lf 30239321546787) (lf 106115691405487) (lf 1071984270166769830) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 11806208975238779568160) (lf 1908965)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 7449468967) (lf 129207314784459) (lf 16040943847)) (node (node (lf 828750302635278472) (lf 126454038577176) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772813353) (lf 120960574849172) (lf 3260675)) (node (node (lf 4362346525) (lf 128657088397396) (lf 4362346525) (lf 4362346525)) (lf 33539064504349) (lf 1144036915530023070) (lf 3440955))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (lf 8560081976655523119240) (lf 1614019) (lf 61030076801099)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 15906480331) (lf 1958125)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 52233044189211) (lf 3326221)) (node (node (lf 6644129827) (lf 139652607492186) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 57731139264549) (lf 3227975))) (node (node (node (lf 630801) (lf 11275378728) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 8412670172895966150788) (lf 59930565189709)) (node (node (lf 117110136348821) (lf 12215001142) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286643) (lf 14027448519) (lf 208915598770236)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 6241820749) (lf 3277083)) (node (lf 99517413499043) (lf 35738356211743) (lf 61029942616163) (lf 3391835))) (node (node (node (lf 647185) (lf 15301910628) (lf 647185) (lf 647185)) (lf 12684992683) (lf 14027382921) (lf 15906676941)) (node (node (lf 118209782210711) (lf 15704662122) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163456660) (lf 1794261) (lf 140203706269886)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 6376087631) (lf 3178801)) (node (lf 56628540203047) (lf 106115691372703) (lf 1908841) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 89462576903014139050622984) (lf 12953575613) (lf 15638241449)) (node (node (lf 1187977) (lf 12214919222) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 981897982156300482) (lf 17114718439)) (node (node (lf 50029725442067) (lf 139648178307096) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558553) (lf 14430036119) (lf 3449251)) (node (node (lf 106113677893785) (lf 119861129461846) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 761889) (lf 3309887))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (lf 1400875) (lf 1613893) (lf 13355929156955920744490)) (node (node (lf 29138736029715) (lf 16644104312) (lf 29138736029715) (lf 29138736029715)) (lf 11879686313) (lf 15906611405) (lf 1941737)) (node (node (lf 2214830107) (lf 105565196386356) (lf 2214830107) (lf 2214830107)) (lf 106115288719541) (lf 12765570287955624935450) (lf 3260687)) (node (node (lf 93469629776035) (lf 138553766936676) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 1286289) (lf 12214902838) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 12027664488512300269574) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 12886089792) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286629) (lf 14966972619) (lf 16980484285)) (node (node (lf 12684861589) (lf 126456051843126) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 8389369885) (lf 3227941)) (node (lf 125905692598437) (lf 69823216705591) (lf 13208364209916567371814) (lf 3318163))) (node (node (node (lf 647215) (lf 15704563818) (lf 647215) (lf 647215)) (lf 12684992677) (lf 127556637982856) (lf 139104127590605)) (node (node (lf 7896026205551422750854) (lf 16912621692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437233557518980268054) (lf 1761475) (lf 17114800321)) (node (node (lf 14966595743) (lf 117660629778496) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 8523604047) (lf 3424565)) (node (lf 127004935774371) (lf 105015911309471) (lf 66527500738601) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (lf 127005338427555) (lf 140200551833759) (lf 16712016103)) (node (node (lf 1302663) (lf 17046683653) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 58829174300739) (lf 61030076833871)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168998) (lf 1744981) (lf 2040001)) (node (node (lf 14966579351) (lf 136352327729216) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 122610245099727) (lf 3408183))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 89464347826477860678565896) (lf 7121298999747529801888) (lf 1925227)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 7315497035) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 712729) (lf 3178761)) (node (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 6778806307) (lf 3473729))) (node (node (node (lf 1630343) (lf 57349) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 13758931139) (lf 130857723322538)) (node (node (lf 83418980732527781374738436) (lf 10200743953) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187619) (lf 7449747535) (lf 811059)) (node (node (lf 6241394717) (lf 126455917625396) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 6241869909) (lf 3277077)) (node (node (lf 55528357437477) (lf 139653412798566) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 1679493) (lf 14227767301) (lf 1679493) (lf 1679493)) (lf 7315267629) (lf 15503843527) (lf 15906726093)) (node (node (lf 87421443301523) (lf 14630469649) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 210015244632126)) (node (node (lf 2214846491) (lf 105565599039546) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594024) (lf 139103053717709) (lf 3457321)) (node (lf 8412526040113556504708) (lf 96111964126363120197550110) (lf 131407143297191) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (lf 8486285992611741450374) (lf 9371806279240076607646) (lf 136904835915945)) (node (node (lf 1695903) (lf 10200743943) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 12175328513094859710530) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465886920854) (lf 14832804037) (lf 3195139)) (node (node (lf 2214846489) (lf 119860995244116) (lf 2214846489) (lf 2214846489)) (lf 35738222026805) (lf 140202699579599) (lf 3211577))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 128105521160359) (lf 6644392003) (lf 59930565173323)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 14027432139) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 8120868889) (lf 3244301)) (node (node (lf 3422871587) (lf 128657491050586) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 7181459523) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 10200743941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361715875) (lf 15369609413) (lf 130857655943338)) (node (node (lf 99516339658901) (lf 12080021521) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 7449731143) (lf 16712007864)) (node (node (lf 85837127663781805736280084) (lf 139650057355316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297241) (lf 68725718605909) (lf 3162395)) (node (node (lf 88255274378863047984037892) (lf 138555109113976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 129757741613220) (lf 3473751))) (node (node (node (lf 918828892453732484) (lf 14630469637) (lf 918828892453732484) (lf 918828892453732484)) (lf 90673421238059478307651620) (lf 127008023109831) (lf 139104127639757)) (node (node (lf 118208171548823) (lf 15435874321) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524820) (lf 1712335) (lf 17114718431)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 1135028616360984732) (lf 3260715)) (node (lf 56628003282983) (lf 106115691405471) (lf 127558852591782) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 11806208975238779502624) (lf 15638241449)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 7449600047) (lf 129206509461699) (lf 17114718443)) (node (node (lf 828750302635262088) (lf 128653061865496) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813337) (lf 1761367) (lf 3293443)) (node (node (lf 4362346521) (lf 136353669906516) (lf 4362346521) (lf 4362346521)) (lf 68723570860085) (lf 1144036915261587614) (lf 3522875))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (lf 8560118005452542083208) (lf 13624729795) (lf 61030076801067)) (node (node (lf 1237139) (lf 15704342535) (lf 1237139) (lf 1237139)) (lf 106114751783081) (lf 14027432133) (lf 1958121)) (node (node (lf 981871590655615122) (lf 139649252048936) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 51133398212635) (lf 3162383)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 368669) (lf 12080021509) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 1630279) (lf 59930565189677)) (node (node (lf 7822122132367603810436) (lf 12482723857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339638579221) (lf 14966989007) (lf 208915598639164)) (node (node (lf 14832345243) (lf 117659958689846) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 8389369941) (lf 3391773)) (node (lf 125905692565667) (lf 69823350956087) (lf 61029942616103) (lf 3440987))) (node (node (node (lf 647175) (lf 15435874309) (lf 647175) (lf 647175)) (lf 15906218155) (lf 14027366537) (lf 15906676909)) (node (node (lf 6715326495144419672198) (lf 16643981329) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 1745091) (lf 17114833145)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 8523604059) (lf 3309873)) (node (lf 88858040197222780681601030) (lf 140200686117047) (lf 66527500755045) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 89464347826477860678582308) (lf 12953559225) (lf 2040041)) (node (node (lf 1319057) (lf 12482723847) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 1053955576194228418) (lf 16040911055)) (node (node (lf 50031738724379) (lf 98967321215016) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023607) (lf 122060220711062) (lf 3482023)) (node (node (lf 725166411895472272) (lf 125358687682646) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738221977629) (lf 1585318752055590944) (lf 3350935))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 55531042021443) (lf 13355938164155175485482)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 8707854109071898132676) (lf 1941713)) (node (node (lf 1946378261) (lf 116560312827956) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 1558296054712582170) (lf 3293455)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 13134568226422340206660) (lf 3211601))) (node (node (node (lf 1417361) (lf 12482723845) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 13893165251) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 14227767313) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 16040714443) (lf 16980353213)) (node (node (lf 14832345237) (lf 128655075131446) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 68725718556701) (lf 3309861)) (node (lf 125906229469349) (lf 69823216705583) (lf 13208337187768711561254) (lf 3375457))) (node (node (node (lf 9961593105864873607174) (lf 16643981317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 127557309087880) (lf 139104127590573)) (node (node (lf 1253401) (lf 17046683665) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 1761427) (lf 2089153)) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 8523603999) (lf 3473717)) (node (lf 100617059377319) (lf 140200551866551) (lf 15638257893) (lf 3359083))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (lf 127005875298467) (lf 7084410014100092207262) (lf 1908967)) (node (node (lf 1433735) (lf 17046741118) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 58829979639883) (lf 61030076833839)) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168982) (lf 6241820693) (lf 139654890193088)) (node (node (lf 14966841503) (lf 138551351017536) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 122610245099679) (lf 3424567))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 101716168335525) (lf 1597507) (lf 61030211084387)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 6241755205) (lf 131407411994831)) (node (node (lf 10404369013426501148690) (lf 117659019165736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737953542169) (lf 8120885273) (lf 3227913)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 7181492323) (lf 3522881))) (node (node (node (lf 1122313) (lf 1089543) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 14295802051) (lf 1071986469458493610)) (node (node (lf 86321931657363) (lf 10201735192) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 5302214727) (lf 24831082546)) (node (node (lf 4093878293) (lf 128654940913716) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 8389369947) (lf 3211543)) (node (node (lf 55528894308389) (lf 136355146301546) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 129757943210180) (lf 3359063))) (node (node (node (lf 1417373) (lf 14228168788) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 15503909063) (lf 15906726061)) (node (node (lf 100615582834835) (lf 14630920282) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 1712209) (lf 210015244501054)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433495704) (lf 139103053717661) (lf 3522857)) (node (lf 8412526040113757855876) (lf 96114251522628260181950494) (lf 130857454854342) (lf 3375461)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322021408760414342) (lf 1581121) (lf 15638257833)) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 129206509478091) (lf 69826438291503)) (node (node (lf 720660063086346376) (lf 119856968712216) (lf 720660063086346376) (lf 720660063086346376)) (lf 1515577) (lf 14832803989) (lf 3219847)) (node (node (lf 4362346527) (lf 125358553464916) (lf 4362346527) (lf 4362346527)) (lf 68723839311931) (lf 140202699579551) (lf 3359035))) (node (node (node (lf 1122437) (lf 3441021) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 13356277955) (lf 59930565173291)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 13758980293) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 128654135607336) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 991257) (lf 3260685)) (node (node (lf 6644097059) (lf 136354072559706) (lf 6644097059) (lf 6644097059)) (lf 106115557187741) (lf 7181459491) (lf 3342661))) (node (node (node (lf 237585) (lf 10201636888) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 15369674949) (lf 1941613)) (node (node (lf 117108525703317) (lf 12080783412) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 7449862223) (lf 2072701)) (node (node (lf 10805813403) (lf 102266795671606) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 68725718605901) (lf 3195163)) (node (node (lf 99517145063587) (lf 139654620758136) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 1062977070777794724) (lf 3490135))) (node (node (node (lf 253969) (lf 14630821978) (lf 253969) (lf 253969)) (lf 11879686315) (lf 8486466157489704943750) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 15436226662) (lf 118209782161559) (lf 118209782161559)) (lf 101167217803412) (lf 1712333) (lf 17114718399)) (node (node (lf 6375596059) (lf 126456320278586) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 1826911) (lf 3309867)) (node (lf 56628540153895) (lf 140200686117051) (lf 1071984270166769830) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 11806208975238511067168) (lf 16712016101)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 11879702699) (lf 129207314800843) (lf 16040943823)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 87045020344130017658339344) (lf 138552693194836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 778333) (lf 3277117))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 1630403) (lf 13355938164705535475786)) (node (node (lf 1269907) (lf 15704580202) (lf 1269907) (lf 1269907)) (lf 11879702697) (lf 14832738501) (lf 1958097)) (node (node (lf 981886983818403986) (lf 100067638165556) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279021593) (lf 1558297154291458122) (lf 3211535)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 55531981545509) (lf 3195211))) (node (node (node (lf 630813) (lf 12080685108) (lf 630813) (lf 630813)) (lf 1417261) (lf 56630687883331) (lf 68726792478797)) (node (node (lf 7822230220957683957892) (lf 12483436602) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 10805813397) (lf 119858981978166) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 6241820701) (lf 3211553)) (node (lf 125906229436579) (lf 69823350956079) (lf 61029808365607) (lf 3490139))) (node (node (node (lf 385055) (lf 15436128358) (lf 385055) (lf 385055)) (lf 11879686309) (lf 127557309087940) (lf 16980484301)) (node (node (lf 7895918115861830975622) (lf 16644186232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835947558) (lf 1745043) (lf 2089213)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 6376087583) (lf 3375413)) (node (lf 96218610196643) (lf 140200686117039) (lf 57731273498665) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 89464347790445215167578120) (lf 12953559217) (lf 16712016041)) (node (node (lf 1450129) (lf 12483354682) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 1053962173398212802) (lf 16040911023)) (node (node (lf 50031738740763) (lf 100066832859176) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 712789) (lf 3514795)) (node (node (lf 864779649745649808) (lf 126458199326806) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311925) (lf 6913040483) (lf 3375425))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 55531042086981) (lf 131407546245323)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 7084346957107568115856) (lf 1695823) (lf 1941681)) (node (node (lf 4093878299) (lf 117659824472116) (lf 4093878299) (lf 4093878299)) (lf 101717107974297) (lf 1558297154224209946) (lf 3326223)) (node (node (lf 29139809902627) (lf 128658296356966) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 13134568226422340206628) (lf 3342673))) (node (node (node (lf 1679505) (lf 12483338298) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 14430036163) (lf 13429720636300764741676)) (node (node (lf 47832447049751) (lf 14228267092) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 14966972615) (lf 139104060407996)) (node (node (lf 14832607389) (lf 136351656640566) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 139103053766869) (lf 3227943)) (node (lf 125906229502117) (lf 69823216705567) (lf 13208364209916567142438) (lf 3408225))) (node (node (node (lf 1302673) (lf 16644087928) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 127557309071496) (lf 9298226494919463764140)) (node (node (lf 18143619768341) (lf 17046839422) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579116744491030) (lf 1794243) (lf 2072825)) (node (node (lf 12819095707) (lf 125357211287616) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 69825364451415) (lf 3506485)) (node (lf 127005338443943) (lf 140200551866543) (lf 136904835916005) (lf 3391851))))) (node (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (lf 127005875364007) (lf 9371810785588751483038) (lf 15638257833)) (node (node (lf 1695879) (lf 139271) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 58829979607107) (lf 69826438324303)) (node (node (lf 101715094462601) (lf 105563317338136) (lf 101715094462601) (lf 101715094462601)) (lf 101167352037526) (lf 5704818709) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 139650862661696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 140202699612367) (lf 3506487))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (lf 101716705222823) (lf 5033730115) (lf 61030211084363)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 7315497029) (lf 131407411994799)) (node (node (lf 102815008792731) (lf 119858042454056) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 991317) (lf 3178765)) (node (node (lf 6644080675) (lf 125358956118106) (lf 6644080675) (lf 6644080675)) (lf 95507501207548606221221916) (lf 6913024067) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 1089553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167038635) (lf 15369543875) (lf 1071986469458493610)) (node (node (lf 99516071190675) (lf 11274616849) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 7449731147) (lf 2039929)) (node (node (lf 6241361941) (lf 136351522422836) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 6241869853) (lf 3227927)) (node (node (lf 55528894341157) (lf 138554169589866) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 129757943210148) (lf 3408215))) (node (node (node (lf 1679517) (lf 14362001413) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 127007486173379) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 15301640209) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 1513254010252525584) (lf 1720444884026638398)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 9150449853405299277976) (lf 995415378645057692) (lf 3162411)) (node (lf 1368103) (lf 106115691405495) (lf 130857454854310) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 8486322024707362447494) (lf 11806208975238779568176) (lf 16712016101)) (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 129206375243971) (lf 13503516619794991923246)) (node (node (lf 828746454143238280) (lf 125354526933016) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558581) (lf 121510330671253) (lf 3227907)) (node (node (lf 2214830105) (lf 126458065109076) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 1004422578034032798) (lf 3391803))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (lf 8560118009301034123428) (lf 13624713411) (lf 59930564976683)) (node (node (lf 1220755) (lf 15301640199) (lf 1220755) (lf 1220755)) (lf 11215841098488869093392) (lf 14832738507) (lf 140203773452463)) (node (node (lf 120409073901723) (lf 136350717116456) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 1794139) (lf 3293453)) (node (node (lf 3422904355) (lf 138553095848026) (lf 3422904355) (lf 3422904355)) (lf 139101174472891) (lf 1876069) (lf 3211591))) (node (node (node (lf 368657) (lf 11274616837) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 125908377247941) (lf 68726792478821)) (node (node (lf 117110136316053) (lf 12214255633) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 14027448523) (lf 208915598770268)) (node (node (lf 10537361557) (lf 105565330604086) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 68725718605853) (lf 3244315)) (node (node (lf 125905424130211) (lf 139654889193596) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 1892455) (lf 3359067))) (node (node (node (lf 385041) (lf 15301640197) (lf 385041) (lf 385041)) (lf 11611234469) (lf 13356277897) (lf 16980484325)) (node (node (lf 118209782145171) (lf 15704342545) (lf 118209782145171) (lf 118209782145171)) (lf 103366241058964) (lf 1761493) (lf 17114587327)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 6376087639) (lf 3522861)) (node (lf 56628540137507) (lf 106115691372719) (lf 130857387475110) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 57727649128485) (lf 11806208974138999439392) (lf 136904835899561)) (node (node (lf 663569) (lf 12214255623) (lf 663569) (lf 663569)) (lf 11879702695) (lf 129207314768067) (lf 16040943791)) (node (node (lf 50029859676187) (lf 138548666662936) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558569) (lf 14967038103) (lf 3350935)) (node (node (lf 106113677910169) (lf 139652204838996) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 778273) (lf 3277119))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 1663171) (lf 13355938164705535475754)) (node (node (lf 1220629) (lf 16643981319) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 15906480325) (lf 1958065)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 94300641436780481776779288) (lf 1558297154291458074) (lf 3244303)) (node (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 59930430971973) (lf 3342667))) (node (node (node (lf 9887797121271134814212) (lf 12214255621) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703019) (lf 56630687948871) (lf 68726792478765)) (node (node (lf 1237015) (lf 12885426193) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 13893198023) (lf 16980484317)) (node (node (lf 14832378013) (lf 125356540198966) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 8389369933) (lf 3277089)) (node (lf 99517413531813) (lf 69823350956063) (lf 13208364209916567371846) (lf 3539291))) (node (node (node (lf 647199) (lf 15704342533) (lf 647199) (lf 647199)) (lf 12685025453) (lf 1044949476048404616) (lf 16980484269)) (node (node (lf 7896026202252887867526) (lf 16912449553) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437260579666835947542) (lf 1794263) (lf 2089209)) (node (node (lf 12819112095) (lf 116561118134336) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 8523604055) (lf 3391797)) (node (lf 100616656707747) (lf 105015911309487) (lf 66527500754985) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (lf 89464347826474012186542088) (lf 12953559201) (lf 1908905)) (node (node (lf 1712273) (lf 12885426183) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 5436448843) (lf 17114718415)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 8120885333) (lf 3547567)) (node (node (lf 864779649611399312) (lf 128657222615126) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723839311917) (lf 7181475939) (lf 3408193))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 11953868503918561476612) (lf 130307900137643)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 5436465227) (lf 1908913)) (node (node (lf 6241361947) (lf 119858847760436) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 999920078253801626) (lf 3178773)) (node (node (lf 55528894275619) (lf 136354877866086) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 13134550210374361710628) (lf 3375445))) (node (node (node (lf 1286277) (lf 12885426181) (lf 1286277) (lf 1286277)) (lf 3288703013) (lf 15503777987) (lf 15906726117)) (node (node (lf 84022336846697872777953286) (lf 14362001425) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363446580124630417428) (lf 16040714439) (lf 2089087)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 139103053766861) (lf 3408169)) (node (lf 6641602578041397330052) (lf 69823216672815) (lf 13208364209366475784230) (lf 3440993))) (node (node (node (lf 1433745) (lf 16912449541) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 1663051) (lf 1957999)) (node (node (lf 1677910037) (lf 92369177608216) (lf 1677910037) (lf 1677910037)) (lf 101717107859607) (lf 1794195) (lf 16980582593)) (node (node (lf 14966579355) (lf 126456722931776) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 69825364451407) (lf 3522869)) (node (lf 127005875314855) (lf 140200551866527) (lf 15638257893) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p2458308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8dc11a81bb03ce06cc010821108ba0a6c151847908f610e455e86bb0b7e19143f28991106e1a043f785d8833705cc0a6819a96c32d844c9834114fd2d861a08a730d8e27440768b5f8a5a24225aec44b0b892a0e1c3838102a22812339c67315052d6e0ff83028fe720743f985d896b30b1c1ec837096af0f344a74b55840a0c2a5a9c4630bd52d463f9881d10761b8a5a7c3f91431284e50982da969b15942b1806a9697106c20c8302969317cc3648a2b0bb52d1e1f880e906092d162e285c70066073c4f44b43862e0b1c1e582f4901b20343624b41839e171a532c04114c92cf616082bf1299126e0e28b3d15fd10de29f8437093526f62ce859f13792cfe535821e8e67208c3994b3d8fd60b6a06fc07b01be1ce4402874896770b0416d4b2b8c362caa59cc64f0d9d2cde32686ce8f8320743e04b358a3a23723f4c81d0fd10d861b086ca9667183c3654b31964623a2597c5a50d022bba3c4c7a70f112cb61ac84229657027c04c8889010211ec23e844508d9290652086e096432c843724b2995d21b82593c6090d952c963b18a4f949e1b22591c615146d2c8652086c8962313bc5884b1f8c2229e258ec1db0c02172258dc3cd0dc5140600d801f0a012c662cf85bc8e6f1cdc03d4b178bf617123f0c7e30fc12c5627788e09437286c31b4b138a4e23722b4c4f10ad12c4629088e0961f0e243694b0d87261b4a585c52111e928de04f8099146d2b2e2ce8aca96131b4c0e288330f860b6a583ca990da52c1654c86e08e131c243644b0381360264076834b02212c0615f82da86cb045429b436386c6033c1b24aff838a28a257ec52711e92bee4768af9813e026457bc4650c1211ea57ac35715e714a44624af1817a0b7a577c1ed0bb12bb61e98a9105ea2bae41d8785903a1e12574c83b15cf20743f94ae5838a0b8a571c3890db92b8610285ee95bf08142f54add879a292256dc8410f4b104438fc71f0f492b6634085d695af15dc3704ad5858e0bda4f6c9ed0fd12b4e19f82e895a31a042ec4acf8cfe1762566c64f0da12b2e0f685da8e1720943854a01940201ea564c2bf05ed2b1e31d863709461222562c681153927be1c5841090370c9c160838b05b51c9e39380568e1327bc40d47078e121c1a561c39d0da5201e05e82dc8d1f01ec347873b0fb2201a560c23b047e14dc29a811b023e121c24089fe957f1fac2de47b390461eca55ec42f095a114217fc1b305fe0bb255dc59d0b3e26fc34889c49573080c2f54ab78d3a080c2f34ab586820c0a553c46b154d2ace25a8450941315cc4d645618ac22822405c8270e431c8440586c495630efc1754aaf88c61792510c69d14412ab630285e6951f079c10f477f8efe2a3c3644aab83ea08ca554c1f7060d2a9e34d85e4954b08141834aa38d32179a550c3d914d92a7e43b864f10dd2a761e986e295371b3c54cc835104d2a5e1868a958c361b2a549c57715230f4c37247c9903a1f223e2c8370f8928f61ab86ca8f2f21cc51e886e87c701ec1f18739100a1e5a261c1db0c26171a260c4c109852a3e38f88208e7b0ea4174471780f61c5c39e4a8d87260dc2545c56f0a6d2a2634586e0950f0afc16f4a85867e1b2a541c67100d51d9638f87648ec320743b04a81869229fe31086ca94fb06cc4f44a7b94ee1b4a51ec02b005228f253cc44d0b8919de33a8676948f0fcc5234a7793da1de253ac59d0bb529ce1f3830494e307fc2f34a6f87f60e0a536c5770dc929ae3f3875e94d311942f24a678dc220d43ed4a658542023a531ca610f3d130e26186e094c320ac3bb47e790561f9a33bc67700d5297e1ad86ca94bb1a042ef4a5b8f0220dc3ce47198e32206a3a5c8230e9529663108a4494af1b9426686e28e9b20943a64a55876a0e0a3b1c38d0da51c6e38d876294a71b143ba8837101519ee33d806a94a31b4c527c819105320ac4144a4d906a1dd2525c1b308320ba2524c5730dc9291e19c8304947728ec3b147c38e3e1dfa38ec71d0f8529161aa86ca8fd71fac3bd4a438dc6290640b8835906e20d2515ca2b102d28fe2a286d2947b16742df4a3b9012207a3aec8150eb91e36390878c947300a401382de946f113423e4a3588ca17aa3d8c8150f6128ce2a085349427284c3bb4a3188ca18242f54a2f8ea21dae402876a945b0b041c982da945720dc3f74a298b3a16f207ec2bf106a20ec39087190eea1e743c282dd082203f417b4a2785060902512c5c90b8e12dc339806a9433137c50c4a23849e192a510c69b011d287e348864a943b167c32786349437209c3fdc8370ff52866152808e942f167c31d4a1589ee2742509c82b10311fd640487f494230ffc2c686f0941f02dc16f47eb8e361faa506c0d905ed282e0f682f49413157c0354a07877219aa502c6430c9609f4258806a9407079c0dd81b894031cd4386c0570e1a1ca2383c707001927fe00680570e0e208c39349fd89ee27ee27889d093f3205c336c8370f0119ae336866b00d527de1ec86e293eb0e7436849f3801a01ec38588250e6927c639a807a93df1b3c4f6c719105927ae1a3811093d313e427d802093cf07e42f549e58be2278e22685c893c3073417649df864e253a4eec94f13b70cc448e49d993ae253c193893493af0c5418d893893ab14844cd49d193a2274e2938521131127464c9851d1341) (q (ReplayFast.packedGroup 6 0xe2c4124b9f973e15cc2bb8998973f26942b789b0973b0b1c17a4b9b8a8a26b25ccc58b0b1a00625cbc4d309ba11ea541c24f15052e5636489d50bf22e4e2908924972303441de82ea971f256c3278956971b05fc0994b8b8a8a26c25c4c9bb0bf224ca5bdc67300d62dce22785ca96db0a7c15181b896af093c5c08642969f2e043204b498c0a17925a3c1930b352b462d28ad091832bfc4604b45879a0f644a74aff8dca22e45ab48bd917a2b2e4e4864f137522f64e488bd137528a64de864f0b7523064b18a91129922f62cf85ba91730f6437248b5937624cc4e18acb12c122b6018802f05d922a60c180f49113225444448a5914a247418c88fe914b0cbc18b8902914314b4487489d8a8a269a44cc545133103be0778304912b1484296890a91231484010488d8a8a1e6a444c9a10a462452440c93d0a42251a43cc043008217ba436c59d0f99077e0da81de909324041a58934906f0714516482b85da0bac13c81e0904b0b0419181c505b5208e1e58317081d09ce32082730c9520760c9832f082d077e13781de8387070c514449b8bea126a010c86900412056432881c9027218440a481190b2204a407c8811021203643e880e900b221440647e390f220123ecc8550fc51f5642687d88fa321443ea47cf90ba1f423cdc86d0f9d023e424879a807b00b401e404b805a012a012c091006a009200cc019011d005e00b808e802b005404740219152008240ec8a5004120564508020902722640104811917a0082407c8b9004120364608020900b22d401047e3912a00823ecc88d00411f5644880208fa3227401047cf915a00823cdc8890041021604280208107020c010404380860082020c041004100f601e8020810f021c010403f807e008202bc79b00ad00363cd800c80f71f6403d47138fb21c4a396c8050e591c5640287148e232014388470f902a1c3a3acc8150eb11d1e40a87468e8320543a04725902a1c923dac8250f691da641287688ecf208c3b34731903a1cc23e6c82b1019052e415814a8f4f20ac3e8478f90561e3a3c9c8370f9d09ae3d3826a8edf1e9c3c947538fc61f5239dc7e30f991b1640986c48e7320443624731901e1b12135c76f04d5052e3a9814a80f71cec03d472d8e7201ea02bc73100ad1cae39580568e2b1cb402b400d8e2a0032389c71300191c46388800c8e1f1c3c00640fd862603f2559c59d169129762d28a5c94bf010c5a74a2786be2d92273c343168d11662fa8afe81c300dc07042b1812a0ac2157c095055d065604981948187009c06141c9805207220e5c029039507ce01c81f2888300ec22c443f80561102023c02b087d00960128046812f025c27340c1804e0302510c3510e7928660198ab288db010c23640d3805e034a06ac02f01a90af604e82bc809700f4025419f8136067a12bc257144d20260218a1881e700fc07940f5807e03d207bc03f01ed083e020820e8413010410440f9807e03e20f2c03103c9067604d819c841b0104106421180820842105c04104151146019845083c700c40f141e1806207820efc03103bd20060c9832508211fbe0ae856b0c8b01a41e3446b88d617ba239c5eb03ce0bd457586e2829b053438188a511ba0fa41f5808f1326187c27589d10a5a1184484804908f510764c584f71311066e4048800829b11cc0a6841b083a297c4c988a510ca27443f78b5e829b297c4c98b6d11ba2294239814d14420aec2118197033517a6024811288e719143818993131e17cc4c689d1029a1ac42f888a51689053615d8a5f132619142f888dd10ca05341d683ab00d617a4239477985b61cd640e87788bd313b436084b70e6a2742239c5f111ba21944c785f309da263433986c0829b297c4c984730c8a17c445288dd10ca2db41c0838308462dcc2f4814d03fa07e43608b8116fd1ff62be898a88e7297c4c98b6d0c8a263c2f9898d084617c446e88650ffa1b0427684728ffb2374432867303322d7a2e6c82b0ff911ce21186c108e607640358199033511ce11b84730b991cd623284748e532df4343807b0e6a20943948b7b0cae195402b4b73846a01240cd45e985762dcc0fe85e908e208d25b9c5e70bca2d9c231845f16e52e1e22585cc970b17c43654a5f8c8a17c452f4b8382fe0e0a5c0c6630cca01aa399c73300f52dfe139825296fb15641d286d296f71b4436783a50746155c02b4b7985260a4417a4b7787c22dd62bd86e496e7023c5b983828e5f015c3ec872e96e704b40104b718a8a262a385c70b00191eae40a87aa96df29a44c746458c8a0d6c4c98b6d86b22d7a5b5c24d07012da61c48380821701240854b67836e0e025b2c04902212d8e2a286ce93d3186436546458c8a144c4e889e90d952d8631089d0957b1c0c4e84a7d8cfe1bc24f4c6210c8a144c4e84645914a21944c48645131e119430689e713d1283e30686ca8fdf1834024823714fa08d2322c64514fe2d7c4c947818d021b823bbc24f0701066e1c1819b08451916322804902222d842e788a50842107c30f8235046e06cc108829b0701191632286190d96264c5b0895101ae2d7c3f7893b0c3201243658993062a1b2415f8819102e20ac41b87770f020be40f38235046610840dd8a0f02251fbe0ed873c8c8b29fc4c98b5f131a1bec4cb8b610b3a173c4c488a510ca012407382bb0c3e) (ReplayFast.packedGroup 6 0x25da1c7c2c10a0613c425f88bb10fe26bc2b985ab130a0f341c583230dca20ec41c88410e6a1e3c38f8b3b05ba0e3c1b783711002103c0de811b023e0aac13545ab8e0601e225fc6fd00f109ae061873f0ece1c1c2d58242842f0f34372419589de148c4bc407980f21b34382840d042e24bc1358329097e264c5f289ad032a282225fc21700f223cc45b887b05822fe427889ad1736282458683dd07b6209c3c988350dc21c8429a8ba50c6226dc4e28391889a1844154c65f0b8909ae497826b0552264c5f2888684d723cc45b887b125e0b0413589ad173615cc5048b0d105a209c39a8793106a28b437081bd0e4214d429b842b098e047c3858c12842f085c1958c17042e0cac5ff4217981601e429382170552282450a898a855327f45b74217842e01e2135c50313f5085e28189fb18121514586882d0e6a1c6451681bb172901e660c8079055224bc4e5821700f23064154899311e622dc43d89cb125e20fc3f088390f4e20ec39a82c107222f4c61089ad0a8614a43e685350a6e11fc08f811d04d612fc4e289b70cce192432081df0d66171a5e9c07914290aa61548bcd8a4e2652154c83b0e32305c19585270552274203cc079179a2fe23b5c4f1135d01e660c84f1179a24bc4e589ad186630f44df8079042f0c8c620407991e622dc4e5850310821c7c41c878f10762b9c39a82c1071e1c044c183cd07162f845e9837106de103c59d82dd00f2046c08f81bd042e08540618ad10ed530f6497883b0e6a1c044c1838b0646293459d89b7037630de2fd866f0b8d309e4e2859f136d20061e6838b10012f3661e8bff183220ec38c88410e3e1cd419586c90a4213bc1958c37184e0e2c5e6489589de2252618c3231781306661886e5079a30644e58c418e02260a61fc7a70a7930ce27780fb1111306660c8c33187b13bc61dc521134530ce61886e51866306261cc47f0c8130de3808978986b148446f4c338a42309a618cc29183130be27789a2985b17dc0f686c913f22e72615c4f1124d309e1e68c26985313c42778b9e984f1c04612c4ef12f1308e2ff8a68983328546108c19184a22e44a889090dca0f344bb83430792308a612c6e5079a0f2445c852712ba24544c1834318472f2c4e84c218ae6262c29389ac983f199c36e4c1d89521c3260dc52712a13066294852d1325298e1608a62982f149c4914c15872a1b4412e836e98270f741ed89f08387196c0e14bbf858e2efa608c3cd1819303e2778880974b20b441387930a6e14d408f836d098e2e943984c0d871a2dc60c984108f6f233400a8019002e1f623abc5211349127e2a98b70832b0f6c1ee82c1135a2e6c45b88f30ae62c34416882710621cc43c988350fc214d429b86e1098e18c4215811b0e2e1cb43db87570916065424f859a9817149c5ff89228a63206440b878f106a0dc429886e493cb27943644b958d9217c427789e3172930264d68521180f13bc4cc4a098a8a15cc5868a990dc9221e2a98b0d104e20d42938a090dc9003624587b700ae221c0064b6f980e262c4c985450ae62c3441688270e3220d436486e113a217c42fb867f16dd301e1ed83dd05820e4c2a98b0d0a4e20b441389ad10f622dc47987350f2620d42b98b3b05ba1b8429a8731037a02ec263842b13e530162ce85f50b7d300e00b87d09803005c40646338c661cc25dacbb501852ff62bb8bfc97ff14845fec4ef12492fee34089be97f315dc27789a097ef18b41214bf381da043a4fdc9fb17e52fd629088b693f7144c4fd4bf389ee13c44c44053858220b441387350e621e341b8836f036218cc12180530382048c05d82e097e318cc1214bef8c0a29a25f6c5a30b421c2a5f5c1b704a12fa627b89a294c70e2c5314be7930e0f2c4b04be58a062852111c091012a088a3a3c2f716f21d1c0704b0391a2231458188e0945f048c517824297c7167c4cf4a63817a200453182dc97c30e2c0c6841097bf036447f439185820e445eec0bf05b92f6e00c801500812f6632f8bd78bf6171a5e9c2c1079a0e2c5e9477f838a17e43bf8b3a97ab07142e14bc190821c7c41c878f10761cd416083cd07162f025e9c2dd06e2103c4008411014a04e415580c30e821cda5e4c4650c0a1d5634885e48aa315542a8870c871f0b045e442a98d9217c42fc85f7131a263c232866f0bd617142e38447036613ec40a426b885620e43d38841158216b424084850c561c2c383872713e20e3c0e082a904d512fe2158a4d0b3e168c385800d0eaa1edc0ca859b093e12fc2454bd1861a0d2c17b891c96430f341988b20979f08545ce476b84861dac3a1482391d622c4500481d903a208c48c834b12c116ae2d587cc948329043644bcd9036085c2074bcb81da0c125e4c38f03820b6a5e3c48b0f661c9a5e2c71f10812f0e30785c697830b741b88801082204e405281630246030c3a0874e977f0f6417b4bbd8b4a1a043e688390dc12eee2fe85e497730f741ed8a00972b0cac5ca4bb7823e27fa5dac7410e5523964728019002a005c3cd4bb3887e00343d64bb18f261fec5608636975f1c3c3a747478e8e1cda5d6c8b917571f3441c4ba98f9a16744ce4ba7927e15bc49e4ba58b422e92526c3cd104a29343724ba58b4627ca5d1cba306620c9c48d4ba392420cac49c4ba197420c7c19589349743246c18a891c904b))) (q (ReplayFast.packedGroup 6 0x3c00980110a4600842778c6080c7017c0318569182500ce019870310f91f6628e88688c57200436840338fb200bc018803310aa0ea417740338fb2216437d8885002600440078c650fa218ac01988708fc71a1c3994033806600c43f188750bfe17223f1c315108e1b2440f87f50066004c008800f006207b456887e30cbe172a423c033006217c42e4462b98ee07142fc8315057e211c01186c91032205c3f3882914c220d43368c4305b60e945ea87270c560f861f082f702df05bc3724bd58cb22f54252c4a50d9d18ae18a81c5057e17e4364881914c20b6c1d282df06d21d2c63d862b014a0482315c3150d9220644148c4300460afc53082db074a211c36780130022003c29388150c5613c43cd4c7b862a071415f85f90d9220645308c7d05bd22360098011001e31ec4464c658a5a213430f8c6498ef004c008800f0e02203a639c5730dca14dc1e4811507051f6642c86fb10ba31dc63f8c81109a004c008800f101a203c29387d898cb0d6463247d98022003c0098c730fb20c5444283d9058e00bc016881500a60d6464182f701ae043a641c8850f0a20ec61488b89903004c008800f0a5a203263fc00f0022004c63b86ff101d31f60098011001e15042828c13102931de37d888510ba21641ec80130022003c63b87d914121e6c63d8b0d104e20d453684f7004131ee0098011001e154c278881498f314b43ea4795961e0e0a1d3c7150f2a0e9a63bc02f00620bb420d82ee98eb1b24390881698e700bc01883bf05dd31c61ee8b74820304042084c6f83fa0acc1534c6d83f60fbc1844c6b87be2de43714c69849a190a080c18901ae00bc0168101021a2132633c3d305e931960168031057608da631c5eb0d3a08222d0c5a10b461c1a630c52910c92fce017802d17e5317e1ab884c82eb044c08781750339317605f8c5b887a10ec4ff4c5982f2067258cc1c71631315e1ab8c55819e0baa22bc06700ca19f221ac43509a211b222ac45508ae27ca629c3c1078601aa362c7890d8910b6216846c98a30e0c138838685130a240d48240989f076c2e34c4d873a0c8c0e28c4b8fd21cd42de8c498d860b6a623c3fb07012f1e25080468c571e9c3e685370a7610ac315857f09462f1a622c5a305861cc2621c3a30cb61b42620c5a305861f3261ec33f060503ce0bd80f2986713240b889f0986317e43644c2b802e006401f4c218afe2a223bfc32b0efd306634885e6982700bc01985109823113c58b4c0f8a3e248a0d3c1a70395302e41387930a692ffe28f88a28edf1dbc4194bfd8b3e1cc25fbc1c5043d19ee33c867a97cb088c0e288e697a7167c3904bd18b4a1f3241bc32b0646260a12cc25912962f4c41b8bd10e0624e41e68be50dc92fa61978c1097cb1c0c49c883910521d8c2a2893f0aa613c449d43978ab20e5c3694be18442087c12f82b097a709644a486fd106d2f462b98577127e13dc49e4ae38a822b8a5e7c5fd0b8d2f0628e893c906f09644a388371583149c49d49e583da2e7241bc259181d20761e68b708f8717fc53c425980a624cc12c89e5139a1f0c19188078e06261a3e1c933100e26ec3e18836900f201c3e1c7c310662c345c5855309e2265a403c93313ca27341c982c1145a2b044cb8553100e2c3448c882d10661e1438f8b3306ba0d2c40e8986958328b40dd893313ca29344e6481d92c220741e58bce85571c340c682ab13e1298e3f0859a949b18544f149e587260cac3bf85271376265c5268b0d105a1cd438c8a2d03762792526c527132e13c45c5425980a6273c37e8258903b24cc40e8b3284b3014c4e68259083b149c4cb41b183622732146c4ef134909ae05180e084b3014c4e68053036313bc3ab419583622fda03cc73505b9014e03c825900a60a344918553161a209c41a8195141229b4135428d80a609641468a0918550a360298079032b0f34381892080a709641c98079058206545268a090e060a342a98b0d104e1e3441a83710dca29b452b86e302da014a146ca0912ee0c8c5e08a6d0839014e5608a630582209c3c6836f051a01ec396876d0ea2014a576ca77161929361c982c1079a1c0c4bb8b450aa62c344168735149a201e1948806958322ac27b88a694c7238c27b88de900329dc16e45ab8a52236a0cac25900f216ac6148503032a20041e68b45149b241c427c34b152906562818195100328243728c3109e225ea0cac3cd03291d1627788de871f1514586425980f20e3c498825912461d142b9857704d709ac49347458dfe24841c583cd111e213c46382c10dca20ec41c88410f0a1e3c3d3871f06e20dbc400823911fe29344938543023e04743988535158206c423f842b125a1c2c3a286490cce24a42ce851d125603845e88b26949b1474135c4f712490556087811102aa067212cc38f17fa140c1c7807912621bfc49083cd111e213c16086e5107620e442087350e3e200447f84f1124e0964526891c84b30b041c583cd0f1e0dc408f811b06de0c3c5768b3b05ba0a240d4825904d529361a58b27166624ac4368928871f01e41c786fd132a1c0c4c28a4d0ae615dc5f489ae949b0c8c1e68a63122e0e2c52686e5137220ec420860f0e6a1e1438f8b3b081e08545ce8ba592be2e561a586ca96df0d7459349fb8a3a268a443c60914d121fe1a58b268ecf14744bc44bf8a52) (q (ReplayFast.packedGroup 6 0x151454d8c8884630f4c118882d13e9322e04e8099046e06cc11a4a9d846e08d40d981e288d31484506867f0d8e103436f88e108d223b434088f10c3e2a72644c57315212a7604f809d0d82198438244698c0e179c2f281f908d213ec0474a0d91a2027c04c8a0d11ea0c6c54e883b0e321b242f885f30a4223b423d846511c12a7654e88d0962b13dc4704a0d91a20f4c371861d11a20f4c41d8231148a2332118c78504622834578cb1511b9283604e8099061e0afc4468a0d03ce23141af823484631e1439a809d01320c3c15f888d03ce08c411a81bb06be2bc44624c878a52237263fc143082131ee2ad86d280b3026c04c80590226044405580d498f30d5c5934c7786360bea62fc1b7070d31661a08b5a98a707541774c498d1a1b8a615c38d0da12fce1cf840e97bb098c207422b861608ac1824bdb8c9e16f2589c7bb012d28de51b8b12820304042084baf97561f3a5c0c113022202ac07c4b7b8b7e1b0c16f442d88f610b423e4b71876a0e024b7c94d12ea2cbc4b74b57860e068c1824b4f849e1922541c2ed05d205645414b4d85d22c3e1d883b300d52bb617682e90b8e17240ac84b7150709f40354a318c162912512c35506ae012a509c537140f1d4c41f4a058972057403549e58fd21cd462485be915b181c0fe85e69023234400b801500322042143c6e314ae059c14389f09007179c2f2845f040a010a32ec05710061972454c5b3189102ce05988a88fab231400b8019002a1f52446c2bf061e0bd2442c303060e060407a443588fa10d423c487d90f20bd417b81ed01b2244243cc99d13ca259a007c00f18a521d60078c2a8cf7003c33d4871801e2f6a434c00f16f521960078b5690c3003c5414085801e021242ec00f169d020e0078082807f003c01f4087801e021a020c00f0081010e007804290b3003c43c4855801e2d32339c00f0ce521460078b808cef003c33b4561801e1582426c00f144901ae007806a908f003c502466b801e19aa422c00f140d1b5625684988ad309bc1284063862a0afc50986c8805b0e7436a402386820f9c5ad4013837e0b0c16f401186820c22007c0130022003c0168c85005a008c0098011001e14a428e884d00420d2c2b4402d8026004400788150026004400784ef112221a4031802d10f9203e5768a2c80c7004c008800f1122018c43e402d8046148c426834b00591f663538c688fa305ec09943998c0e29c20e3c46508f105d637e880e80bf0e640e382e2805f1a04371402d80be00bc01681748f9f15f437240638dfe018a2b4cbf30045059e0b281670dc914ae35986f083570d0c0768a7283470a8410541738da20406414879e814706ac0d182da80670b2c3e64031814627fa011c00f0022004c011885510b2040416387cf0fa2203c0b9803310c200bc0188569110a0f4c17682ef111a0e24369882d10661c6438f852b082221f40c98c5e8ad3003c00880130046215442c8101058e1f3c3e8880f111a15a23e8c02f00621e6e1da82ee8ad305cc2b4802310aa00bc01886d307120bba080c02310aa00cc4308859005e004c008800f006204041e587cf05de0ed4407888d161e2164019886102020f4c44281730ad320b438c852b0dee21f2080c10102e7008c42a830d1159040601188550066218401780130022003c01881010f0a1e243d0882102e614ae01780310046215417680130022003c364879b10a20d4c63c410190b2004c008800f05ee04043d087190ad220340118855005e004c008800f00620bb4295884d06a61f44364879b8bf2211c438452b90b2004c008800f01b214ac63d80208ad3216417a81e705ee008c42a802f00260044007803105da0d541ab87d10faa07b406c88751462008212fc54b0da505ce43e82ed05de0d5c1c48b710fa9040642c82f7004621540198861005e00c417783890201008e019886110b21e6c44283d304be008c420871f02e5008e42c802310d200cc430879b1526221212fc02310d21e6c442803310c221643c2883b152505ce42c8569109a0afc0198861061e017c017802d05ee035c0b9810c833b0e6416d825f081d05ce0c4819d02ee05cc422479b801e004c008879b102a008c43487d90a4220323ecc6f300c51e6e01187d880c3154c5864023806615a44268c7f01d60224430885900be00bc01680130022003c086818918b205dc0b98023110a1bc43cd89ef00c21f3a3cdcc7f0ad22134075802d005e04340bb805f0066316401188850de213bc432800f0026004427b879b0a8605cc044879f1052018442e8b0d101e1bcc642406180c200441c3869304a52116019886110b20c3c0098011001e10444f7838918ed008e0198569109a31fc07584ef10ca003c0098011005a00bc08684f70f36150c0c4816110b20afc430830f108a008c1e98573152220ec41c88410e6a1e1439887a70e3e2f7417b82f5035a14d429b89ef0856029c5d7812098ff003c00880130066218442c8c7f110a0f4c02f819d0ad2213415f830f005e00b408680d705ee1e1441d86e50ae613dc3cd4c858a4e2032641c24d070d320626485d698ff004c008800f0dee203463ec52718f713bc40a4c7787061f3a632c2a5081131861ce83d3057e0c3c41d88410e6a1e1438f82db05ea085610a8c13873a103a5eec39b17b927be18783cb13dd2f562d886c88ad3) (ReplayFast.packedGroup 6 0xcc44bc4cd7861a0c6c190897912160ea462a468f8dc6295c3474bdd84d22f720f4c317059207a46334cd5826601ac0be83b7048a0e02669ccd3125217dc4d94cd38be617e44954a05937217e4498405980b22812512c05914492d3602c8b4c95db0164576400f80b2003a33dc0590cf521a602c886890cb0164432486180b2218242ec05910b9005e02c8016802b016400a401980b2006242ac05910a919ce02c867294bf016452f485180b2214233bc0590ced158602c8560909b0164426404b80b2012a404c059101101ae02c806a908f0164423466b80b219aa422c059108933463028b528bdb016403e80150032005c02185ec999f16742f985ba989f19843234c0189e613d417681cd007d2f6e2cf8bda97330d1c5e54a8380b20064600480d80b220342c6858b0029203602c858d0b16005c5cc880c896f01640ed8c4f0b9212dc5414b0f80b22c3a666c0cb069e0baa665c5531671332602c866b0c85300e02c80191805331e02c800f0cde2d72557c059060e17ac55785e6970706145c14b3f967e3012662cae9119909463248641053e0942661c4d708661262660c01f0926094a51ac60d146932fe35786f0997b152c3674cbb82560e1265cc681128928de30f8a36996f0c8449a4cb5907227da17ec3d9058e0bf2582cb050d9d32ce0fd8ab4996302a40904caf96362a646154cad83f208ca655c835163532a610385e698db1f3441c86e898672c1459c4c1198562fae54c8216978f1a0402e4bc1906a1e4c37286e10a6a0a4c263868e966b24dc163893496472f0449d4b1990161b3a588c96b038a247a202c18108092c0e294890096030c641e58c0c897f12fc483487580b2005443a4afd8a522442237c46f08e212ea579c529122d2b6623c847b09661142557c181101129960248236946f012411a4a29854601f247cc529120523d6294890a80fb016403e48ed8c9e1a4c4cf48d9859e236246ac21311a9014e167805291d3188c51448dd8ca62c6246cc21304b1235636f825888ab00ec22a40538dbe014a411c873104523463388c10918b169456c41c38bea070a456c69d115921c601d8c3290270d04636477d884e2f1a0cac25d03291dd614d8bea8ad306d42b440f3816203ca268c47909a211f238ec059002e005400c8812811f2abc02c80150032005c42c4081925e07fc4df407f80b2299203ec01710e1016e4fd899480b3016c47480590c2a235202cc05911ea016c51b88e880b3016437e88f880b32364040807f00fa023c3db805b11d201641ce864d1602171c2e288dd037610e42a98529118a234418782bf11c21dd43be866d0e3a149c47a8509016e23b2462c0590c9a2c0446e8529118a2bf402d88e9141b0d2c59948d980b623a450688f51646237446c8b0306ba2bca581ca0d11ea016c59988e89603016c53c88e895f70f645ce408f80b623a4506808f11e92be61ab8b3295eb0e74470c30f160123260d985ea81370fec181409981da0cf418340599622237457e805b11d20164047cb110132075404d808f11c1026e5888b348133237404c809b15ea0bb204dc05b11d20b94599409991ba2bd41744059962201fc03e80810f6e0264186809b11b20c9402c409b8e06235202cc0591189026650688f5010201fc03e87b7162223742a985290a3a2314470805901320d74416802d11b1026628987850e6a283447a808100fe01f43db8b11013602644628b03057e01641af835d119223641ce82dd016e043406b82f903da2bea476c8c50136026428e810d0226238458180d706be2be417c88c903da23b2315c3930c55329e30b8c9e81fb0f4c07e8a90994b15e45444ca3819e0d4c1764ca187261b4264fc35f0d952cc61e9888c96232cc458888f4993b17fc2f34b3180b62cc247ec35f14fd016e46a805b0dee23f264dc1b503c132661da86dc992f1c8c0128220992b093c3214c93819e0bba626c39d189a324641686d0991f07dc1814c8b8036035256ac3cb15a9321e1a980cf0bd10a162088417050a0aba047c4fb09f2023a595c2bf05f12c563d3853496171a645564af18e660a3e34686e3051e233202dc05b11a92836293852115e123c63ba82da80b7016c38188d88cfb154c367405b80b6235433e85130a46147446288dd06962c9c595467d85e619f2472c26304d2105a46ac8f51616238429384ef11b9098613082ae919b16742ec467d91c22c0c2778c8688d3193c2cf8acd0b7a0e240dd82e8846306cc0f0409f866230c204ec33f164d01761e9859d0bea07b45a885d880b7016c468823111920c5c02e883b0e3230c437e88f480bb234403e807f0102322450688e480b7234411888c907a6103436f809f013a23e402d84690c9e0174478446980b623e446883d300fe1b7c03e840d081211a4478859f0cfa1b8c41c88290b9a1b4431b8389071a08e41c088d48cfb1b7c04f809d0cfe1a0436088ed0c061c12234c8d10462232402d83d3081a1b7c04f809d00bb11a4360861b0e09016e47c85af00b6017433e88d100fa01fc36f840d081201f403f80810c9a32344728c8f119a1b444138835141b2a4c58a48cd87120e343bb88d488d319fc34886e311da20ec2ce85f503da1fca118c8d1013e027403f807d0102283433f846911ea187436086fd0c9a23e411888cd06aa322c64688e5191f13fc27e808e991b)))) (q (q (ReplayFast.packedGroup 6 0xc8418f893d1216249406789e08cf71bec27789790a1611bc4d1837912ce0e342788999147e293c27785f119ba278c551899c8a1713bc27a84f300420c9c198893d124a0734285424b8496005a33bc3c91491142e277873c88df13bc237899b09e20de44b384f509e6008438089790d4219d433b850b127a003c57881cd0dea2e7c49289a50bf22c82285c4ef08de266c3508661133e167c326870112f20de44b384f509e60084160879113c617e433d892514a6142a3c8c96707160c9c4cf859f11a219ec0dd8abf103519ee4b3838b058206e411c86f5134a0f3433d879106dd1a86277870112f211bc4cd84f113320de44b384f509e6008435088550a1a1f4449e887111592346160877f0d92249440c81f9175121c61e68a490cf620ea3e8c1d107820bba350c4ef0e0225e4237899b09e226641bc896709ea13cc01086f50dba26941c483cd149220ec42087350e321c7c04f89250a1619ec49e86a10e7b0c3419982ed019e242a350c3cd103a10444858189190d19ee38c873505820c9c40d8bd50e61142e0dd81cd103624f2237c4ef06f2259c27a84f30042142c0e781d508dd142e33d866f0dba142c2e5467b8db22da2237c6f504b1113e22783c107861cf2227c2ef15e2143433d86dc86f313bc278899911be229c433846f1032205c41487a7106a1a844cd87d1134a113c1c4887107920de43718a570dca23b433f858113461b44369864d0952153c321899f0cae1a24500487188de20643d38817106a13bc350899b0fa226942278389103e1fd441484f509e6008446f886711a204dc1dc815113460e1c36886d3049e06d432684a9133e171c5eb86570be2184c4ce870d124a1a0456888c5005e1b840f5887091a311bc40c87a7102e20d427786a113361f44227838909e2266441484f509e6008446888ed14f923460da824510d1113e27789a511e213bc278899909ea13cc0108381036a113c46889a2889f19bc22748d18a8a31ca3e8c4ef0d42266c23788190f4e13d4279802109e226643e888d116e601ac50183810706092408a81270dea005c4d1869f0de215b42a28536940713bc350899b0fa213c427a84f3004223445b9806b08de2064530881707920fec1ff83ed07fa254c00b89790d3e280c0dd81d5127a1bd4470839d1345280e33684ef09ea13cc0108a03049e06dc4cf8af1127a0afc39085a5193a2672578c0d105dd280e1c281b9029e079c66d48d189de1a844cd87d108de205c336881914c213d4279802107122c3c49e88d107920fec1bc83ed12a625e44708a03111923461c484ef0d42266c3e8846f103e1fd440c882909ea13cc278899911a20ee453eca3f13452346010867300d62bc40e98271133e171c5eb81b9070e17c44ce81e7171a169453e85d88fa313bc27a84f3004213c4033806911a221a44ce81bb036606d40ea8cdd16da24f41c4806312a60fec18587d1070d336e177888d12792dce032824516db0e041c283ff02652da622685ca95e3093c3218b4f0d5212621d5c3ad075601aa556c5451585113e2e5844f0a161b741dbc3b9076e01aa52fc48114011cf6035867b16e51a8627786a1134a13c44cc873d08de205c41a881f0fea206441488ed134605c41c4838111e30f2461486e482e3237c4538867159a1b44369899f0c9a196c32c854f0c861c9c33f86910dc61b844ce81710afe17cc57848ed89de2694278899909ea13cc010870112f22e7c5488a490dc2254c1e4867f07020e1c43083b9133e04cc340817b16aa2672350c4ef0d421bd44d146a18e7a11bc40c882909de13d4279802109e223c434f86a111da005c36883ff16d123c64cc88f1133e190c3268b628e7b11bc40c882909de13d4279802109e22664127899f0e7a268c478c64f16c51cf6277873d115b1bd44d2436385d20d8c177473d88de205c41a873d0cfe13bc27a84f3004206dc127899f0d022ab44ce473d8dbe137e61486e088df1cf436384ef09ea13cc01084f119b617c466e899d14be254c4f185e70bd62db426f8cdf133630c449288ad0d22005c4cf849d0b3e23c40dc8239048a11bc1c1812700d61124276847d00922222237c4ef0cfe0e2450d89a3077219dc42a806b08de1ad4224847c9437167c566864f143523c60dd81b5039a0e0449e8389057e1c844784cdf99b617c42778cdd133a278c2798b6d09ea008422687c30b9206d41c0838702a219ca4f1c4ef19ba26742f884f509e600840d981f9124a17e44f14b6d879213bc52f895319b633744ce85f109ea13cc01085e70bd619fc40483eb07fe05f44bc89a50dc620ec41c87350b9a2db40dc8239049e09144cf8cdf13c7278c4cd4cdf89de167c3988637057e1934327893d1346215464c4b6d837606d41c2838911c224f40e681d5124a17e44cd4a5f89de336c66e899d0be213d42798021040a2b7c2f38a5f19b617c427784f509e6008466e899d15be08142f384df0d8e13c45aa8b6d036a0e041c381510fa12db62778b6d10ea03a44444cdd8be213bc27a84f3004217dc2f989251336073c4f14cdb8e7a1b2266bc6ad0de213742f7473d89de1cf44a9831519ae24f239ec30d09de13d427980210e7a24f41958327124a25e40fb8c0187ce0c0a39ec30d09de13d427980210e7a0c1c181888507ce033c4bc8c010662249239ec30d036607dc39e8cd9924a) (q (ReplayFast.packedGroup 6 0x354e49181ed12a135464a28ac31301353e327897c9a9b010c01f851a9a9709141c34af395e626526a4c55312a13406680896a9a8f24ec0e289229a8b25741e989829a8725f4548895693bb277418d831f124135064c08a9112b534fe4ad83d3130134f609783868bdf137427085ee9a7725fc1e989589a73173431b4d37849e0e1a656c95712fa0f4c6564d3587522eda699c97d0c9e2602698c553132134be47489ed15992f1e4c7892312ee26445e3895099bb337400b4207840e0c0a696c9b3125625fc41289429a572594694c51d12cd346e68d89a29a4f0bbc174835701a52fae5f587629a4b1bec4c14b4383da2d0a678c6d319e224dc56189629a3b33c468e89369a4703a443a4d218a4e263a058c0b1007d2f9e5f389749a3f25cc2a9896496db2db44e64011807e0104008424386ea0dc414582429a3b0e744b1487992ce254c4bc83cb10f10806100830a9a37154c4c44d179a2e254268cc2c712b902ae055803e9a2f0f2c4bb4d158c820a7c3244d13862a0cb448142dd92ae250418a82dc9a2307f42f74d0f83ae0ba2686c96307a6253259ec24b0c85280e1858303140600fa59acb3d1669342e1858303067a02ca684c9150a52264a683c97307b2257a682c303036620aa45ec9bb1392273c45e89ed167130b64b989cb1262257c4c2831f079630b2681c527132134061e5897c99ff0d441754cfd92ae0c544a04be397c6266a67dc971161a251a67cc99719ef14a448c4cf582b6057417740d992ce03644824cf3867a0bb2678c393071a24e2616c97312be27044e58c2d126133be62c840a99db2c3c1774ceb86361b224b7c96d12de247a43cc95310f22492674cba30d912c465888936997332e44a14ce792c20c544a54bc5978a085a672c35305d5277e41c86e493af275c4ae830f1305275e4eb89de99c709644b24ce192ca14a448248bd917a273a66fc52713192fa64be839d12812f165e28be899bb09240dc4cdb87fa0ffc00b4cbb81461b22656c929136626d44ab802f15d22cba62cc2a5053a190a60ec4030802005a609c25912e52a361608a8c981b16942ec4bfb932216944c74bd58aa6263250ac4f114292ede1a78c5497532fec4e24a158c3628521bcc35506f12e361aa82e896f3273c2bb89a2937b26f44da85a513652dce4d2851d132d2db62bb89a093ab27544db47578eae27325b4c529121d23d647a851d0a46242247ac8f513112d2e4fa8b298d9e154c4bb4b218c86198c4288b0f19752bc60c0817b070d087e0e28323043d28ae2f988cd14561b2255fc1eb0d0a1762438c01710e12ad615d8607046914c603582870a612a8e0e68cac94fb14844a94a678d461bc23ccc1d705e10f963cc83e494a7046c5db4a4f8b1a162c03e4a0381ca0d9a4f1c17f070e2e0c138825293c307ec184422d856608b2478c0e9061123b61ce841091b317bc34d869d002d23461f38382915b2abc62c488588fe14d2438c01500322012434c4e1030a0a9400b481b87e201fc19c83ef10ea0c1a3acc7590e55008600c8015002e0082237c38d181a11bc3cf47e390522d8a3c8c5e7040e023a39ec1d505d91a86230851a8d1f0fec378467b94ce166a33bc6890fc517561a18a728a63032c17543bb83fe0c1a143c3bd077601aa018c3d30baa169c0184263873a1e84416883b182610444fa8ac304c60a1c0a18c1c84e7192c13987748643149c2908171131d06761a583490095028e05189070636240a051c3330642253a018c39d061e0afc371883b1072210439a878510521c7c17a82f7158627d40ce82dd0146051c25480308a17073c2e444df8d022ca4568446f905228fa1bcc1cd05d10bfe0ea85ca82e313bc278899906f2259c23789a30cf6269426f81710a161a8417f897912a60f2433b85310f2224f20b8c4df10421c7c40b8835103e1fd440c882909de19ec4d2846f13460de44b384f509e60084278899911be229c433873d12f21a3c0db81b310360f644a981f7124a236449e833905d22e441c483bb02e221a44cd481b89de13c44cc867b134a137c40b883514911cf61c683cd0ec630ac208840f0a9a153c5ee870d050d1a3e26f88170cda20d440c84ef0cf626941bc896711be229c40d867f0cee254c16383d907c20bd45bc87cd0baa267434785e70b3e17ec4cd467789be205c41a84ef0cf62694278899906f2259c33b873c8a6320644148393058214c4586481b934a1b8c4fb83c912a61cf61818ab50672249446c893c89bf13bc33d89a50e7a1b242f88cdd13c626742f3867f1036209c41a84de903713bc23789a30e7a1b24438895309ea13cc01085f119ba267455b89e30bce1a6c00b8691133e0de44b3881b1336193c6188c2b124a25e41f88ab4903713bc66e899d0be213cc23789a306f2259c27a881b004121c62778cdd133a278c2f885e70d22267c279867f0cf6269423789a306f2259c27a8021058e27dc41d88390e6220a42cf899b10371f0c226864d0b9232840ea893c8e7b13bc17f83c90cf6269423789a306f2259c27889990e7a13bc35089530a1625e427a830d0f2222145a58c548f2313bc3508953061a13d42798021036607dc1768925019e0cd448542ff89de1a844a9830d09ea13cc17f80208e7b282449e42ff86060c140fb892506560cd449e890b019e0bfa350c30d09de13d42798021062a) (ReplayFast.packedGroup 6 0xad46fac1fb046937ce57588c09aa3154c6a8429d853a0e126f8c9771246318449d4def95d22b426f6c64f128934c6078887497ab1b4c3688d310c9e2f526a8cd51199625f43678ac31aa2193c4a04de39b6234ec3724db18f023502634c95f158624d25e3c97712120c644a84ac9861e2b22234c4f708d12e3613e83c6955303b45544b3d807e010418344698e0611a2522c8010da5267615f872091c30d7459944698dee11a44bc899d131223844d28b3d133e36c437e89a318d2266c6658827106a1b8c1e98dd512a523360ed8b8c8f4b0f4c5bb8a9113e22334386883303220e843d2446991c231a459e86fd148a14744c7898d1322265449186f70bea265c5e38dcf067e11a441c4d8d8efa1702522c61d148a2382666c2cb0e1d2cf666688e1167a2c861278de316421a5400b812f070a36345874b3d89fe2cf46664de38d2e09345904b3d89fa2cf404280831bc52d763388b5c9b8307546cc4c6998d223d26aec06503ba2132634caf911c12d365878b4d05d60774065806a9647199c6ae8a150b8d238637b8c69131224f44bc899d1646269437e8d1b13462b0c1ce882d0e6a14a44858dc11b62183c32f85c70376283447089529b83268c68d8ac3104e20d437183d31b82254a6efcc5104a5361e50689609ab30d244f44cd58c1e0aa2634c51d18d100c615f830f0062361a634cb23199a263c49d89770dee37b433f8daf0cbe356463486410c86335427f8dde9bdb1bdc4cb86fd132a2b5c6f6892318c237044a84ded8dfa265437b899715ae20e441489f50c1e193427e84ff0b8e073c40a4deb905a2d2a6f4c2bf0e612c8e37e8b22967b125434a84fd1446021a591cb2300b61bdc5b98b3d1bd2219c46f88a7133a25e44cd859d0a52242c6c3884f12a537a628e8b3c9b731b9437083c90cfe21826c3c2bf07a60c3c6dc4b3d8dee2dcc6668989131e25dc4c6859d1bd237ac27e8ded107220a45a58ac30c9a13fc6c38b3d049e0fe469e4ded94da2b5c1e4867f09fe218440a4deb931225dc4a882bf17562a4a6f4c9771b5e26441ce8ad71bcf2a645664de5932e273c4b08acb0aa60afc58c4de399aa378628e80209bbf125c12780829bbb26244bb899512a2265c5498a9915852eb61638bac9bb7076c5768297846e08cc14b82109bb32be447a4dd78a3a26521aac35513d12c06580890a9bab0cfc54a49e1868e2782018c03118cd34ae41c821699ab005400c80171029076615b81d9082d333669589d08e531a243944135803604d24f1c18513c5331e3088cc6877b0ef46664031807200c209accd502692cfe2fa8b3e8563025415849e38112278a6e9c5f3051d235616788d483d717d40f54abf8b4a2afa315c2c10c55370e2898170968b0da45a24cc1881a370a4ebc2cf13ad2c360468cc08167145c05946d5885e1b5202cc27d00b12996160855310162c3220bc35914c9024e0498095082d374633385c6981b1a140f88c0c9b9f15dc3c04d598cbe35626e6c0a5048534ae27b8d2a9b972bb40ed823704660acc1084dc9896217126e3c3510d952bb60ea8aec9b8b1a045e888390dc5370e6df83191201345668a85690c9134ae50a8d2b147a23d2695cd2b0dee285412c8c9f11e93706599834b11e936fe1878313120d36f627b88f48d8b0b1c3628b429b7714a44834db98e62098a03cc07904c5034e056814f01a534a62fa8bda99c713dc67182591a5136de4bc851d12ed36d657582fa9b6706cc0204db1934a1a044cf4cb99972252a6d7c9910d02265a517c311128d0f1620086f0850705440354163881e10441418163145d09c64238271078936b60bb8181022136ae29389649b530adc2114da59b4a26fa6d3cd1712ca354c5ce89509b4b2d0c4ae4da3858e1f326d0c0dd08a934c669889c69b3f039c01f4895912a2d7e2938b5e9b3b0a6c0db82109b3714844ce422d83ea08b26ccc24f037136363318d8c9457079c51547eb8b7e1fac470429d853a0e0a6cbc2c10e4103be3c182f480230d0464780ef0021050e0a182849b2b06fc1214d79872a35e246ec8dd13da310a6c9c5570cb21b3a1cac65b072a1b426c8cc430e4d2cf66ac80170d2e2cf26c7c96d0ec625fa6c6c491169d361e2a9881482cb05942cd481d865e20723ddc7bb1b0d36160e1865b1b09362e27b8b6c9b130fe41fb8a829b0f27c404b818d0b3510f632c843d1b0b27b433e4d83838627b46674d818a5a24426bfc52d120935f604980950829300e00a8c02897713b425d4d7b801e1b726bcc397177135de3dc80969aeb236c28f88de999f196c1cf86d0993710343824c7f8a4e236a466c5790af627c4386855907421b4a0f5c1eb0d1a23325f9c8210e3e206441483a118fe1b4a252c8290fce19642528cce855b0ab45f94c7b874a31ea2ddc26f193510f621e86590b7511a63f3882908d135ce1cd84109ae30b543e64d6f838a2f6a6b6c45d008535ae40d83049ad30cc419988fe8ac3149c4bb425184a207742b08c1e84a309e433381d5001e12441284b1b92ca2c6c4bb4d67833620f26b2c0e5007d358e49d831512a135861c982c106dd35166a289cc9abf0fe41fb80169abb32640ee856095372a6c3714d5b869e14c2541c015150531a634b8c6898b331645b54d59892a1a5432042b18e661dc41584d5798c22a4a6aac983073a251a5a2cb4517cd))) (q (q (ReplayFast.packedGroup 6 0xa5c07c803f165a065c0248359021e033c306860103fa006456c42b396c210b423c84b3057201aa14bc03f00920d6408780c700822cb40cb80f903f608b40678b61007e2cb40248359021e031c071804101f2065c0fd822d0086117c00c8813085a0a5c0eb84ed00d508b628d845d1a9903e6020803f0d4203e407180490c1a118c23d84e900d6075c15b841681f3023401f8b2d032e0d6402480f90c422a0420f842106f237da07cc03f00920d6408780cf13a1010602480410c3e2e5a020c03f165a065c0248359021e031c07281fb1ada01241ac803f165a065c0fd80e501f201020fdc1cd045a005a020c04906b200fc08780c7019e20540208a35013207ec3108c8483f7372c56c40f989f203962c789fd0b25038e1ac80cb015706642f4403f8c3e00fc0cb80eb190e29644e8403f81c60d6402480ab0bd237c407c887508c2116c01f801b01ca0844210823481f337c4071835900920acc20b8235039a07ec28c846c8157038c1ac8049019e031c0658103088602ac180847908b6117443a80f9056637d2221c01f039a2bb45558017007e118456c43018156110c143806b056e0c02071c359009218340fe80e310ea118c6f8847b018e13545388a6901f1038e306835900922a8c0718181032e020c2f4845f019611ec23c84b3050e36a403541fd83fa0acc11a4dfb893e1b4a180c07f046a108c180821080ff023404482b3046a01fc2114df186b201242f4847b08f2066425982870f3201aa236c211011a0224236403f807e03e40e681f7046511b6236801d01f1042e07181970215201652681d509e613d44024de59bbe283c2344ddf86be33e26edc6b10db9375e4608a9919e133ae6d58970842b0e741e98ac304c620cc39a87850e3e0b6c10a8c6694871e14131462b92e218ac4a34a2987a6290c67546018c0228a218cc319122935460ee85c6878b1aac1e240ef97a203ba69ec921066a241a4fec6f713f934b62fd85e49a4f06dc1044d1b882e06cc1084d1392a60c5449e4d0182460dd266dc26f04a532fe0ed835305d132de680895698d3149c5f4c98f12ee25444c685f319d52f960248dda93b70c6c4ed45fd8bfa28a206fc03701bd2f562a98cf08eff0e2c3bf4b8399a61b22086c04902190806200820097030d1c02482b496cb232c5f288c693b3275c4ec89468a1718642854b539a2632dc4804b2d86b22d92590c9c70b3e26e220fc41b083e2e02583c825125d0ae615c81d7046d074e0e985c685e3033c17849e186a612da13fc40113c1089615b8423044a09fa564c19716592ade4e289b70c9e272a16ec9b917d20b72533c1c5128d296e3538978944f064420843b199da0ec4137838491db0c8c47f4801873a37ea016c39d005a0afc18788009013243c291899a8fdf23fc29189248dd7244c291899e8d4f148c4834597922e162629189a28b0f148c4a945858a46241217bc2f714b623b227fcd2d12d9080e0ff8349155e2d6a097c6a70c9503de234815d0406022c2c483ff025e1be453386f309fe16141c1838709ee1fbc0db83b3187a31e407b4585825e0ffc27e420388d218240ae85850b0e11a410184ff0b2d1abe63c88f48407005c66d86af0405165e0ae85850b0e11a42cb86eb0bd9165e357808508be17922c2c15d08d2165c27f86090b09165e1fe8cbe8b0b161400b846902ba1ab4047458582ba11a47028585101232fc00c45858d5a119c2f2456b8f0a2b2227ec08902ed12b655b801686f72c1c370415d82ba15b423486030dfa0dec27e8ab7002e1614097818517060e1c69b8203071206d433f8b730dc220e4414805b17aa1b443268bd6886f26141e9895e86f7137427085e482ef377c1c3415d88d2180c0ae84fd156e05dc0458b53040a1c0c20441778b2e11a430184fd156e1bf40ae83c910120fac09784f702ee2c8452c84ad086e2c3c1d8837b09da0af42b585e38bc61b022b5c3890bce19fc513443780360e140da8d2700ce33d421b44ad96ba12b40ea856b02b633b2590c6030bca17ac33f81b3036e0e141c483b3109a289e5b986e3107220a45ea805a82ef13f40ae8d5f0dfa11a4301880907d613dc0bb8181025e165c1e487ef070a06d40db85e70cfe289c5908de50dc620e44148c6900b635446f84b218d622f0a3f7c7ef086e191603386448b2f13f437e84690c0605741e48b210d22093c4328e090c8604ac4048d5f0c9a0e141f5838909ee2dcc68d8d3d164e0c344fd86cf1bfa20cc38f85770b2e10444bc4d1b9a36375c2bb8dfc9bcb252c4e489bb0b3e3792704c4950d4a288a703c4db09ae2b826b3c245070931a64a7895f1a9231a2404ca2900fe20242f3419f8c6a359c371415d89ee11a4301815d0116023434d808e82bb1c0c37e84ff08d2180c27e8ab70406005c348812f18a20e0c1c381b7033e019c0ae8436833f0f1c61e8a9506ae03de07b819f030d13f627f84690c0613f4702c041008617aa6eec4330085289e51388f49b93250415f89569a7b377449d42038bce080c0db8d3d0bd928a62f58a290bc912b629f8437095a3722701cb8d070138062d286369bff0afc5d5437b961e0dec02c84b10a7d37f63728d4f95321b4269fcb8f1a7e0f4c6a74277857a09b413b83809bf70afc1878a449b5f36bc4c7487790ee22cc4778a009bf321bc45788e7140137de1088234856b) (ReplayFast.packedGroup 6 0x252c23689f4977727f46f2415d977613c423489fd02ba31e447e8ce2977713c46de4bb589e203da5d3c2a1041d2e4e00a80eb0a352e4615f8215864608525c7c39d127523b65c7890711da24025c7cb8f06520c944904b8f92720cbc48d4b8b921a14a44c5424b89f6092c25846a98d521aac00a49b19362265a5b0ccc11b7e24e25afc5730f0115c62b8853496bb26145ea897694bf121452f4b458ae6262a59ec9bd0f99114622884749673256c4c08c8913552c763088b5c962f24b4327892887e7246c19688ff17462e84186891b07e62f2c5c943f387e60f9c4998053123d2c165fe892c95ef24f45d3857713fa252a565c86109f52ad615e86c09567032c19e82ea85df0bbc36e4a2189c20392159c2b305d123c632f8bc28d4b0d1c47844a78daa136c321405f803e006c6d985e10b8d004e02f82df00260b8c162839b18b507ee19181c50bea16743f38a6108b216fc02f84a7087607ea042c08b010911ae32184db0c910a96352846a81e703cc046824d07020a94258c4f909ee0cfe321864b09621262079c0f315660ba2079ca21067e03cc26bc24f09f503ce1c0838514b605f407980150b161aa428d84d70c95288651083a906a22ace2dd82eb070a13bc0694aab9bfe2a4227dc4fb09f2020a551c34114e52a0e1fb8c8294e30d7436544078116023420349b18a8626c2310c6210d9629c44cb84ef06be0ade15b891894e3140c6ef8a7e94b70e141c0817d0811283e1af8a0e94a314a448643fd87fe0ff400a4a358ae62c124f0c24f0709269634683db0dc522662a2889198162d8a43ac5a70f99142e27a84f301061134285487196be342231ec4b1198618f2432c6cf139d0fae1f5838090bb0fac00a46078c0e0aec117485989e6020a40ec34d17220a1c15c463d8c7a179240ac69100ce198c36084ab10b9204e0ff860718311a7634e869b0029204629289168fab07b455947d188c62d223dbc9cb06f6273238ec33d179511ce33f84728dd71a645f7420983660822021c45d00851abe0df800900260b6c0a28bb48b13261c4fe897a8a1b1e4c41344c98c322782221c58d0b160052149c6e105261b92201c4030029021e42a850d0fa1021604684088107021c0428083002905d628e8998807b20d43c98c72804317e46b7401995121a2c26485dc802f14ec25186ce802b006400b801508861abc3ea802106962cf2010c443007a008437b8870807b1c0c221402188861624277802110221abc3ea871d007a0d5c1af87b71806355c2218019002e00540ba403d8d5e00f43ea407987a60c3c15f80788d5f16242778523004100f600c8017002a00f443a81548b13005c00c8015102a378400c8015002e110c27b8d4d0dee1642221ca83002e006400a8c7d1121039e2c48af2808701241a980eb01ce110c0214683932e154c4e745e38712097a2c7cb27067e15aa287cc6317750bbe25a82ef19ea143c2b34587890a1a0c31a44d594a21b22146c5770ade25844fe895481b3312c64840d181a21b34593833f01b21bdc14684d489cb139457b40d981a22c9c1ab85230dee2462068c6cd164e0d5c19f841f0dbe135406c881301a2202206cc6df18510346593833f06ae204c06885871205034636f8b27067e204c36684d506ae0c342c786030e0620743698b390712216441d87850dd61a442f381e701a2127c06c40d1964e28941ab860309ea179c2f1845f1b660bbc06886af0dd5216637286e1118235041e4867f10c213cc27a8858903b209c41a8a9114b5204e593833f0d9a1b7c27784d4900715cc5f546b5939e15cc4d746af8eaa1a444328ddd10b9163e3018a850b1d18065c589ce8bfb22644d145939a92257a2c7c58f0dfa2c9c1ab85930b13245c27785888b5b20d464445938b1e15142c985ac8bc7179435a847a8b5b2c9c1ab84f11332148c486459389de163e37b856b8dfa135630186af147a15ac5798cf90c0628f438184bf03fa107c3018a3d0b1e240c487890d0ae6322464688390c9a193c3d384d51225163e20f858f0a5225422c7c6030a5226344c58c8d0c9e264423287548ad713dc35745198a52265226ac5350d2230e2259c385070205f4632449f97ce2d146864477971e257a06ccb9d01b20bea236cacb139d116e4d389af0c9e26aa216c95507a625ea20fc41f03aa2f5c338866f0c9a180c5768357067e213438186f70d62308c1aa88f501a220141778ced18520e244608839108220a438f86d10859107e3018a85083e180c223845f163a318c696442d922e24c44c2881d12e5107e3018e0509ea107c6ec44219a5a1a6c2fe441f8c0613ec702437995220f4c2b5883a860315cc4aa42b99a1e01aa15bc52313490ace0ee806a852f19bc58f427988fa13bc27a86b5100610d2116c44d0a2202dc2e481bb05c508962948996840714840b841fd893e26bc2a1899483f729843e68c4105c60b14383839b0e4d078e2d687cc80f30e7403c410b801e03e6224851081c7182c10140c58306039203ec04906b207f415d8ab5082e01f40cb80c504f609bc13c8dad04490316024803f05760d6455a841703f2038c03581e3018a36cc22f844708ee1aec58b40c586b2031408540e380ce01a427681e3089619cc2f1847680830d640248d1b046900fe01f83590092043c0718b2d019e031c0cb804101f207ec11682970566)) (q (ReplayFast.packedGroup 6 0xd5c48e8849073a27d40e2882d104e1fa439a88350b820b8c59e8439016e13bc2888953051a13c42a08ad712aa224433b87a90ef911c6593895911fa17d448e42b58e06253c15a8a9486bb20e46e742b581f60d7c1ab891d189a2122087c6cd07762adc4cf8a8908ee1b341dd8ab708e211b415a899f15120d7432788ef1166043c6998a9f07a62d6c5b78a7b11fa2c5a5adc6cd07762adc4cf8bfd151111de30d8b9508ed267e2948c030a4613bc4cf4b3d87ae2dd2557c2c716790a462ed82910bad21fe19e8c5482030404369410f8d9a0eec55740c98192043a22dc341155213ea15ac6cd07762adc15a847708e211b43818d3310fe116c2a28c89107220a456180d116dd21fe36683bb02ba2ada2d6c5ad104d11c636683bb0dee2ada1ddc5210a4e267c2778c0282630fe409842b5856a0a644cf887f0d9a307215ac2991512148c4cf42998c0a2b7a0c0c1ff19a218145ad83bb0302005434e8299056a344423886c086bb1b1c42788fd06b92e161e48bca86bb2c5c3668ab7136611dc5c281ed06ba0d5c5b78bf712fa1b3423b88e710de22bc69f86a2970b1b3455b8b8517ef1bdc2364b858d9a2adc38186cd156e2e146564b1184b203720f1c2c903c5181e0e6860693cf279c27d44198d3a1b0219ac6570c9e37e2197c30d065e0cd45888b1718162adc18f84771856139c34e8419040e1f4400a4419866a302c5fb832f061a106462a89d116220cbc5fb8b1718162adc18f84771856026410284fa98572fdc5888b1718162adc18f8477066a0cbc18684cb1622267c6058c1d8a422ada4cfc99f0c9e266a605c70306692fde5888b17066a2fdc5b74c039322193c4c64b11866a24c4588894917ef0cac5574b1192620cd45888477063e2aba588c335065e0c343818ab71622106462a8bcc96231c7461d43f187de0fc400a481b90361c7219ac30d162224c419a898496230c3458b8b11066a25f2588cb17061a193c4c0833586622a5455b432f96222c5c544832f1a662c445448b17066a2aba5b7cded12812c464988917065e0cd44c28aaf8e062ada544c9130c9e243a058c0b102f6006a058c0b102f604ca53cca890d163202526caaf060527a618a82bf07c116062c083d70dc9241606e8cea88ab193410d40dd88aa037442d88d311361bf44b9870312c6293420f89370dee27a44ba890517ee329c5c8891e949b1bf44b980dd149a034449b4a4d8e0603744f4890517ee25ac4b186fd12e611541558a0f123d27a64f4852912c927a64f48c1c94970d1459349e981ba21fc06e8a0f123e27a449b8455129a2cd41888b6f12c61bf44b982ab1a3a1f3c4b549e981ba31e460e4967830203d222ac6fd12e611544b2854518550d6e1ad8b2688ab150c0ae896881bb037430a845508d225a44b286fd149625cc2a58967141a1bdc3818975147a375a4b3cce108ab259c22a80dd141a113430a804b08fa1aec53c49678dee259c49b80dd16660d5c60e49678dfa25cc4b68455123e25340f6870312ea253442d88d31136258c24f86a288ab115460547cf8ef216160dd8a4c88ab11541af858488ab27a406ec6f70f9e312c4b58c03123e2c444b6894d03da17d44b389750aee216c469878515ce07ac381896318ba07a406e80db08aa29d2601c96711fa1612588c9751896259c2bb87cf1076318a3e7c7031622312c4b3897512da15dc37e896312e625ac2fa8d8318061f3c4b44c0389e2300a588ca81123d1f3e6ea821312e615144b1896b11a6226c49b8b111a3a33c462683230ef220b44138659058a0b0c39a89e50f261f3c1714c638e06230262ec96d129a07b44ba8963093e230418b8db4989713bc6014c2b89e225a260ec9050a46302e27789669807338423486f712ea25a44b6896b0b3a1c0c4b18bf70ae62aac49b8bfd8c3628f25fbc84f1299292e2b986f712e9113e22781d509e928062528dd314010b7e16280bb05bd1dbe650876f1ac127fe10284f48f9f009c4ff46a3861e1f3a2c3c6cd14950bde15f82f689fb16942c34131825a13f2094c6a30c81020e0948082825b04b404140c98192020a063c0c7010503560988082816b02d404140af815e020a056c0ad010502860508082803b007406a4133803a04ca00dc01b026503d600d80f4949f2fdc18384fb0402293c18286a118392fde27780ed166621c22c6c1cf0c3208ba125c51b0b1a162c1254bd583aa13ea1e2c08d011203941e249eb809227aa21bc437139d2ca65ea893495df0234044824a88df148c48043cb879611ba452c8a5120e248418e894e94d326544c58965121211bc4bb48598afa254c1e9897889eb13d442c4a4b9a3e30ac5944a4393fa362a51ac0cf19e5086e2a28a34803317d40f6875f0f061fc441c821b07c207ac00c82b0911b07b418885f517ed132e07680991796292c5ab42ab862e29a20e1c59d03da0c5c369882d10661fa4573871f03862bbc53a8411081e132c0c882aa8f9f290c44642fb8b3a1f3c5d7883b05920b2c3c28ae705f6368453a4a7b862e0afc53d4be798ba0b8a4ffc5370a6a04ec21389fe961313c423443c387860baa53dc1c504c529a61ce82bf16111de653d82da84c7098c1ce877888e71824232847314d12a961a580ed154a13ea56fc46515be13ea5b0cb61120624d4192894e97ab24e41e9894a851b0a344a94bc3930e) (ReplayFast.packedGroup 6 0x79610981df05de079413d85be85df084c0ef82678cbe16fa12ec70111ad09463648a3b0445077612e88e70302199c2e28dd10dfa23cc1338251044a0ed464c81dd096a236c2b3851f02b61ff446f42259ba20894128cb2304a1099e109818104ba239c3338dd103be16fa12ec6fd11e617e438088d70662060404a80910d92090e40f871b0442069e0f38c18830306040cac5270a421d1446d41818c1223ca0a3c0450ead048e091854f0a9a1cba091c6d30d9e0e8432c872e808b188402240b9859e099c12c8123042602e2091c829072d02e64148ca107261b4c25480b900522232030c82907261b4c2ac882919420e4c36984a9017200a403082c100a6084c0d340b994c20b041c982e1004e2cec030878f1052328436984a9028e02e42d781950e2a19743a8874303020cb43e6862d06de0dd40b580a505de048a0c0c06110520e4c3698ca10952298416082e1004e02e42d78147032a1974133813f0f1e27340c0895d0f9a0f6412e4181858204fc030882907261b4c65084a914c20b8401380b90b5e051c0ca865d0c0219340c08243122a02f43e189928303099c09f89cd00c220a41c986d3194212a453082c105c2009c05c85af028e065432e864d16760c341e683231b8a24bc0c089be848703ec1798267027e273441483930da632842548a6105820b84013814700c20654386878b04862cea12ec62d1ac1065653082c107260b8441486d30a0a2984160839305c21e3c4148ca104ba0dd40528c1502d61b4c0a38b3b032a0cb4061873f0e960e3a0cac13f032a264a121c8d5066d06564148ca10c9a2c7c05cca6105820e4c17088290da6051c65084a9004e2cec09f80610f9a065419680b9116e26dc2d08d90832b0b043e688291942043c3118a6107260b8436981470952009c59d8267027e01843c782cf048626dc45789bb0cba0cac67e825d182a0fcc4098375136602942d485a70e221c4c3a887430eda0654177c25f0185090e41483930da6051c65084a9004e01843c782c11886310438a872f0ea21d0c3b682ef0486152c4148c7b19421e3c16080bb0f9a048c0b584fe832b0f6c1ee81951a0113fe6b08a8d09fe0652446c0610582069e0d387cc910726342a589a6900b22dc43d89f28eb31a4c321460197a226fa133c6cd13fa20a41c986d303fa04fc5cd84ef0a4217f209fc6f7027d069e1338759034d04fe402813f10520e4c36686008397072c402c13f1009216623481fc871f28fc091413f90520e4c51f813f071e16ce381897a871f13c41c744ff80ea048a1c7c703027e20a436682cf06d22d720e5c829072637ea09fc82913ea19343c783cd1ac208e409f85af021e16fc20681cb0b5e298416082cf06d221b427f41cb8c3a04fc41489f5058229841c986cb061a22a43e6413f905227d4160878f079a305456184a900c22a3409f8a61071e28e43978a2d1ac21d6c0d288d503950e3e1868323071e2ccc494438f861a29fa030c06111b60e3c27888e2871f20a41c74061905201820d3c5b3034d201e04c81a3179520164fe804509e22eea3fecc5309f5168e2d182cd0e41180630086d3139d1fae1038d2306091f3e00f8b6e88f31b8423c86e28ef707ac34683d516a109e632f8278894f2a6465e447990b210b215bc7fd131109e62e381df0b8a129c32442259ba2199c68a85c50daa112c223808d0ad22dba022c045044a252c4028045044a252c30a8a3d19f1089640386fd139e011413c82251232361c15f88ea84f31bf44e7827912c20afc3e742799666113430a8c0a808b24cc4dd82b7129627244e188830e06261c37e861b139e01145ca804b0c36252c4c386fd139e0e7419185f5038a09e421c89e5105a2b5c3694045873a26ec4e1859d126617d40e2896115ea1fac3bd84390e361fd444688b5008a114c23c49b1992a13d2441c93313760adc4a589c911061bf44e74883917e220c47d89c30bea265c23489b1100e2c9e0e28323073a2b0c6268779105a196c16282c30e6a2f9c4f249c9926626ec15b894b0e06261c37e89cf1392265c34182ab12c233dc5528b7293930adc4a58703130e1bf44e789330c1226ec0e28b27180627242368bc30b3e20b43f487350b822bd421c89611817067413c4c038e061bf44e789870c120adc4a589bb1266306427884f50c0208141558960856f300c27782b698072ff467c42b797fa0ada5adc4f309ea093c5b7846b16b52fde0be801a96eb13d4127884713c12dbe321864909b612625adc64507ed2c5e2be837a87ef0e041fc83f7002923ae38186f7130e23ac37b86fd061e0e7458b8cd511e211340dd86830ef12c5e1ce830f0dfa18544e487cf0d061b4c3bc882d03761cc42d285c713861ac46118b728f9f1f3c56bc4f10c011f3e1ce830f0f9d2a7e15f8bbc95130afc238487390e63272475caf9129521ce22684f503661722434c97f116223ac43989591a7629ea36bc0ed17962d5c1278d5f0d4221a426c864a8b7f1a443214589887616fa1e0c56f0aee1622177c0c3001237320eec855078221542ae86d703ba0bbc2e5499f9b6a322217dc5f503da07ac17d48ef921a02f44c548498fb213d45a7824f1c0e357c00a8af116a911de416883b16ee1ca2238c545113218c458c42b58a06043c07d884f12ae256c46788970b3e1bdc3818961129e0ad4238830d06be))))) (q (q (q (ReplayFast.packedGroup 6 0x257c04185450b2613c44aa408382e6257c03980e309aa0e2404140e3807e24742f885f901c505ce1df8083976e306a039c08300e60c7c60d40e3806e255a041c073063e13bc53e4073807e247460b8035807e0d3c0678d35176e2ac4176891f07120a1c49882c70892144427a8541097212bc0ea86d31a2a24a4582882c8007000c45b819509de00d201dc3bb16c500e6273869d0f2100de58e8d5d1ab500d645180030069003630680728007000c3e2800d114e00dc01d8039117e27f4455856f0a2900e600187c5001a082445340038072227c00688a7000622c43048a71044100e6413800d114e000c4588039006e00ec04188970a46222c63c8893057e0c3c17c87870e76038c45f85770a29038e4fe86f311562ab445d4083800622c4304800d114e2e54110400d8dfa22ec00188b10dee1c0c06888bf113e224c0068003116200dc2a2857315860de441888970fc22a94071888b009613945a3407388ca279a037c347155100161a6806f0c26076c1438671170d000e00288b7000601cc0b888a280e7001401ac527116d001603986f7000a22bc37e8703113e22ec45f8039006a00ec0418a750ff21d943c4821f1662223c5408896810700dc2f885f5111e1b2c47e83491116225c0c983d3010501ce37b88bf000a22bc01c803b11261c0c44f80730d0222cc0b98a750bea29644474173917e00e401b87f90fea1e2441e817311362b7417e88ab112e285454241738006229c27d84f71b7215cc45540738b3a000c45380390076177c3fa883d0dc215cc0064007908e093c138400580e6001c00286fd0e06000c45380390076183c0b98a5d1166197c15488f103be190c324869509ee1b520b9c88f1126227c19188bb073a173c3f8882914c205ca003c00700e71bdc45f40078006229c003800d89ee22aa003c039006e183c3658a85061a0d4444b889f07a6267a002c003114e185c64f888b0a5213bc4514003800622fc37b8bf4800708640f288ab007200dc01d857d0a2a1f2c3fa8a5d1166000c45b85f3115e197c58f8bfe800700ec01c81e5115600dc2be85150f961fd452e87c70f4e20a40398007000a000c42186fd1176151429a8537043a2d8c369865b0cb204f4006421d83ca22ac01b803b0afa14543e587f50dfa22ec01c8a5d0f8e1e9c4148843044508660f288ab007200dc01d8219117615bc28a87c70f961e9c3fa8a750bb6177445785a50cfe22cc32f821c844700842a28b630da614d429b8269094604f432e421d8c82151444242198a421bf445b41e597ea27f445f81e504321f2441d821d0443148c445421d972a225c3818a93113d08664fe88bf041315dc01b803b0a29079601d80390be207944578a750fee1cec29088b70b9e00dc28a856f161222aa0f2c5210c2a22da0cac521114d06061648ccc824f25944b9825f12d102561278247025a049c247806a8127022404583f714b5024637e89ac80430244461819511e6008447e88c681230cdc0ca88f30042231c048835f118613bc2d54091832a23cc0108a7f118d020e18782f680e313ec0d985c680db0aec036406f83b60ba2036c359146d0146041806a809f328c0e684f4809b17dc364402184860e3c1ba8a970302232c0108213009a024c6be8389071a0f24469804f119e0f4c37b88fa809f2b4c61e81b30416023414d83f6809b0604465806d00de013c038804d00a20084411809501221e843ce8761106a07942f885f511ce1bdc47d8209150a06ec46781ed04310826036806f009e01c402680510042208c4788877150a2b1446741e58ec2232c036806f009e01c402680510042208c04a8091044207b46ea88ce830301b4037804f00e2013402880211046084c1678323073a024c3d08761030237e42fa8b6483030e7419180930f3e20a43d087350d9a00840b9cac30a82183c11688588043060447b81e502e623cc01081bb009e0144036806f00e201346fc85f904a20cc412e4181809e0144036806f00e201340f28df902e623cc2fc80210376060443b809501222f6c3f68765043a079c668822282e70604027805100da01bc038804d03ca21dc37e88f7066a1bf447b870301a2235c0b988ca83cb084c01081e5041223cc2ff85eb036613ec61a42098bfe077421085eb11b6022428e820915be237a111c0950122088c10e830d063e0cc40f388cf05de235a0f2c46511be077428e88da83bb17fc43986b10f850086027807100a201bc026806d030221dc0ee88cb03ca23cc1ed88f700420f744734021865607142fc802114d6088a1eec1e511e617ec2e4844d18fd0f6e0f288f303ba232c195804f00e20144037804d00da30dc6fc81c50bf209420f2c1e5071f1bf447b41e583020774465804f00e20144037804d00da21dc0f2817306eb1c0c46b4173873a0c8c0b9809283cb01c4037806d00a201343268bcf066907760ca88f306ea065437e88f2830306040f281dd1b8e090e0ca88f283bb0774479824311ce197c5e48b1f1ae9090e04a88d703ba23cc19880910bf20604121809e83bb07740f2837581a223da19bc52311bd0bbe1f8830283cb07941778bd911cd0bbe46581dd11ee060460c81e7066e0bbc46b839d071d0bbe0c08c1903ce0cdc38d881f06ea0bba1c7c71b0f460c8c0494375865630c219bc1c5012a024410c83230656235c177c70311e5) (q (ReplayFast.packedGroup 6 0x2c221fac9fd008a2ed406e8a81161202740298af685e315dc2b7804513fa0242066c34f05e102ae06680aa86830d040ff88ac87bb09bc42a43c19b7213d209ac56310aa15741db81351acd0d5630f84ed08f902ae1ac80aa84eb08446ce86970c85098e1e68bae82af03340ab85e8846b1484363817113a108ce12e877282f303a44f540c980920d1c0bc806b09a2111411981f71aca0322119c23304ea08d20bcc44909d211f2088cb97018a03940bc811083d3149c4c541c390c213d2048c6f7012105d60a88a8281830bac17485bb070a024c069814f003604cc06340918e0601143638091135e030449f817512f60d544d38585124e21ac4aa842d08d905d602e898b152a0d2c13140c180ba262c54a835704c50176363809102ea01144d7850303fa16cc4aa8355134e1614493886b0e0625ec21683f5062e24fc2b589a90b3a17d46c2877b00ba10f4340868b038626ac1e08389071a0e8441d883901ba096c3e08785006603cc3a081e907ba03ec060850880331f3400c45b3909e29422c2c5b3131613bc4cc85230b0916ce294858591fa243220fccc50dc50d562d980790dee011203cc40d10d61bf44d78079124e1614307861706aa107c49f8421172a2552210cc6108421b8c0f3867f19390d56307858500f2249c37e89af135228f45ca8355127d185e5ca842c8b0b2e2c131c26312190d56206886b12aa10b40f6842084c7148c60340798dfa26bc206886b11fa24341aa893f064a35644aa842d057e01e4131858511dd0f0e046808901c9056e0ad83c283e70bbc3ae81f2863b0c745054601938224444958bc512fd17764838903122217244864435889a10d22edc4010dda1bbc271404b889a2ccc30a84350a22142c02545ab819e215436d85aa810f021c27a45c983da12da2dfc08d0d3e2ad22d5c3530f3116a6067873d09e911be237893c8977158c33a84490975012e084804a896f32245758c6680bf1ac402f4403867612da200c40108050fe617f84f482bf03340af41c187f20052031c1c10746018a2d3c90f0a4a266a1fcc3f902ed16864e28945062a256a2c9c10f0d9d16464e58acd136d09fe076827f1019161e08187208aa3195c32a82428a3f26845b6856f13fa26b228dc9cb173629144a34505974224bc517895c89ff16ec32144e78736289a10cc2f90485082617682428303220c10c4123841226ca001c00303010086010812289cb008440244b98042197217dc02105f512be0108003164d11de001802108ed12a6010800314bd0066001801887c7000c01083e2891f00840018a0088db00840018a7a8843000c01086a284c70084001826287eb000c0108b908387008400181c287c3008435741fb800600840fd40138042000c00943dd8006008462d40798006008403c42158006008410a40df8042037a1edc00317650f0600180210f4900c6001802100610efe01080031af10e9e01083a68563000c15843bb800600843dd438f8006008452943778006008433b4375800600845e0435f800600845d84351804215421a4c00317d90cde010800317710cd600180210e8d0c7e0018710861f000c38542fd80061c3a17cc0030e0d0bde001802113e10bbe00180210e6d0bb601080030e650aa600180210e2d0a1e00180210e5901ee001802100f509c6010871484bb008439740578042015a12dc0210e550946010870c84870084393422d8042000c3944221878225e210ec0210006219c49e892512f2268c5c8895284330084001894112ae3724437897d125208544dc4209928624ac43489c083cb161c3674105820a26da0edc92f136e26fc69489c4830b276c5924173969e12bc3e74105937e167408289be824f0c1c4b38302820b25c44c1892f0d8a2572081cd1912e1038e30f8474810727344b889bf136e25742ce8bac80e7192c26c833e806b040c143803f00e6020c01a84ef0e0205cc1d48b1d071207f4276810508ca18145e4847508721bac5f780e30cfe1a74075851b0ada1b845c488bc820b07f466986c9103220a43698127138226e4163886c8207087403381730e0200d42778513010601cc01f834f01f613ec27c82e905d607540da8185020a065c081801b08a611942308385002a079466983f50de21b240ed86ab155e2062082c6fb036606d40d080670442006c1c2810508ca2362082c51301f608240f284530a36041456c82190cc633ba110c51301f603ac1f5851b08a611940f2418589f606cc0da81a10a2603ec11686fb044206141f584230d7a1adc5f78643041108860d0801b070a0882116c4fb0342144c07d819700360e1437d82218b22136427085ef0c96082210ec035069e13ec17481d11ab5086635f84228413334c36488170cda20d440f87f5103220a44b7819508da1a0c43241e58042000c66986c91032207c40b87f5106a19b445a81db058e27dc45c83d9032a0f8426680090e8d076e4b6896b0faa247a0cac02100061e3c16389f711720f645df8c6b07c213343a3807b014e1db43e68b5906ee096c5f8417389ee00d2081c51b02060baa01ac0730106274c067834f15622edc143844909ea1cf4288805905da34d42578d150a820e2401a81db103220a40ca82c702e5076e3638c3113a9065641487cd0da62c820b9c38907521b4c4b940e3907620e438c88290d921b4c502408382e6) (ReplayFast.packedGroup 6 0x1a7c51080c502fe128225fc43b0b6a000c39043e580f60f9200bc54d002d12be2778434860312fc18084af12050c0630d8301097f254402a86fd12bd0c06278830086232b0c53b84be86031bf44af88fd123a255438186cb0dee253c186835712c224d41808545062220b44138735106a1e4c25f84c1038a255a260c1bb0dfa257c4a788f112b6378c5eb884d0c9a04dc1ce8c1106f61a1c18e44bf873a203c17185370a6a0dec09d84c7063912be29184ef12a512864f18c5f061510fe6b48d3c802f1f4c416801685eb07c41e782f4886f0cc42fb81ed0d9227e463b44278a5a366c0378910819303245c080148197032c42643c78902152429a406f80de13ea1a5c6bd084504fe07e813e863b2b0c41387930dca0f5c1ce84730e9a14dc02e831c827f0b3c47680450d9a09e41ce84f109ea024412c80dd027e1b9437085810792151456188270f2614d46398537098e04542398d4b0e9a0f1c02e8137063b2914178c2c5024104fe2788091063a09e207ec04504f20e7402a8a8101fa13d42788c29012204fc06e82f1063b20e44148aac85e336e46f140fd88d224244a88b4501f909e602a8977184a2a5413c834b0d4d09e602a89770dee25fc02282f1027e03744a782bf04f20f046d842798a2601544bb897f107220a4436897d00962c7c2a08b36827f0114167836904b204fc5408839118109a612787770c8a1f3a10ec58118420bb200ec01d1b3d0836106820f174e0a8c43041398cbe04e20c0c31f0e8504e627d824f1b82190c151820e8247202c56140558dee1c0c02a8dd500aa048c294884f1201048e2a9804502720574048857317d6048c06e41398a06015442784be80bf20d43c986e500be1b82091c5730aa61b34561839d105a209c1bd87c1106a1e4c37282930b0214d429b8c730792131c08a864505da0bdc62887a90e9a1ed4035805d026e1424090842709420b1421f8bd3091502962b988350f261b941498ca50a6e05ac1f1405f852614d429b816b098e0f8a02ec0a50276048202ac0450aa6140c02f8469012215cc091870300aa2fac3b340558e06060402f80450a0611a404885730aa6037402e882d104e20c441a87930fc21b8437282931a8614d429b8d3b098e05ac2ce82f70e621d34054812100aa04e40e5c46d0b35017638181810246017402f80450a0611a404886cd0aa6097c1c481cb0a3a0874060c3570181072e281812311e90606381812300ba140c47a80450d9a154c57c84368247017402f861b008a140c23480910ae6048c2d7870316660c340c08a3d039609e46f141cb8ae6154c41d88390f0a20a43d386cf04be14d429b8269094604f418881cb12fe217c49c8a9f0445072e2b9839d07a6214c48d89431416088c0e5825a862324d4561894e830323e436681230e062ccc02e805f061a01142818469012215cc2a9818101ba230424f860117d60b1c41d890712421e1418e41818b5e15cc2a98181107220a43d386cf04be14d429b852904d2128c09e884b11fe12e412d85dd0397121c00141819bc636e427d412380ba017c0918b6900ba017c0918afd00ba017c09180450a0611a404885730b3a060438181cb175a03746dd8c89191a20e408788290bc603ca0e5c05d00be048c47c418180be0114281846901221c0c0e58b028247186c022850308d202442b986cd0aa61c0c51e81230302375c260868d0d160c44013885f10ae200442943118b3a154c2b98dd709a21b94594831104be20b439882bf123a253c2fa84ae862316741ce83a3129e248415f83110033071400c44d18ae6154c41c88290f4e1b3c12f8d930a6e09a41c48115027a0e0c14e82510812058417b44c18ae61b8441c88290f4e1b3c2c985350c9a11fc5a784fa80bf1c0c02e80450d9a140c2a984c10b1e10dc30484651846143c02f85ea8983182402284c108ca13dc4438755012219fc087821a8983017402286cd0a06154c2c784378a3a087202ec50300ba03dc04884c1008a1c0c47e81cb886e36ea02ec4c1008a140c06e81cb107213442b9815d00b913466318044898323f452c8b02886f154c56185ad11f101e65ea85c680b7016c37b86b509ee2de202dc079132a27ec26089170e061bdc4e7898500f210dc2c7894900b62f245528b211556257a260c0790a3110de03c899513f601e44ca84370a5223f448b443789a20b3c03c84690dee1ad44ca805b137227042ce89cf182613043988529177a20ec48b89c70dca1c0c21b834b0dad130626084d18c36252451e80e68983186c03c8af3057e2e920fdcc050a0e07ea096c12d070511ce2c0829305ed11b626081a785da35da03cc0e711fa213c30d8c2f12be1b2c1ab8949057e016c18686f714e210dc4c28931139e1dac2e48baf096e27040d38b2080b701e450689170a3213bc02d407980b61bdc381895f086e039c2778af912920afc47e89310dee273c02d8703130a1854365830d04b225cc07b80790b9211cc4e0405b88da077402d446d88da28342cb446d93821bdc4e7895f0b2e23f457c88e1166624c44a48985061a07b415f84b7161226ba222c29b1a4d10f60d9820a885b10bc2e243f584421be40ae8b9e851b0544058422184421bdc5cf40bb817602fc10c4221887a18741fa828d176a03741108c9f085a2bdc09f879f05e22c0221ecbb501ba27f412c842d81a2))) (q (q (ReplayFast.packedGroup 6 0x244087812f8c9a2c7a018c091021e01540148301005a218c4c78031127603cc6ec4003881a000c025c02d005203cc04883f51bc5000e41c882900aa00a418083d30dbe00b407980910d9e1b440a4839f009603dc6d7898b10c626444c48bfb033e15342438baf0006096a025c83910521b4436783890a8227d40978541005a03cc0258940825f03cc0168c5700962024079c4ef012203cc37e805b021e015401686f7008a03dc6d7821b1315048627b81e881fb15cc5de40f38e0603cc277802d02421bf452c805b00aa24ec37b80fc82432ccc18684ef01ee07a4016809100520c0437e805b03fa01544318991131e248c4bb86f7008a36bc10d8b4516be172432b837b10720b2416583a101ff1e9c10c853481e723842778ca701ee00a418086c715f21bf402d81fd00aa218c491893b12ee0afc10a831c805b0244016812f021e017a016c02d03d213c4079402d8e0600a406880ff0c0600b41b040ff8122034437e805b01fe1b3c41388350a5e180c014830114e21bdc0228b39191224e42b98a89043503fe37e854500b5034637e80d100b500b6518835b01e613bc07984f1141e04bc23780290602283c37e805b012207a40878b6301fe079c41687c90442182c09085eb08a600b428a4121812200a418086fd00b6043c15f85fd17c62c6207fc09100520c0402d81e9021e2d8c4168b6108de1e14595802d857e043c0f48545101204844bc890b01fe00b2097c1dd01e5048629187310b3e244a079c0f30233015402f40f380be03cc49d86cd0e0625dc07b81e900520c0436381fd1586209c41a8c89063903ce0798a31124503ce07980d1127503ce109870312ee02444c8802906020b3c079864f1a8e2bd439a8dea81e71c0c4bb80290602218c363898d063a0f4c21040db986635bc3f4847681231c0c04840c18c9a11fc44840af849a1f6431e812e81231bdc37e805b00aa02444bb886301ee07a40fe862300520c041b48045168a3234548883b10721f2441487a70da62b0c1c4839f074224ec0578501131214dc29a8523022a128c4848383053a090c1ab84090e961ecc1758161018e048421280db0916131428a40af8dfa016c02a809101ee07f44bb8029060201145a28a91107220a4561893b0da60e2406880af14b2024407b80c101e502be01488cd0271024601480af027e19fc27784f1012213d43bb8d3702a2045408c86ff0de619ac0228c29169e11e423f8c3f1071046605784f51a6e13c43bb811507120244277813f00b60fd40b981190df201140ce817d169d06763268d4f1b7105f602283f50cfe11fc0be853c82e702bc27a87771a6e054442880af09ea34dc2788b4f0eee054400d808b0daa05cc044813f0052144417282e70d9636642f08a59041d046669b877702a204620beca070dc104fe0e180af89ea02bc279837f09e22fdc0338b6f0d6213bc09f83ed09e201140578091022a288c23f8b9f0a7a1e9c41c8db8827f02bc1bf84f109e605f4014813f067e1bdc04240af89e202bc27a824f13c206743e7846b07d21bf4322419d89ea2784422864d071213bc1e486f700b60fd46fe804482e7093c02c8172815f13cc0ce83a919fe2784057419d89e207a437e805b079200a427a84ef13c20e241d98b750cfe04fc1ff80450dc620e441487a7033a2d3c23f83f50a8a14d20cec05b0c9a1b4209fc6a918c900a60de84f1005104665c6826880531bdc014409d836e0a345b340298052017e37e805a805300a41a28a7318020f9c0de84f5036e2d9c1c38af1075a006a014c05f005206f4179809d056a13bc08781e902321f8c41c41198442375402286e1027e32e204ec1bd1baa1b345ad81bd03d219345b18827106a13bc0de804504420f0202fc029037a183c599819d095d00a601481dd037900a652581bd0c0600a44ff8c18805307a40228473013a2d8c413882d0e6a180c5ca8a8105e60da42c282210f2620d4476854500be11bc2a2839d00520c442c78929023226d22c7c1c50fdd161627781bc88e706f43268849021d0c7637b84da837b1bf402d8055037a1bf402d86f7008a0c745408055124603dc0f481fd168a375449d83231586209c41a8793062206ec6a388f113190c7637b86fd01ee11cc18e804500b601540fe8b45008a01542c2861b1b5e2a145c7837a863b1bf418e805a88e70da407b8a810dfa016c02a8045056e2644491886303d207f418e81191baa24ea18ec055037b1c0c4bb411995860e74191882706f620d43c98687063a14dc29a831108e6046424381bd061d162e61084728b0b182456f42e3831a0f5c2084029804e00a4171415d83d20574521456f81ba25c226dc04513990866243848104310fde62c86490c86296c26d83f6866b094458942b9801e2acc15c42b3867a003c55982b2832b295c163819500120cd22b5c71d080203b42c586a08ac7033c67242fd858a0bf22a4c3df18911486623868f049a110a09ac565026914660a8801a8123024460442a589f6081412782a507ed143e1fb828d851a0e1a04ac3430fd501461268247012a00542468b0d00a10fa61f4885c8a0f196412844e9813208d20bcc59d14f2123a055c0ab02f2032630f80c882f3065c0bc42d98b7a0b6436844d187a20bda263c3530c322f92260c28d070107a604889ad0982301c0f444c1812214844d644a187f6) (ReplayFast.packedGroup 6 0x19e0338970818327f406080ed0496330c325877508c2100418540c1881a13bc0578819105207945e640af881a31a2039c66310a2026c34989fd0182284406886b90d7a1aec057807309de118427c845080e71a4c50889fd07fa0054378824d054e01cc325820d086610bc07140c1846a0304001809b136e1a4c4fe80df0b3a26fc50886b9015f02bc553801481bf000c37a89cb13fa07a43268b63104e1e4c5cd866310a21a4c58c80c10d7603444ae82bf128e2c3c06f86f107fa039431f846109c503961c281150a7611fc32540df88861bbc5b540d18d1e14840ba84428183000c37a89cb13fa2e6c0f486930a3e030408c40b5800602d469240c588fe14e2060ca230182325205ac6fb0a4e080c4bb40a38006028c4ae8319130502ce64a84fa8137197c04d8003163e21c204dc0030d26197c320809b0722274430889fd0df602cc25584cf085a1262059c6c1052a09b415e804908f611f423086d4813b000c4fe81e90a3e272c5cd85348137197c3ac40678d2627f403380ed0496118422e84010de20c2c221829b00e5019e00180fb13fa07a434986fb13060bcc4d0851f13a20e444db80670dea1bc44e5840117360e3451f84bd09d620b441387c915ce1e4c29a853708fe047408f85db08a6118c4df859d0a2a1cc406f82c10522251c2fa804f125d019e00189fd0df6260c03380b7019e251c1c582c101361bd428d40678006019c1c886fb1306000c49789b713fa07a437a86ef13960e3451f882d0e6a20944a3833d1a0a28d2033c34700cd026e00186fb061a20dc497827f00cf187c024811080cb1fa422c4055821e2d8a01dc3fb13fa00ec04480550616080414d8381070e02d40a8813280ab00ec04683fb13fa143c12484fb007627f404683fb0a1e0a7c0a4403b80060fec0338383071200ec4fe8055020e019411c809d01a2026c4e589b7156e24bc09f86d10cfe20b434787e9088603142f781db1a16299a04dc9fd07f600ec02a809d0136019c1c18389020e08e406880e5067a02cc347867f0d3e005407881730a01039600189fd07f600ec02a809d0136019c1c1841b00ca0d9c058c0ed0469019e4fe83fb0076015404e809b020e01940da824501a205ec058815319ba019c22b814f19ae33b434f868f088602cc2698501068614442df84390be208d400189cb138a26dc6aa8d2e80cb01940728a6e80cb0fec647834701661a3c33f89fd013a041c11c81b501a20e2403280f10a0204fc0b9c1711022169c2928a1b122504fe00189cb138a286c4db40e587f6323c1a380b30d1e27f404e8107036a05ec032c69f19b901560bb8065098100ee01d83fb01a20c1419d8aa3061607dc0b98227045601544f18443094204fc072417388ae2dfc701405580062a8c1fd8305068e0cec18581ff061a03441b482f313fa07a4347867f0d3e00540b08055021e2d8c416871902fa35540b9417d8d9222842f9842680ab26e402a89c082e7000c4fe81e90dbe272c4e289b7156e26fc4c18b9b122a1b4450d8193105e04040cd828b09fa0f9202fc6fb04ee1b0201dc00307f60c14186830b03ce03444fe81e902e6082c4de81b716ce017c1c3838902fe1a3c33f803b138a26dc4df892f0b2217d43f9882c807726f45c18cd31032207c41487f50bb200ec4e0417387f62d5427d811989ea04e2068c3fb01a20c2c08c8b67188e29bc14d8b7f0052172c21880b4827f134c36041398006274208cc3fb01a20c2c08c81b705360df40bb411987f60e1c0a880d1061619cc08c8139027e110c2958070827f034410084fa82730fec185813f02720a8c0a4c3c30d1d04fe1fd8387061627f40d9805f02fe14ac2e3413984161a6469685fb0d1e13744f185ec8233000c1fd830506160d1c0fb84fb111103461fd89fd01a20a341c040d181a20fec4fe8065053e1a3c28b83c280cb05dc1298065016103461fd89fd020e0924068410795e2017a068c0d101da03de27780dd800621c2068c3fb13fa027404d80d10d1e000c44489d1020e0774359843481a327f41fd809d0136060c221801501ea041c3088b9680bf0e0428c838680b70b1410c4055800619fc4e5830506160c3451540518c860144320404b800621ec4b889c5023e046c10c40458006158c1b140038e06000a016c38f0a79000e37b800301ba00b412c80450dfa016c02a800301ba00b4025893b12ee02e41e688391412085c0f484f70441012e540804b141e011437e805f00b5012e37e805b01a21bdc022804b11fa2a0402fc4ef005a000c06e83f508de017c57f40f3817234aa025c6f7005a012a068c6fd00b6015400180dd0d8e11a40fe897703d2200c18e409193fa07a2016c0d117fa00b42348dd50dfa016c0488055178d00b66ea80d117fa296427786fd00b61bdc1fa80450006127c4528df30059024602d80550006037468b8a6880bf02e441c404b80062c42016c00301ba0c04163887d177e2f7c43c40038e06012c001802d04f2017a025c703005a2c24001893903d21bf402d8055000625dc016897f0122260407986f70c36011454a86810436289421a810e805306d466d400382321bf4048800300b600a4016899101ee03cc37b80451b5e0adc0fe8c3280531bf402d8091000616bc087802906021bdc0228c8d006313c40f440038d8e0c7402f840d009620ec3c280030062)) (q (ReplayFast.packedGroup 6 0x14d43e987d70e6a1c7c5728284805b136c2b9864d0dca20e442087a70e3e00b45198c98805b044408c80b3005a012e059817f02ea0e640a4402d8ae6139c12882f705c62b8c29a400f859a136c0888321059a136c08883cd06d215cc2d781bd021a194c328859f023219343c787a70236003c317804b0a8214cc36e838906e5003e16684db0ae6046408686510ca6046c2e687a706d216bc0de859f0c9a18ec29a823d047e15042a3802d0a7a1b741288425023a0dac17b8327097a003c0f484ba82371e9c2b986870d12189c08d854704a20bdc08e853c809714dc0258c6c82371a1c34486270a72047408d8208864f136c088856f079a167c05982c1064e1e3c1b7862918d90c9e26d81110ade0c8641c8adc859b16bc37a81bc809715bc166804a863b1e9c18e84870a690c763d387cd0a6e0b341c74319867a037218bc5ff08ca232427d42278166149c113416d816605b429384ef12750c46405825e8603276c082831702910b9e1028a4c85430264150871c80030b0c00040378bfe00da028cc9500a10b962978566803714bc00d41338a5e04ca0f4c52f0939035606a81e8825704ac0f442dd8aba07a215ec55f03d10ae624a81e8856f160c0f442b5892e07a2015c49103d1000600083e0802700ac00942ab9b260efa01cc605007103c65f480b4817703c409c4027804e02ea153c33d100d024e1f5809280fb183403e42a380d20ec214fc02b07b50a6e5e680de852b0fbc6594291867a0ae204ac3f101290a36306834085170ce46b5427f8d361f420ecc61903b10346068813884f319a46a842779876037a136cd1301ad09a667e807284a7358c05a424d99ce136a125c321013509264508072848b0fcc0a4422b8a7e07a2110c221064e0cb44838ba3041e08a60378234844f2c7c49d422192720ccc4808ba3041e01bc0b642159292037c193898482c706a40b140619172018441c400380062ea2109c0030b41083e00189d8841b000c282420b8006147a100c0030b2107fe00185868207000c08141fd80061392041c003010507960018c2683b7000c3db41b1800606c20e1c0030c5506f60018ab6833b000c6c44189800636920c2c0031a89060e0018d5482ff000c4eb417d800630b20bdc00319f505de00183628103000c0404175800620da0b9c00317f105b6001888082a3000c444414f80062aea0a4c003125d0466001887a8223000c4c1410d80062712082c00312b90396001870481bf000c4e540d78006268205ac003132502ce0018946815f000c48a409b800626fa039c003136d019e0018c9b008b000c057804513a1017e29a853b02da32c2022c0af00ce1bd405a8693008a08d40018641092611fc00f89fd139602740398b9b0ea601441fe88310f29011600180af00be019c37a80b5081a026c34989fd008a02cc11a89cb136e24bc4a38b9b0556037c4ae8c95078a0fec1058a028167000c0578889000601144fe809b0dea02d402f80af0166103434980d7139626dc6aa894717361674369882d0e620b04082856f068e187c02481110d1d035e0578234808b026c37a80b5015e019c349804501a3000c0278888808b000c4fe840d046a272c5cd8889008a0e2436988270f2630e404e404590fe13fc02240b3800608d44df40af8d26019c059800301ca034402f86f5016a103404d8107015e2cd44ec80d7137227042f9859d18e9035e001840d13b227f40f48d1d0182151451f87830f3e20b439a810d12da25644a18d8115aa200406b89ee821b000c20689d91a3a135459a85f312d632dc4ab88a105ba2b5408080d7816e035c0c4810c815f052404d86f5016a103402f80d101ca041c4fe81e9023202bc40c8829027e16744b98da312bd052604d86f5016a017c06880e5020e27f40f48119015e206441485450ec636ac04d86f5016a017c06880e5020e27f40f48119015e206441485450ec635fc02780d0827f27042a28d8e815f02bc094c52d0a4e2444027898e815f10342f980af197504664dc896b12ae22743b1831b105a0f2c38c890f015f013c057410789de03c600180f0820b000c2068d550da620b44a389bf0b3a37a44ae40e5800627f437a809b136e034402f80b501ca000c4e58b9b09de000c4b88763104e26fc2ce858701e301bc43840e580ce1a4c05940d18d262bbc06840df8006103406f8947129224dc6698ba31649037e001840d01be33c441687350e32038c4db8b0712e1038e6698ce881bf000c4e5897313721dfc49840d18006017c37a80b5081a026c34989fd08861bc4068846107fa100461680df0be213bc0fe80e3030a36aa071c0030209037e34980d100ce02d420689fd01be330c03484ab1569037e34980670c810346001869300ce02d420684fb192a0344277824b01da21c2068c4430de21014125405f80ce03443ec8693025227f43e88b0b0c0a2d241fe86d519862054255805f04520d52068c06702521a4c32189fd16161dd40348cc31691030641489fd03d2347451f4073800627f44e5897117360274286876280cf27f4332807300ce1ae431e8c190eea287a033c0030182222400189fd01361bd432680730182034411a806681a308d400189cb136e26fc5cd81030b3a2c62060c00300e61994331864d0dea02d404d869313fa07a407b80c1139626dc4df8b630b3a209c2c3800300e6) (ReplayFast.packedGroup 6 0x43400781e70366171c2f880e909bd003e00080730c9a140c09c8093001e026c08686110342136c08c81d30b8a171c22581cf03aa01ac0598259026e0afc162856f020a03b418583c91abe00bc35082b7107215b42a180fe801f136c2818139001e0004039810d0c9a02240388093862e2f5a038c6110222193404d802f10821c7c5ee830d012603b403883068127083c26383008113184409c83c9030a03b4038830a80b71b343618a65006f0afc2b7803b020900a619e8a4e801f0004039864d001e006c014856f02060b0405984c3068604e438e80990c2200dc57681a2805300a408282bf01660004039800f069e2c745a640298036003c0d58138804f0afc082401b8002004e0978072801f046c06e400b8ae6284c37040018b5e06f4380800b001e000408682cd09b616bc0de86530ca2167c08c864d0222016c00d82bf05860b140828029107620e442087c10e6a173438f801305ae0b4c05f802705c6103c12e824306ee1db412b851d0c76035c24381208027140c00985430059004e08885030a52142405781390b72004c0378175029100a61678111023200bc3718b3d14ae1b9408b802901361a240c6857304861d341a88157017e0e6c092814b0f3d006e326810d0ca2194c2d781bd059a0004007800b00b60444281856f09b602cc64c80ad003603743cd80b70c9a32642a085030b5e0cf41a98109020a0524044801f1432024c41d8a6d1912048406b40938a061f045738509027216dc597809b0c0a071a044c503012d00a637186890125006e2b780b3076a140c04480290632006c0a981150a82044426d8105018e01ac15e857314263222063c1d7018d006e0a9801b03a20af403540c782a616bc28181e100d20b9406a84f9027102b6007856f0b5e06f43268c99076a0b34000850305d20bac0ad80890052034c056806b057a04cc00d80c680530e1414e8028815b0ba428181d1012f13ec09c4093967a295c17b4089811200a4049405b8ade136c2d7810d07920614064805b016632641da833d16e229540a982e905d616ec01481b50522022405681330579016e08883d707aa0f24281811905860b1409c80ed17322f2c1858149061a079c0e280970d0e15e4370883b10721f0439a85cd00b6155405f80130a11025e0e280fb05da07f4391843b004a0a6459f809a80b70974121876d05f209042418a1680170b3426d805b013616bc0de800f021a194c2cf8731107600bc26d810d0136000c5de85790af615dc2cf87cd0fe21cc43ff80fd0e0204441e983d505ee0bbc3b487b1012e09040d4800b0882297204bc2f70f6a167c50b8ac7001610a44628a5d0bea07ca02dc5af037a003c2b78001021a0b3426d859f012e15cc02d84fb0c0a11940068b4904fe17ac2568adf0cfe11146368093075e061204bc0970001055e08880b302321b8c52b81170cfe1a240c68243009635ca08bcb3d06ee1b8a074c5730241003e2d781bd021a194c16680010ca21c0426d810d0b3e0464088800f012d032628180dc812f048402dc503027100b60908138801f15cc10b8543063a20e2004c51d01ad00062d781bd0e0202d401885af037a02d408682cd0ca61944326800f005a002402d817f0502005426d857302220f5437388390f4e02d408b88410e3e20ec2b7810d0b3e02bc00081a519320ed4649885504de024a000c0af050200542b78111016a043408c819d039603a40598001061a05d4184814903ee0d940e0405b89b615cc08883d50dce20e43d388410e3e20ec2b780b50b3e0464045817f015e069c0e580b300020c340ba814901920ee40ab86dc80031cd42cf800109ce09c43a8805b012d072e1da887e834f02bc05a84db010a069464c83b519260f745b841a5820a15cc0888aab016505fe07d811b89de054208bc4db0ae60f5437388390f4e20ec2b7810d023215042a38c9904e202cc3a885470b3e025c622805b80b61cc204bc0750a7a0bc43984009805a16bc0de80b5001e15bc16684db0ae6044408686530ca2167c08c864d012e1214370883b10721cd42e6863b022e15042a386dd193209c412e838901661d0c3b6824100120b0c0d282db05c20c940614117821a12142b986e1162a20e204bc02d016a003c2b782cd09b615cc08885af037a043432986510232193408d809b0f0220e442087a70e3e05fc0c6867b066a025c3dc811705d906360c8818d041105fe08881190a82151c36e8c9904ba09441c480b30ee60bdc1eb818d05c6104c0ba82ae823716bc0de800f0ade0b3426d85730222043432986510c9a046c0bf8191034e0f5c15487bd09b6025c33d41a78222064426d85730dce20e441f87a70fc2166c0d384db0ae6045e08b853682ff193408d85730222046412882f707ae1b9c41f87e10775046e2b98111023215042a386dd193209441c482f702c20f5c0c6869d0dce012c56d402d8b5e06f405a800f0ade0b3426d85730222043432986510232193433f868700061a24313802d023605fc29c85410a8e1b9436e8c9904a221041c4804b05ee1c7c171417f8ae61e9c4ef411b8c4e136c3448573022204641eb83770486151c0c885390f4e1f7441c81ca805b043431382cd09b61a2400186870cfe16bc0de80b5001e15bc2b981110ca6194408c8115005a0f241eb8a5506ee02cc02587710486151c0c8839b0276)))) (q (q (ReplayFast.packedGroup 6 0x4143728bad155620e441f856f01661e9c2e6803303c61f841da83c70a6e14d408a8487090a0e14187823907761a2431b409f80b6107402d856100b6337c0a3805b026e149c04f81311246045c05d8950828f016c2b0813700b6340c2938817106a1b843c08a910cfe016c4c7814712a104c64c6898f1b5e17cc5208a29066204c44a84117952220ec38c809f022e248a0a5c05b0059051e09a8234826f15cc0908234826b119457084fa8267061437141318176248a026c331009904be15982a70cf2112c17f412d99b236dc1988c0e811f32a42f2808f08be04c2095c57f098a14d2085c41504c2104207cc1190fce298462082df069216240fe40c5902e19fc6554085876a031404284fb049e12ca062c3b50549021656584fb010a093c258405b852e016a043c2c305f9016e37a81b1018a016c01884ef09ea080c08880b300e615bc04380d7079a0b0412c8baf0b3a026c30681f9183103162778147185213d4018805b04060444059807301f236e412788390cc203143d38b4f08d6041423f8d5f0a7a045469b40f980b630a410180730166044408c803109ea06842818001021a0794555810501f2026c0018781177a20ec41c82c50fd2173422c86370c6a052411c848703ee06e417c81bb0f52363207cc05b1852080c08880b300620794555810509ea04d400f820504fe18140f485e709760edc6ed40c58cc22aac0a789b0810f044426d80b301ae15bc0f282c104c5016e2778235010e016c08d80cf021621fa02dc12b020a044437a866109b6016c06780f90a820b7442a85650db616ac6448573029220ec41c87850f4e03142b781890d2233241378176818b091c15184b3022a0314627412b82561bd426d412b820a04441e9844f03ca04ac2a082dd10aa32242b988390f4e13bc06b8523175e02bc29b8103019e0454151412b8222041427780d7152620ec3f48523015e033c000844f00e604ac35c86d90d62013c27a8c930a2205240dd81b30872170c2f385f5013504ae27780d70a4602bc07cc0cf01f235ea093c4ef09ea013c0fb812682130c044ee811081ff15cc52040f5879e1342075c36d0a6d031e1e686e9018e20e411d85cd1c01022e1f3820506060c2c1a180f48113053c321407d8c7218dc34384888083187c117402f8a962c6200dc20f01d60224106820f057603ac017801b011601f430f806d0082026c0fa85a504ea0432045c0eb041e083400d802f011601f404d408b841a022c07f850b027103fe2e780eb0166042415f8731107620b4107820d00361bec12682bb02320c3413480490c3e010454e828104aa2df46c98ca501fd04961ef868d03e2107a07fc25105ee2eac5bb408b841a083c15d802f003601f430f806b80da01040fa84fa805702e465a401d8c3e0764285806b0332007200ac7d9192a190415c82b500560fa400a83ab025901f603e808b01fd00be107820d00360c3401782bb0092187c54e827b046d006e0848b53003602ca08bc00d0271044e3f3882905b103ae084831502d900be106802f0a16094a03fc67303320eb41a5402f805e1474092826c803b012459680eb0226005400e815900fd00be0178109041a083c18680b3057e0c4c057812b049a0aec33786730ce2197c06f81990266084c057864d022e0fa42b780b919421dbc41c882d0c661b8a08bc199057619342118389075a1ac43688dfd0ade209c2b6820b0ede20d408b82390dc60054637800281d703ac596412b8df6083a08bc197159203ac13e8283030d00be326820f0cde19cc338865f0df60934109820d0c26083c15d808d021200bc5a983151292045c5538040822f083c0cc824d011a022c084830d127a045c41c88290d9e1b4433e85410712094c0af842308161f8c095411794da2a841e489370756108a017c30d0166037c15f8313015e066408b8133025e0adc553809b000600bc2d28a9b1072067c2a080b908fe08ac095856e82670f241ec8423075615ba097c20b01ae1b946fe883907120e4c414851d0ade1b3c05a812b0a82057a08bc57308e2086a084c11709de042408241259b86042200ecc8b0039045e11a81048213149c12940ff8c3e0aec04684eb0832010207ec2cf0656091207dc61903ba012421a40d392be00ec4b940c9840e34c418240c7879a1ba441c87a7078e0c72038c3df05d9006e18980ae80272c746ae85308003000400d86fb09b500060008013001d016e0bf80ae801f006c26d807102720004007801b09b6016c06380730c2202cc086801b09b6024402d800f000201cc06480d301ba03be19e8aed054d034e059840300e5032632b80b50222026c2d281190e721f3418887530f060e241d08551019232fc06e40c9820a02d42a1811902920c040f680ef05ea0f4417684a90ae1031e04880b50222043404d85a5073a0c4202dc00100e619340ee80b680370004039864d0036016c05bc093027102b62e385c503be12d436d82e502a60e12044c70101bd016e086800f01361694398883b16be05743c0401b8002016c00d809a80b700c42b9810d001e2ef200dc1dd00e5003e00d84ef001e037200dc151001f003c00d80b4801f0004039864d0a0604e4007805b020a0afc05980798c2201e202dc5030272016c01480b280b7016c038c6f501bd003e281813909f6136c326800100e6140c09c80930136) (q (ReplayFast.packedGroup 6 0x1b8c2bc8070805702e43c1802b0ba62bea0abcde9020901de03b818b066a166a06dc7df1076329414980da82a720b441387e91ade0524146899d0209053e3c98375029b05ac29b400b80160852033c00b00cd04fe005813e81cf002c073409d8016027201dc00b0075001e00580068297002c100414780160cba0a1c00b03b504ee005817c826f002c68341338016271a097c00b12bd037e00580de822f002c4c2411580162652085c00b138103fe00589ce81f3002c4dc40f1801624c2074c00b12e503963c084df10720a2469c40d98b3a0b0405c83930056126c3f8883901b229e4568828f18e206fc0f9405f84e21d4412d85730b3a017c3ee87f1107229e414780db8dca0cd40b282f680bf1eac2ce87cd0f4e29843f3805f05ae0b543be8b7a80f7002c2ce80b301be04642b782c101720e4c3f8883914f20a3c638807b05ee1db406d80e390161b4206dc3930582196c0698b7d0ab2209c52287790f1a04ec6ca40d38cb6141a064c4ef0019031e5618545006102962a280a4818b17cc3648817106a207c3fa828f103212942ce87e71052030c410871f018a059c1eb8bf30466042a062c5f30b3a29e4147817900f60e843b9814309a9030e32d86d104ca16f205fc00b04ed02ee0058819102e1f346cb82bf01a502b600580e4802b193400a810e80d716c46b840278406003200cc00b05350036005800d01be02cc05a80270df6003426d8019003602ec05940198016003406f80b501660064013c11100ce00040f28027012200dc01740278016003408880df016602d42a98ac3105a14a40578827106a1fa4033810d000201cc26d80270136000c22c8dcf0266052403780d6804f003405980b50c0a04e40568adf004d006637d800b001a02cc05a80dd0272028420680df00e6136c056809b0176041400c81490c3e0aec03540198b3a361400c40bb8272037405481ab00a615ba056c00b01be154c5e4800103ca2c62006c00d0442006c293893b01fa02a606e845b027100360058527127626344ca8139001a265c04880450dd61514087898f0be61c22006c00b027203744ca8863001a263c2f986c91032207c40b882901721fd441a866d18862df44828ca5091e27a459e8951035625da006c00b02722654431800d05322f2409089231836264407485450bf2036a00ac6910029028616082bf0ade06ac082403780160b0401b409f874a156c05f8a44811300d406e400b8e02002a043c3f101910216150843d01310196114889480bb06ac11a405b8a4e053201ec5430079002e37a800a801f041415f87cc8017016c00586610296003c02e80850222136c05a80b30ae614a4057813901da2f24037809b04b205242b78175010e0194039408782320714043883b10721fa40fd40878bea07143bd85810dca30842c5821d079203e4391830b0ebe0094547408580ba003c0a5800b0cc2016c09c841d01762f2412c8905010a019630880ad00c9021606e813901da02ec2b0852d0442334c071881f102e1c6c41a85810ae6292429380ff05260f2449d898d1246263c34582ef06161c940f38025043d019660f8b1d076d0176007814b0016198402d805d09b615cc06e813901321c740f383c9179201bc04d82a7029204bc37281b700e620ec04486430bea2b9c567405d80b6107402d8561001e016c02e83310176305a02ec00f0016016c06e813901760cf4076871d01320a6436b8b57080e04bc48281b717060314258400f8296016c02e801b001e046408884db016a041405985730a86322415f852906f22aac41c851d096e06b43d385350a6e10ac0538169063e1d24070400f80b6107402d856100ba006c005800f0296198402d852d0272306c11380930c2237442e281bb088e149c15f83d310c604dc4c784b7107620e442088751aa607bc39a871f16822a1c27380a10302030a02ec0650016003c1b4805c80cb002c007866100b604e44828cc709ae0fda007c14b0016198402d808500ca003c08884db016a01cc08285730a862b745d680871071003e007841c812f306c18d8560801f0da409c8bc90a4e003a042c0850222136c05a8073020a02cc64485730a8620e455580878f4e053c61c8534810b10742b98139183615845e48087152101960a5800b00b6019408884db016a04142b785730a8632241da88390f4e14dc08a89e1012d019602d890500b61074005814b00b604e40428065010f20ec03ac71918d10196293813680bb1844112400f92ee25444c780f107a60c6c40c8817104220d4336871f12ca2c6c45c8b431542269463884cd032a0bb404f400b80b601942d7866f028e046408884db016a003c08680b701ba04e404d80030b4a052c2b9854316be045c0638bbd107620e441f806f00161f043d385cd0fc204bc0548535078e13f431b80b3090e06bc043829f061e1d3c28483bb00ea01720a3c0650cde016c0a5814701ba04e420e80bb012604bc1108527124636bc4c785f701fd051e0a580650cde016c293841d01ba04e404989771b5e263c5fd89510ae628a42fb892309922aac113413792ee32244a841318bee248a04fc1930ee2042a032c05b013e003c08681e500e6052c06e813909b615cc08b806f02920a6404d85f502622d7c0598065107504c638e80990792079c6f786e4822f016c05a854309b615cc0888119030a) (ReplayFast.packedGroup 6 0x1a9403783c9041637f2006c6fb004a003c00e801b051a09140598329015e0c3400685fb002a15bc04a85d505ce1a6c6b284671a590056012800f003a006c14680b300a6136a006c02509b6003c00e801b051a09140598329015e037c186800d00e605cc0e280610ade06ac04a8c010baa1a6c1028d65002a119c06c85e5021a17c45ed89ed00a1009600e800f00360a3407e816c803b003c00d816d003a009411081750222052419280af00de00aa00ec01d02da0114048800f137a0094110800b00aa00dc40540258df6007600e8151015a009c00e8025001e006c186802b04b215bc1f3807f163e04e2015c0fb0271009e00e8025013601cc006820b01ae136c05980df004e04440c180f30ade00ac0868de71b9d00ae1e088391052031a013c0730b3a003426d80b30232037c007801b0156091412c85f50ade009c0a3810d02260d72013c40d0b3a0bcc01880d90a8a029432c865b104e2df402f86d301b60b443984025846a0076007801b061a007405980c9004e02bc19483250292044415d802509f5009e00e80b3001e006c26d80df061a13bc05a8553004e0444033800100062e1454d402789b606ac2b7845b00a500960fb858c803b007407b401188ba11841f88010803b13bc560800f0036088422d80fc802f20a41cb8c7102f1003e007801d005600743758016803b007406f805b0306005c0228001021a05b401b809b0b4a038a00ec235002e1bac11a80f7002e016c0b68045004e0094013801d00b6005c0b68045012213bc6818c1b0ac20afc1ce8d21009b169418889230a8a17dc26a4027801e009c2858070804f092c00e805b002e01140138d030b4a306c2b0801702da0afc04885450245007600b805b02da0114037801d004b045c099810b01e2169405d804c803b01bc00b8045007605b404880c11032007401284ef1a410096277802480b71bec00b402b83ba04e2012c3930a8a149c09884d48047129c370401d92c625b4026891e802f02b4015805b003a02d426d857301be15140598017001e008c012810d000201b433e821b0fc6226416182c5104e1a1c3448839090e07f43c9814d0dc9008e02d801d016a00ac26d80b3001e005c0358023020a0afc036865f016d01b62b980df021a000410d802f0c622262035c4db0ae6037c2a280b30b9e15bc0bd8393141229944138143029e189415d80b301be003c2fd856f0386203c05e81bb082e02ba031c67f0435016e02d801d00e1016e00b800f003a00ac09c841d1846024c33f845480570074016402584ce077c5ec401d801e077400bc00f00d6007412c802b01be02cc26d80b50aa6005c088818300ce0004001821b02ba0dea00bc56f016a046406f81390a52037428e80a10356005c41c882900b6000433e4017820a037c2a981490136046400b810d0002169458c401796ee32940f6809f081a154c02d875f0f06282c59583df05da0a1c39187710e920094070826b17c2029c52283a30242090c2b980170dc21744398405b8c4616bc41487a7024215cc111402b80d6107400785af00d60074015852712760454431898f12ee248c1ce804d0bee206440b882109aa20a441a871f0ab2155c2ca859916961e0447284b8805701ac20e806b003a0964293893b131e259449185f70d92207c40b871b106a19b465289230bee0454206813901ba14b40d589511aa615244f4806305da0ac464b401d80d600ac06f84db016a154c00e81110306019c2948001000602bc54d837b079206145cc820a803b003c15d8613027203741ac806d082e012405481b30422023400e844b06a900ae035841d015a01ac02d806b1582241401580718a4e0452015c5270172263c40c86c9005602a44a8406b8406003c26d80df072200040ad40278a16003e01380df001e02442a280b3008a00040f280371631003e00780ac80bf310c6c98b7d04a1003e02f80270192082c26d80b300e6037c08c800d00e201842b7801501b204340f2807b107620e43f488290b9a052c6218d9316fa0e2402b87ad00d61704007800d0a060f9c1c082390efa18e203dc027001a037c26d80c9041602cc02f807100c215bc00a80d903ca043437282930dc219fc343807b105a055c2b785f1081a0bcc1f181610116023a03dc4db0416003406f80610ade00540ac407181ae082c26d807301be0464281809b0b3a01c4000810d0006373c619883b1072155c2ac87e9105217340a58c43143a015c03587ad1b1901c603d856f0bea05242ce820b09b60f0441c8071001d01ee2fa814909b6037c015810500e302ac0a8405f804e032410584db016601cc06f800d00be01842b7801501b204340f2815300a301cc05980df001a005406c810d03ca052c028883b10721fa46b88bda80a3037c0398d930166003400a80d9021a237408c8b7d04861ecc5b1814b0712079437286e100e20f24116810502c20a34468808b02920e0406a8d6f047210943f287fb00f9005606f864d00020054348854500a2190423f85350f4e1d4c41c88310dca1b4c1e483890705018626d80b301be018412c828d0209017e05980df013601ec02f80d902b7000c10d803081b303640accb630061017e000805f01b3209c41a83c080bf037c08c8b7d01a6196432d83690a0600c42a2805f0da501ee05980df0ade01ec327868101b101c65bb822d0dc2))) (q (q (ReplayFast.packedGroup 6 0xc0114007800a00ac26d800b002a006c0098006803700ac002800b09b600541c88006802b0004001821a8027184458e808700e20372005c0ad0062048455e4007805600140058111000e01cc00d80d709b600742be80b50a960052003c005005600d400d80d709b600742be801306d2002c088809b00e616742818007021a000400180410f022ef42a7854d107620e43f488290b9a333c01086370c6a015c3ad876d035e121c3d680e5008e17d402e85c0800f023c002802b00e6136c0a480d70a8a0544013800700d619fc1c48b16800f00140a4807300be009c035806500b6001a013c005006a044426d830d009e04140c28a9315d20bea00ec0310272006e01580050016044403984db024215142b9801580ce0102009c005001604442b78067000a00ac26d8001000632ba005c02b006a0014016840d00e6136c04d85450ae6002c1b48059002602d401e87bf104e1f6c33e8d9304be196c00a8141028a04f406e81390b36142429b81ab0b6e1e9c082812510722ddc236401380f2046a005c005005601cc016854509b615cc0208013010602a406e813900c201bc040800b01121a5400d81b700da211a009c00509b600b42b980130106001401581490ade136c2b98545013601cc2ce8027015e007403f80d7071228fc41688270e6220d43c980eb14d9009e002802b00e617d42b785730a8a167401b821b0dc220ec41c8ae70f4e07ac2eb812b004d00de002802b0ade15cc2a2868b0d1a009c002802b00e615cc2a2859d16c61f8c41388390f2600dc3724027800a00ac01a80730cb619640288839107e20a43f0839700ee009a028c02b006a196432d8c710dca11b415583371062063c531401380560014039802d0a8a136c2b980410106004c0474041800a00ac26d810d000630ca009c07b0cc601a402882bb052a004c34a848d0c8e15a4020404b89de023a016c031005900d600281188057001406f402781a60bda002c203000a0372007c4bf05dd00360468074800b08d40068235004e012c007804b09de00d400285270055002e042800a811f0344005408d8196002a045c0cd00150226153800a810f09e400540819036002a03fc87f001501f651a800a80f7207400540438086002a00ac015074d01e669a800a80eb33b400540719ab6002a037c099001501b61de800a80d7315400540659056002a030c3390015017e067800a80bb00540e4405b8766002a02cc3a9001501560ea800a80a707340054051869a002a027c33d001501361a9800a80230d3c0054005804e0244002804b0a8a0044022803b006a2774384864d001601e4025c04b017e0034025c23500961bac013404b804e0114008800500760244101810f16c601d441640358992002a015c9230bee263a013c0ad0023002c002805d0069001600880dd000a00ac00880a3087e0c34013401180560044002830d009e01344ee804b149e04b2025c00b000a012c027c02b0022001402689dd009e00cc096404f80160134002802b13ba0c340678a351056074411884e8809b002c002802b00ca013c04b402b80562252025c30d0b5100ae005802b006900fe027800a8057002c00880b1148d004605680110469006600c84f48023002c008802a8033002c0fc8606802302b411a8011000a0c34043869b02690046056801101ce004400c800b007e00d400e80be8023004411a40418eea0102013c1270015004e0058d3105150046008802b001500460088027002603da013c02701ed00de0758720804f002c002830d003a026438e80ed10360214350841d0792136427082e90ada09cc1c481471bf90046005861f002202a440e84ed089211d2012cd5d0015001601280050dd608d2012c0ad0016001410180890072037200bc00b089a033c28884f507f201646294005804a039c0138017004a001409d80bf006715ac0054027804a039c012800b009e01c2012c895004e005c0128005008a08d40058005012213bc0148d21099217dc48f8921125a24741c682c70099009e11a802701ed00a6014800a804f002c01284c90c22005c11a800b000a02443648819105204fc40b866d09de03bc2938da71209004e005801300690096002804500160014048802519a6009c2f98128804f002c2938249009e2632012c10f0a8a1c2200bc6fb000b02b400282348027002c19c8611002500166e1801700160224005800501ba002c19c84ca80370ba40054017846a13bc66f8027004a00dc24f84ef002e270c4cb8975130e25842ce85f3071a0b1c18886c91032205c4108bf30fce20a43c780330cda1c7c0618acd06de0dc40b18b9c802f13bc6908027004a00dc00d85f30d92206440f88170fce20a43fa88350f2e0e5400b401b893e25b442d8963129a17cc00d86c91b0610dc40c881f102e2fcc3fa883502de05e2012c0270a26009201bc00b004e00ae2778088804f13bc03884ef19be13bc20e810719a62e0c40c87e70f2e205c40f87f509de24146908829072a20d400b4025821603a407f80f9025e04dc2f986c91032205c41a866d0dc631c42968194803b002c0428a34803725b442d8975018a25aa00ac2cf0015003e2ff84fb1846119455c86ad08862e4a006c5130a4e05c408a400b803a173c007801b001a088400581110306012c0598323064a1a4434c869d02920204057800109b6) (ReplayFast.packedGroup 4 0x1c08280790ade000c26d8009006215142b988b9107220a43f186d30b2619341c4869109fe022a004c00300220062003c0390007001c0018151002e04e2001c4ef01ba00140018091008a043400080090026001c30884fb00aa2c740064009800613bc003802901b9001e0058139000a00ac01a80150012041400180450002026c0398007001602d4048810d0a8a1b3c417819b09fa20b457387e9104e0444289801b0aea00740a485f51a52303400788e8803b001400180450002001c005861f012204340048013009a012427d801f00a62b6411b80430d6e28440aa401b805600d42d2802f05960b242a286cf105e066c27e88310fc2209c3c9882d15ce22641e38487061e1ebc1dd84410d0a07c42ef4009800a000c00580b5002a00cc004401581ba002e0158035000a000c02280010122026c0868545000e1b3c417819b09fa20c43f088270f2620b4573807302221694005810509de035c105809d1632148c240848705920b2c057830f007e0eec0a485f5157d004e002802b0136151436788270b4a07fa005c02b006a001400180450002024404d810d0a8a1b3c417819b09fa209c3c980730b4a00ec2b784ef01ae082c04e8a8b06be121c2d1811d023e1a140fe40078df6000e002802b000e044400d80b50016136c03385730002)) (q (ReplayFast.packedGroup 3 0x240828007016a00b42a5807300062f2437d810d03ca136c665802f0ae6086c41382cb059222443448687106a121c5bb81fc801f0014015802d00061bac5f7806309b500360028001000e000c5e4813880130024005c0070271002614c8002800f000c0ee811b000a00d40158007022200240488045021a00040f2800b007604142a28b63104e20cc3c9871f0096052408484ef1632027416582c9090a121c18780f5055a08641d081910201002e0158005001201140f28001021a02440018b630a8a20b43f4803f0016040c58c400b800a00ac02f807300fa013c03281bb05ce17c45ed4009815a001e37d80050056) (ReplayFast.packedGroup 1 0x1c09c80030dd602b400080030bf6009400380b701ba19c40384001800a0024088800700ce000400781388013002c0158005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458308 : (runProg 6 (evenMask 217) (s2458308,get4 s2458308 0) p2458308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458308 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,Z1578,Z2677⟩,⟨⟨(R u71 Z303 71),Z3936,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,Z1860,Z2817⟩,⟨⟨(R u44 Z534 44),Z4016,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1365,(R u105 Z2112 105),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u71 Z729 71),Z4097,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),Z2398,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3864,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z976,(R u128 Z1633 128),(R u100 Z2693 100)⟩,⟨⟨Z368,Z3954,Z368,Z368⟩,(R u71 Z1153 71),(R u6 Z1912 6),(R u120 Z2841 120)⟩,⟨⟨(R Z601 u5 5),Z4035,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u48 (R u44 Z2229 44) 48),Z3341⟩,⟨⟨Z792,Z4129,Z792,Z792⟩,Z1497,(R u57 Z2496 57),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),(R Z1716 u36 36),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z442,Z3978,Z442,Z442⟩,(R u57 Z1223 57),(R u7 Z1967 7),(R u120 Z2908 120)⟩,⟨⟨(R u6 Z647 6),Z4056,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,Z2329,Z3415⟩,⟨⟨Z856,Z4156,Z856,Z856⟩,Z1525,(R Z2566 u58 58),Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3914,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),(R u100 Z1777 100),(R u120 Z2781 120)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R Z1294 u58 58),(R u71 Z2004 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z686,Z4076,Z686,Z686⟩,Z1422,Z2365,Z3510⟩,⟨Z894,Z1553,Z2627,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1585,(R u100 Z2681 100)⟩,⟨⟨(R u71 Z311 71),Z3942,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R Z1874 u5 5),Z2821⟩,⟨⟨Z567,Z4021,Z567,Z567⟩,(R Z1373 u123 123),(R (R Z2142 u41 41) u58 58),Z3318⟩,⟨⟨Z739,Z4113,Z739,Z739⟩,Z1481,Z2424,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3874,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z983,(R u1 Z1653 1),Z2704⟩,⟨⟨(R u1 Z385 1),Z3960,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1164,(R u6 Z1925 6),Z2846⟩,⟨⟨Z612,Z4041,Z612,Z612⟩,Z1389,(R u48 (R u44 Z2236 44) 48),Z3373⟩,⟨⟨(R u1 Z804 1),Z4134,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3902,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1041,(R u100 Z1730 100),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z451,Z3982,Z451,Z451⟩,(R u57 Z1231 57),(R u7 Z1976 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4061,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,Z2334,Z3427⟩,⟨⟨Z866,Z4161,Z866,Z866⟩,Z1534,(R (R Z2591 u113 113) u122 122),Z3719⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3920,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1786,Z2786⟩,⟨⟨Z506,Z4002,Z506,Z506⟩,(R (R Z1317 u89 89) u122 122),(R u100 Z2038 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R Z2379 u112 112),Z3519⟩,⟨Z900,Z1562,(R Z2643 u113 113),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,(R Z1610 u64 64),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),Z1886,(R u120 Z2833 120)⟩,⟨⟨(R Z578 u108 108),Z4026,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1377,(R (R Z2169 u108 108) u122 122),Z3323⟩,⟨⟨(R u48 Z755 48),Z4118,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1487,(R Z2432 u112 112),Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1000,(R u105 (R u65 Z1675 65) 105),Z2712⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1187 u56 56),(R u70 Z1941 70),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,Z1393,Z2280,Z3380⟩,⟨⟨(R u1 Z811 1),Z4139,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2545,Z3645⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3906,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),Z1744,Z2759⟩,⟨⟨Z466,Z3986,Z466,Z466⟩,Z1270,(R u71 Z1991 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R u48 Z2340 48),Z3446⟩,⟨Z876,Z1540,Z2595,Z3735⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3926,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),(R u100 Z1832 100),(R u120 Z2791 120)⟩,⟨⟨Z519,Z4006,Z519,Z519⟩,(R Z1321 u122 122),(R u121 (R u105 Z2096 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R u48 Z2384 48),Z3545⟩,⟨Z916,Z1566,Z2647,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u128 Z1617 128),(R u100 Z2689 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3950,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),(R Z1900 u69 69),(R u120 Z2837 120)⟩,⟨⟨Z587,Z4031,Z587,Z587⟩,Z1381,(R u105 Z2211 105),Z3333⟩,⟨⟨Z777,Z4123,Z777,Z777⟩,Z1492,(R u48 (R u44 Z2448 44) 48),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,Z1693,(R Z2725 u61 61)⟩,⟨⟨Z424,Z3974,Z424,Z424⟩,(R u120 Z1202 120),(R u70 Z1951 70),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u6 Z635 6),Z4050,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1402,(R Z2300 u61 61),Z3386⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4151,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,Z2560,Z3689⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3910,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),(R Z1768 u36 36),Z2770⟩,⟨⟨Z484,Z3990,Z484,Z484⟩,Z1280,(R u71 Z1999 71),(R u128 Z3199 128)⟩,⟨⟨(R u70 Z676 70),Z4071,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,(R u48 Z2345 48),Z3491⟩,⟨Z884,Z1547,(R Z2616 u59 59),Z3756⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3930,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R (R u100 Z1849 100) u108 108),Z2796⟩,⟨⟨Z526,Z4012,Z526,Z526⟩,(R Z1346 u59 59),(R u121 (R u105 Z2104 105) 121),(R u128 Z3297 128)⟩,⟨⟨(R u71 Z721 71),Z4092,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R u48 Z2390 48),Z3566⟩,⟨Z928,Z1572,Z2662,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,Z937,Z1579,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z308 71),Z3937,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),Z1864,Z2818⟩,⟨⟨Z554,Z4017,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),Z2117,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u71 Z730 71),Z4099,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),Z2419,Z3574⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,Z977,Z1634,Z2700⟩,⟨⟨(R u1 Z370 1),Z3957,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2843⟩,⟨⟨(R Z602 u5 5),Z4037,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,(R u48 (R u44 Z2230 44) 48),Z3351⟩,⟨⟨(R u1 Z795 1),Z4130,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R u57 Z2497 57),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),(R u100 Z1720 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z443,Z3979,Z443,Z443⟩,(R u57 Z1225 57),(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z648 6),Z4057,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,(R u48 Z2330 48),Z3417⟩,⟨⟨Z858,Z4157,Z858,Z858⟩,Z1526,(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3917,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1073 6),(R u100 Z1778 100),(R u120 Z2782 120)⟩,⟨⟨Z501,Z3997,Z501,Z501⟩,(R Z1295 u58 58),Z2005,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4077,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1423,Z2372,Z3512⟩,⟨Z896,Z1555,Z2639,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,Z947,Z1586,Z2682⟩,⟨⟨(R u71 Z312 71),Z3943,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R Z1875 u5 5),Z2823⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2148 105),Z3319⟩,⟨⟨(R u48 Z746 48),Z4114,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1482,Z2425,Z3582⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z986,(R u1 Z1659 1),Z2706⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u70 Z1935 70),Z2847⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,Z1390,(R u44 Z2239 44),Z3375⟩,⟨⟨(R u1 Z806 1),Z4135,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,(R u57 Z2505 57),Z3635⟩⟩,⟨⟨⟨Z188,Z3903,Z188,Z188⟩,Z1043,(R u100 Z1731 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R u57 Z1232 57),(R u7 Z1977 7),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,Z1411,Z2335,Z3441⟩,⟨⟨Z868,Z4165,Z868,Z868⟩,Z1535,(R (R Z2592 u113 113) u122 122),Z3721⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3921,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1079,Z1789,Z2787⟩,⟨⟨Z507,Z4003,Z507,Z507⟩,(R (R Z1318 u89 89) u122 122),(R u120 (R u100 Z2043 100) 120),(R u128 Z3245 128)⟩,⟨⟨(R u7 Z700 7),Z4083,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,(R Z2381 u112 112),Z3522⟩,⟨Z905,Z1563,(R (R Z2644 u113 113) u123 123),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,Z951,(R Z1611 u64 64),(R u120 Z2686 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),Z1890,(R u120 Z2834 120)⟩,⟨⟨(R Z579 u108 108),Z4027,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1378,Z2170,Z3325⟩,⟨⟨(R u48 Z758 48),Z4120,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1488,(R Z2433 u112 112),Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1001,(R u65 Z1679 65),Z2713⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3969,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1194,(R u70 Z1944 70),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R Z628 u69 69),Z4047,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,Z2285,Z3382⟩,⟨⟨(R u65 Z821 65),Z4147,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2548,Z3661⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3907,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),Z1746,Z2760⟩,⟨⟨Z469,Z3987,Z469,Z469⟩,Z1272,(R u71 Z1993 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4067,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R u48 Z2341 48),Z3452⟩,⟨Z878,Z1541,Z2601,Z3737⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3927,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1093 70),(R u100 Z1838 100),(R u120 Z2792 120)⟩,⟨⟨Z521,Z4009,Z521,Z521⟩,Z1322,(R u121 (R u105 Z2098 105) 121),(R u128 Z3291 128)⟩,⟨⟨(R u71 Z714 71),Z4088,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u61 61),(R u48 Z2385 48),Z3550⟩,⟨Z919,Z1567,Z2649,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,Z973,(R u128 Z1626 128),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3951,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R u120 Z2838 120)⟩,⟨⟨Z590,Z4032,Z590,Z590⟩,Z1382,(R (R Z2221 u108 108) u123 123),Z3335⟩,⟨⟨(R Z787 u112 112),Z4125,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1493,(R (R u48 Z2459 48) u64 64),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1013,Z1701,(R Z2726 u61 61)⟩,⟨⟨Z431,Z3975,Z431,Z431⟩,(R u120 Z1207 120),Z1952,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u6 Z638 6),Z4052,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R (R Z2301 u41 41) u61 61),Z3388⟩,⟨⟨Z845,Z4152,Z845,Z845⟩,Z1518,(R Z2562 u58 58),Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3911,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),(R u100 Z1773 100),Z2771⟩,⟨⟨Z490,Z3993,Z490,Z490⟩,(R Z1291 u58 58),(R u71 Z2000 71),(R u128 Z3200 128)⟩,⟨⟨(R u70 Z677 70),Z4072,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,Z2348,Z3495⟩,⟨Z886,Z1549,(R Z2618 u59 59),Z3758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3933,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),(R (R u100 Z1850 100) u108 108),Z2797⟩,⟨⟨Z527,Z4013,Z527,Z527⟩,(R Z1347 u59 59),(R u121 (R u105 Z2106 105) 121),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u71 Z723 71),Z4093,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R u48 Z2392 48),Z3568⟩,⟨Z929,Z1573,(R u120 Z2674 120),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,Z939,Z1581,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z309 71),Z3938,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1118 7),Z1866,Z2819⟩,⟨⟨Z555,Z4018,Z555,Z555⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2130 44),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨(R u71 Z732 71),Z4100,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),Z2421,Z3575⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z979,Z1640,Z2701⟩,⟨⟨(R u1 Z373 1),Z3958,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2844⟩,⟨⟨(R Z606 u5 5),Z4038,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1387,(R u44 Z2233 44),Z3353⟩,⟨⟨(R u1 Z798 1),Z4131,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R u57 Z2499 57),Z3619⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z1035,(R u100 Z1721 100),(R Z2749 u113 113)⟩,⟨⟨Z448,Z3980,Z448,Z448⟩,(R u57 Z1226 57),(R u7 Z1971 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4058,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,(R u48 Z2332 48),Z3424⟩,⟨⟨Z860,Z4159,Z860,Z860⟩,Z1531,(R (R Z2588 u113 113) u122 122),Z3716⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3918,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R u100 Z1780 100),(R u120 Z2783 120)⟩,⟨⟨Z503,Z3998,Z503,Z503⟩,Z1307,Z2011,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1426,Z2374,Z3515⟩,⟨Z897,Z1560,(R (R Z2641 u113 113) u123 123),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,Z1587,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z313 71),Z3944,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),Z1881,Z2824⟩,⟨⟨(R Z575 u108 108),Z4023,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1375,(R u105 Z2150 105),Z3320⟩,⟨⟨(R u48 Z749 48),Z4116,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1485,Z2427,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3876,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,(R u65 Z1670 65),Z2707⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R u70 Z1938 70),Z2849⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,Z1391,(R u48 (R u44 Z2242 44) 48),Z3376⟩,⟨⟨(R u1 Z808 1),Z4137,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1510,(R u57 Z2506 57),Z3641⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3904,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,(R u100 Z1733 100),Z2753⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z3158⟩,⟨⟨(R u70 Z661 70),Z4063,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,Z2337,Z3443⟩,⟨⟨Z873,Z4166,Z873,Z873⟩,Z1538,(R Z2593 u122 122),Z3722⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3922,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),Z1798,Z2788⟩,⟨⟨Z510,Z4004,Z510,Z510⟩,(R (R Z1319 u89 89) u122 122),(R u120 (R u100 Z2049 100) 120),(R u128 Z3246 128)⟩,⟨⟨(R u7 Z701 7),Z4084,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,Z2382,Z3524⟩,⟨Z907,Z1564,(R Z2645 u123 123),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R Z1612 u64 64),(R u100 Z2687 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),Z1892,(R u120 Z2835 120)⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1379,(R (R Z2196 u41 41) u59 59),Z3327⟩,⟨⟨Z760,Z4121,Z760,Z760⟩,Z1490,(R u48 (R u44 Z2436 44) 48),Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,(R u105 (R u65 Z1681 65) 105),(R Z2721 u61 61)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3970,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u120 Z1196 120),(R u70 Z1949 70),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z631 u69 69),Z4048,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1395,(R (R Z2297 u41 41) u61 61),Z3384⟩,⟨⟨(R u65 Z824 65),Z4148,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2551,Z3663⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3908,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,Z1760,Z2761⟩,⟨⟨Z472,Z3988,Z472,Z472⟩,Z1274,(R u71 Z1994 71),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4068,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R u48 Z2342 48),Z3470⟩,⟨Z880,Z1543,Z2607,Z3739⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3928,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R (R u100 Z1846 100) u108 108),(R u120 Z2793 120)⟩,⟨⟨Z522,Z4010,Z522,Z522⟩,(R Z1344 u59 59),(R u121 (R u105 Z2100 105) 121),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u71 Z717 71),Z4089,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),(R u48 Z2386 48),Z3563⟩,⟨Z925,Z1569,Z2651,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z974,(R u128 Z1628 128),(R u120 Z2691 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3952,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R Z1904 u69 69),(R u120 Z2839 120)⟩,⟨⟨Z596,Z4033,Z596,Z596⟩,Z1383,(R u48 (R u44 Z2224 44) 48),Z3337⟩,⟨⟨(R Z789 u112 112),Z4126,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1494,(R u57 Z2490 57),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z1710,Z2729⟩,⟨⟨Z437,Z3976,Z437,Z437⟩,Z1210,Z1958,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u6 Z641 6),Z4053,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1404,(R (R Z2302 u41 41) u61 61),Z3390⟩,⟨⟨Z847,Z4153,Z847,Z847⟩,Z1519,(R Z2563 u58 58),Z3696⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3912,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),(R u100 Z1774 100),(R Z2776 u56 56)⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,(R Z1292 u58 58),(R u71 Z2002 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4074,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,Z2361,Z3501⟩,⟨Z889,Z1550,(R Z2619 u59 59),Z3759⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3934,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R (R u100 Z1851 100) u108 108),Z2804⟩,⟨⟨Z528,Z4014,Z528,Z528⟩,(R Z1348 u59 59),(R u121 (R u105 Z2107 105) 121),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u71 Z726 71),Z4095,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2394,Z3569⟩,⟨Z931,Z1575,Z2675,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,Z942,Z1584,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z310 71),Z3939,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),Z1869,Z2820⟩,⟨⟨Z561,Z4019,Z561,Z561⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2132 44),Z3317⟩,⟨⟨Z735,Z4101,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),Z2422,Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3873,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z982,(R u1 Z1647 1),Z2703⟩,⟨⟨(R u1 Z379 1),Z3959,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u6 Z1924 6),Z2845⟩,⟨⟨Z609,Z4039,Z609,Z609⟩,Z1388,(R u48 (R u44 Z2235 44) 48),Z3372⟩,⟨⟨(R u1 Z802 1),Z4133,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1502,(R u57 Z2502 57),Z3620⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3901,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1039,(R u100 Z1722 100),(R Z2750 u125 125)⟩,⟨⟨Z450,Z3981,Z450,Z450⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z3052⟩,⟨⟨(R u6 Z651 6),Z4060,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R u48 Z2333 48),Z3425⟩,⟨⟨Z863,Z4160,Z863,Z863⟩,Z1533,(R (R Z2589 u113 113) u122 122),Z3718⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3919,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1784,Z2784⟩,⟨⟨Z504,Z4001,Z504,Z504⟩,Z1312,(R (R Z2034 u36 36) u56 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1427,(R Z2377 u112 112),Z3517⟩,⟨Z898,Z1561,(R (R Z2642 u113 113) u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,Z949,(R Z1609 u64 64),(R u120 Z2684 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3945,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),Z1884,(R Z2829 u56 56)⟩,⟨⟨(R Z577 u108 108),Z4025,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1376,Z2161,Z3321⟩,⟨⟨(R u48 Z752 48),Z4117,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R Z2430 u112 112),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3877,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z999,(R u65 Z1673 65),Z2710⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3965,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1186 u56 56),(R u70 Z1940 70),Z2850⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,Z1392,Z2276,Z3378⟩,⟨⟨(R u1 Z809 1),Z4138,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1511,Z2541,Z3644⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3905,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,Z1736,Z2758⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,Z1269,(R u71 Z1988 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4064,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,Z2339,Z3445⟩,⟨⟨Z875,Z4167,Z875,Z875⟩,Z1539,Z2594,Z3733⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3925,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),(R u100 Z1829 100),(R u120 Z2790 120)⟩,⟨⟨Z516,Z4005,Z516,Z516⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),(R u128 Z3247 128)⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),(R u48 Z2383 48),Z3534⟩,⟨Z913,Z1565,(R (R Z2646 u113 113) u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R Z1613 u64 64),Z2688⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3949,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),Z1895,(R u120 Z2836 120)⟩,⟨⟨Z584,Z4030,Z584,Z584⟩,Z1380,(R u105 Z2209 105),Z3328⟩,⟨⟨Z771,Z4122,Z771,Z771⟩,Z1491,(R u48 (R u44 Z2442 44) 48),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,(R u105 (R u65 Z1684 65) 105),(R Z2722 u61 61)⟩,⟨⟨Z421,Z3973,Z421,Z421⟩,Z1200,(R u70 Z1950 70),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1400,(R (R Z2299 u41 41) u61 61),Z3385⟩,⟨⟨(R u65 Z830 65),Z4150,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2553,Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1060 6),Z1763,Z2762⟩,⟨⟨Z474,Z3989,Z474,Z474⟩,Z1275,(R u71 Z1997 71),(R u128 Z3198 128)⟩,⟨⟨(R u70 Z674 70),Z4070,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R u48 Z2343 48),Z3472⟩,⟨Z882,Z1544,(R Z2615 u59 59),Z3741⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3929,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),(R u100 Z1848 100),(R u120 Z2794 120)⟩,⟨⟨Z524,Z4011,Z524,Z524⟩,(R Z1345 u59 59),(R u121 (R u105 Z2102 105) 121),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u71 Z720 71),Z4091,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),(R u48 Z2388 48),Z3564⟩,⟨Z926,Z1571,Z2656,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,Z975,(R u128 Z1629 128),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3953,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u6 Z1909 6),(R u120 Z2840 120)⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,Z1384,(R u44 Z2226 44),Z3339⟩,⟨⟨(R Z791 u112 112),Z4127,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1496,(R u57 Z2493 57),Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,(R Z1715 u36 36),Z2736⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,(R u57 Z1220 57),(R u7 Z1962 7),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u6 Z642 6),Z4054,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,(R Z2326 u125 125),Z3412⟩,⟨⟨Z854,Z4155,Z854,Z854⟩,Z1520,(R Z2565 u58 58),Z3707⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3913,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1069 6),(R u100 Z1775 100),(R u120 Z2780 120)⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z3211⟩,⟨⟨Z682,Z4075,Z682,Z682⟩,Z1421,Z2363,Z3509⟩,⟨Z892,Z1552,(R Z2620 u59 59),Z3760⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3935,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,Z1852,Z2806⟩,⟨⟨(R u44 Z531 44),Z4015,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1356,(R u121 (R u105 Z2109 105) 121),(R u128 Z3303 128)⟩,⟨⟨(R u71 Z727 71),Z4096,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2396,Z3570⟩,⟨Z933,Z1576,(R u100 Z2676 100),Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458308 ok2458308)
