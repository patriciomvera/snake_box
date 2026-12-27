import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 97318457409704) (lf 51132995625029) (lf 3449251)) (node (lf 18143619768329) (lf 104466222637226) (lf 122060556427418) (lf 3506487)) (node (lf 12819095707) (lf 175926021685280) (lf 16040960203) (lf 3285391)) (node (lf 8560118005452542083208) (lf 1486230763086635074) (lf 3080313) (lf 117659824472116))) (node (node (lf 385055) (lf 1387137825643986964) (lf 118761551593620) (lf 3260687)) (node (lf 50031738740763) (lf 8389107765) (lf 139103053766861) (lf 3162443)) (node (lf 2886000675) (lf 11953868503918762827842) (lf 13429788193594314162220) (lf 3424633)) (node (lf 7315267629) (lf 15906480331) (lf 208915598770268) (lf 139650191573046))) (node (node (lf 1243022086335823893) (lf 105015642742935) (lf 118761685827734) (lf 3490079)) (node (lf 2214830101) (lf 1135011022027194524) (lf 69825364418591) (lf 3408215)) (node (lf 2751782947) (lf 14362984647) (lf 13503584177088541343790) (lf 3408255)) (node (lf 3288719403) (lf 7449862223) (lf 210015244632126) (lf 139651399532616))) (node (node (lf 47832447000599) (lf 833265998702641304) (lf 1117012018962432152) (lf 3244331)) (node (lf 1302559) (lf 69823216672799) (lf 23891640388) (lf 3424613)) (node (lf 1333091880732508168) (lf 119310502125705) (lf 1657386792527724592) (lf 98967321215016)) (node (lf 16040452267) (lf 114912858317001) (lf 141304224751857) (lf 2031736)))) (node (node (node (lf 145140367032329) (lf 3959857203) (lf 1531274456545771588) (lf 3383707)) (node (lf 1261025489527685128) (lf 104466155389082) (lf 1810525) (lf 3522875)) (node (lf 14966841503) (lf 5033730115) (lf 1958091) (lf 3441009)) (node (lf 1342097980676988962) (lf 14698537163) (lf 3080313) (lf 136351522422836))) (node (node (lf 1695903) (lf 103366442524836) (lf 52232641470535) (lf 3277077)) (node (lf 12550643867) (lf 68723570810909) (lf 1135028616763703500) (lf 3178833)) (node (lf 2751766563) (lf 14228750533) (lf 16980484301) (lf 3539321)) (node (lf 90673421238059478307651620) (lf 14832738501) (lf 141304224653533) (lf 119859250413626))) (node (node (lf 14295441557) (lf 855785096552431766) (lf 136903762043093) (lf 3227941)) (node (lf 6241361941) (lf 8523341883) (lf 140202699612375) (lf 3539287)) (node (lf 3154436131) (lf 44535120437257) (lf 140203907735759) (lf 3539327)) (node (lf 3154468903) (lf 16040730831) (lf 141304358887647) (lf 131955623329876))) (node (node (lf 10671562903) (lf 1116994424494424216) (lf 51133398278171) (lf 3309873)) (node (lf 6375612447) (lf 140200551866543) (lf 7449665575) (lf 3359079)) (node (lf 128105521160359) (lf 114912455598217) (lf 132507057856721) (lf 116559507521576)) (node (lf 8781505959783715651750) (lf 114912791199944) (lf 141304157634800) (lf 138554572243056)))) (node (node (node (lf 13423149193) (lf 3959840803) (lf 1531274456545656852) (lf 3195149)) (node (lf 119307280507017) (lf 4094124061) (lf 68725718605901) (lf 3440961)) (node (lf 2214830105) (lf 11880072519325024026691) (lf 1941613) (lf 3391859)) (node (lf 12550791339) (lf 6241787981) (lf 136904835801273) (lf 109963377180726))) (node (node (lf 1269909) (lf 846777897163456660) (lf 1540282755446358038) (lf 3408153)) (node (lf 14698143899) (lf 139100906021037) (lf 1135028616360984732) (lf 3342675)) (node (lf 3557105701) (lf 4899528771) (lf 1135039063399170220) (lf 3391869)) (node (lf 11879686309) (lf 1695823) (lf 140754468831452) (lf 138550948364346))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 136903762043033) (lf 3309863)) (node (lf 14832345243) (lf 8523341871) (lf 140202699579599) (lf 3490139)) (node (lf 100617059377319) (lf 1477224663142137864) (lf 1144046262788145326) (lf 109961363914776)) (node (lf 7449468967) (lf 14966972615) (lf 140754603065566) (lf 1753174))) (node (node (lf 118209782161559) (lf 11584834534455804051482) (lf 12765570287955624935450) (lf 3424565)) (node (lf 4228112407) (lf 860289795624386718) (lf 136905372803273) (lf 3506535)) (node (lf 128104984289445) (lf 128107668971721) (lf 9445818464107210014896) (lf 131952670539816)) (node (lf 3288703017) (lf 5839167571) (lf 3219847) (lf 139654889193596)))) (node (node (node (lf 1417373) (lf 33538661834773) (lf 121510330671253) (lf 3326221)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 12839492372788972978204) (lf 3178821)) (node (lf 10805805208) (lf 5704818755) (lf 68727060930637) (lf 3539315)) (node (lf 3020251173) (lf 7315628109) (lf 136904768684216) (lf 1490998))) (node (node (lf 29139004497941) (lf 1396149973036711958) (lf 119311441649815) (lf 3162395)) (node (lf 1286173) (lf 851282596235411612) (lf 52232909938719) (lf 3473749)) (node (lf 11544101029) (lf 5839118407) (lf 7584210991) (lf 3506557)) (node (lf 15906218149) (lf 6375989323) (lf 1153060608667254972) (lf 119860189937736))) (node (node (lf 954862087519273109) (lf 101716973658265) (lf 136903761928345) (lf 3457321)) (node (lf 12684861589) (lf 69823216705591) (lf 1144036915530088606) (lf 3342687)) (node (lf 1384489) (lf 119311039013063) (lf 1657386792662171728) (lf 1245208)) (node (lf 12819243183) (lf 1712209) (lf 140203706269886) (lf 139652339056726))) (node (node (lf 118209782210711) (lf 105016045559979) (lf 122610379350171) (lf 3359031)) (node (lf 10805829783) (lf 1144019320927797406) (lf 136355549880520) (lf 3342701)) (node (lf 101716705222793) (lf 8560262138234951729288) (lf 9445818463007429755056) (lf 100067638165556)) (node (lf 97318524526761) (lf 5839151171) (lf 3293443) (lf 97318524526761))))) (node (node (node (node (lf 1122313) (lf 131953275027628) (lf 51132995624981) (lf 3482023)) (node (lf 18143619751945) (lf 104466222637210) (lf 999920078253801626) (lf 3522871)) (node (lf 14966579355) (lf 175926021586976) (lf 1941707) (lf 3309935)) (node (lf 8560118009301034123400) (lf 1486237360290627659) (lf 3080313) (lf 119858847760436))) (node (node (lf 647199) (lf 1387141674136010772) (lf 120960574849172) (lf 3293455)) (node (lf 1270046982769180699) (lf 8389107757) (lf 139103053766813) (lf 3195211)) (node (lf 3422871587) (lf 117111747322053) (lf 16980517101) (lf 3449251)) (node (lf 4094009381) (lf 14027432133) (lf 208915598770236) (lf 109963645616186))) (node (node (lf 1243039678521868309) (lf 104465954168998) (lf 999917878962077846) (lf 3178785)) (node (lf 4093911069) (lf 1564735) (lf 12913148743045081579550) (lf 3424599)) (node (lf 30239724216359) (lf 1646665) (lf 17114734831) (lf 3441023)) (node (lf 3288719399) (lf 14027448523) (lf 210015244501054) (lf 117661971955796))) (node (node (lf 47832447049751) (lf 1116994424628740264) (lf 1117012018828214424) (lf 3260715)) (node (lf 2214846491) (lf 105015911309487) (lf 23891640356) (lf 3457381)) (node (lf 1333091880732491784) (lf 128106595147913) (lf 141303419363561) (lf 100066832859176)) (node (lf 12819226791) (lf 132505178595533) (lf 141304291885304) (lf 2064508)))) (node (node (node (lf 110512261243017) (lf 3557187619) (lf 1531274456545771540) (lf 3178761)) (node (lf 1261025489527668744) (lf 1548349) (lf 51133398294605) (lf 3350935)) (node (lf 8191210140627843104918) (lf 5570601027) (lf 1958059) (lf 3457393)) (node (lf 102816082665643) (lf 119860593524939) (lf 141303956185305) (lf 138550545711156))) (node (node (lf 1695919) (lf 103366442524820) (lf 47834326425623) (lf 3227927)) (node (lf 14698127515) (lf 103916399665325) (lf 995415378645057692) (lf 3211601)) (node (lf 3557072931) (lf 116561924391109) (lf 16980484269) (lf 3187075)) (node (lf 11879686315) (lf 15906480325) (lf 141304224653501) (lf 1523770))) (node (node (lf 12147990677) (lf 104465886920854) (lf 119311441764505) (lf 3309861)) (node (lf 6241624093) (lf 4228309039) (lf 122610245099679) (lf 3359067)) (node (lf 3691307043) (lf 1477224663142154308) (lf 140203907735727) (lf 92369177608216)) (node (lf 4228243499) (lf 13893198023) (lf 141304358887615) (lf 138552693194836))) (node (node (lf 12282175639) (lf 1531963) (lf 52232909905947) (lf 3277107)) (node (lf 2080595991) (lf 140200551866527) (lf 24025874502) (lf 3408231)) (node (lf 128104447402121) (lf 128107668906181) (lf 141303419314385) (lf 117659019165736)) (node (lf 1450033) (lf 131955422773452) (lf 3162371) (lf 139654083887216)))) (node (node (node (lf 368669) (lf 11289668611578937106466) (lf 121510599237829) (lf 3244301)) (node (lf 7969714099905612644488) (lf 8389107771) (lf 68725718605853) (lf 3522881)) (node (lf 1297054836638056472) (lf 1613893) (lf 8389533805) (lf 3424627)) (node (lf 102266259734699) (lf 7315529805) (lf 140754200363224) (lf 116560447045686))) (node (node (lf 1269911) (lf 1499191) (lf 1540278906820018198) (lf 3424537)) (node (lf 120409073901723) (lf 139100906021021) (lf 1826911) (lf 3375445)) (node (lf 3557138469) (lf 5302198343) (lf 1957999) (lf 3416479)) (node (lf 12685025453) (lf 5436465223) (lf 140754468831420) (lf 139650460008506))) (node (node (lf 117108525703317) (lf 101717107875993) (lf 136903762026697) (lf 3375401)) (node (lf 10805813397) (lf 8523341855) (lf 140202699579551) (lf 3277149)) (node (lf 11678318759) (lf 114912455614661) (lf 1974385) (lf 116558433779736)) (node (lf 7449600047) (lf 16040714439) (lf 140754603065534) (lf 131955757547606))) (node (node (lf 12282224791) (lf 11584834534455803985946) (lf 12765561280206010400794) (lf 3473717)) (node (lf 6375596055) (lf 1144019321196298414) (lf 136905372803241) (lf 3539303)) (node (lf 101716168319113) (lf 119311039013001) (lf 8892402629997261095088) (lf 136350717116456)) (node (lf 7583703085) (lf 6107603027) (lf 3227907) (lf 7583703085)))) (node (node (node (lf 1679517) (lf 29140480991253) (lf 120960776315076) (lf 3162383)) (node (lf 1269787) (lf 68723570860061) (lf 121510733455565) (lf 3195205)) (node (lf 2617548835) (lf 5167980613) (lf 68727060930605) (lf 3252619)) (node (lf 7315234859) (lf 14027432139) (lf 1153058409375531192) (lf 131953610063926))) (node (node (lf 46731190542357) (lf 1396146124410372118) (lf 122609976533143) (lf 3195163)) (node (lf 2214830107) (lf 1135011022429913260) (lf 69825364451407) (lf 3490133)) (node (lf 12080971941) (lf 118211393167559) (lf 69826572574767) (lf 3539325)) (node (lf 15906349229) (lf 7449731147) (lf 2089087) (lf 1638472))) (node (node (lf 1237015) (lf 136901614280873) (lf 1117012018962530504) (lf 3522857)) (node (lf 14832345237) (lf 69823216705583) (lf 1144036915530023070) (lf 3514795)) (node (lf 26940786663461) (lf 128107132035271) (lf 1657386792662171696) (lf 131951596797976)) (node (lf 16040468655) (lf 62127843418185) (lf 141304359002361) (lf 1785946))) (node (node (lf 963870386419859607) (lf 105016045559963) (lf 121510733373595) (lf 3408183)) (node (lf 12819112095) (lf 4228358193) (lf 136355549880488) (lf 3162479)) (node (lf 128105521160329) (lf 8560262142083443769480) (lf 679987) (lf 102266661453876)) (node (lf 132503030849709) (lf 6107586627) (lf 3326211) (lf 132503030849709))))) (node (node (node (node (lf 40134926082057) (lf 131953275027624) (lf 46734814781461) (lf 3514795)) (node (lf 1261025489527685140) (lf 855787295844155546) (lf 120960977551514) (lf 3359035)) (node (lf 12819095703) (lf 175925887369248) (lf 1941675) (lf 3375473)) (node (lf 8560118009301034107016) (lf 13893214411) (lf 3080313) (lf 1474612))) (node (node (lf 148439304618014) (lf 103916265447573) (lf 990910679573102740) (lf 3326223)) (node (lf 1270064574955225115) (lf 8389107741) (lf 139103053717709) (lf 3244363)) (node (lf 1351717) (lf 13691846853) (lf 16175177933) (lf 3473785)) (node (lf 7315234853) (lf 14832771277) (lf 208915598639164) (lf 116560715481146))) (node (node (lf 1243039680132513813) (lf 104465954168982) (lf 122060220711062) (lf 3277089)) (node (lf 6241394717) (lf 4228341815) (lf 12913288357382577569822) (lf 3473751)) (node (lf 3154452519) (lf 44535120453701) (lf 16175194319) (lf 3473791)) (node (lf 4228259887) (lf 14027448519) (lf 1720444884026638398) (lf 119860995244116))) (node (node (lf 1252030385236410391) (lf 1116994424628740248) (lf 1794139) (lf 3309867)) (node (lf 2214846487) (lf 105015911309471) (lf 23891312676) (lf 3506533)) (node (lf 97318121824421) (lf 119311039013061) (lf 141303419363505) (lf 102265856147496)) (node (lf 16040452263) (lf 132505178595529) (lf 141304291885296) (lf 2080894)))) (node (node (node (lf 11275534473) (lf 3959873587) (lf 1531270608053633044) (lf 3227913)) (node (lf 101715094462613) (lf 4094124085) (lf 68725718605909) (lf 3375425)) (node (lf 2214846493) (lf 5033746499) (lf 1663147) (lf 3482023)) (node (lf 11745468587) (lf 1679437) (lf 141303956185273) (lf 139650057355316))) (node (node (lf 13825851550) (lf 101167217803412) (lf 52232641372183) (lf 3277079)) (node (lf 120409073885339) (lf 103916399665309) (lf 1135028616763703452) (lf 3244369)) (node (lf 29140078370853) (lf 1630279) (lf 139104396091597) (lf 3219847)) (node (lf 11611234469) (lf 15906611405) (lf 141304224522429) (lf 131953878499386))) (node (node (lf 14295474325) (lf 101717107974313) (lf 136903762043081) (lf 3211559)) (node (lf 10537361557) (lf 4228309023) (lf 140202699612367) (lf 3391835)) (node (lf 3691372583) (lf 1477220814650114056) (lf 17114718415) (lf 98966247473176)) (node (lf 7449468971) (lf 14966972619) (lf 141304358756543) (lf 139652204838996))) (node (node (lf 14429659287) (lf 94902964506261946789871642) (lf 12765570287955625001034) (lf 3375413)) (node (lf 4228112411) (lf 140200551833775) (lf 24025874470) (lf 3424615)) (node (lf 101716705222821) (lf 119310502109321) (lf 141303419314353) (lf 119858042454056)) (node (lf 3288719401) (lf 131955422773448) (lf 3187075) (lf 138555109113976)))) (node (node (node (lf 630829) (lf 1482805) (lf 121510599237781) (lf 3260685)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 68725718556701) (lf 3547567)) (node (lf 10805821596) (lf 4899512387) (lf 7584194637) (lf 3473779)) (node (lf 1417261) (lf 6241755205) (lf 140754200363192) (lf 117659958689846))) (node (node (lf 10335994004) (lf 30239992635415) (lf 1540282755446259734) (lf 3490073)) (node (lf 14698373275) (lf 139100905971885) (lf 52232909938767) (lf 3391829)) (node (lf 10773132750418941878306) (lf 5839069255) (lf 8523751535) (lf 3441021)) (node (lf 15906250925) (lf 6376005711) (lf 140754468700348) (lf 116561655005256))) (node (node (lf 117110136316053) (lf 136901614297257) (lf 119311307448473) (lf 3408169)) (node (lf 12684894365) (lf 34638576148527) (lf 1144036915530088654) (lf 3342685)) (node (lf 12215189671) (lf 119310502125765) (lf 62129856946257) (lf 117657945423896)) (node (lf 11879702699) (lf 16040845519) (lf 140754602934462) (lf 136353804124246))) (node (node (lf 14429708439) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 3506485)) (node (lf 6375858207) (lf 1144019321196298398) (lf 132506789159081) (lf 3178861)) (node (lf 128105521160357) (lf 7969930299079227113608) (lf 9445818464107209818288) (lf 138549740404776)) (node (lf 7583703081) (lf 5704933443) (lf 3260675) (lf 7583703081)))) (node (node (node (lf 1679533) (lf 1387141674136125476) (lf 990910679573102740) (lf 3211535)) (node (lf 50029859676187) (lf 4094074925) (lf 139103053766869) (lf 3424585)) (node (lf 2885984291) (lf 5704851525) (lf 8389501005) (lf 3375481)) (node (lf 3288703013) (lf 13758980293) (lf 1153058409375531192) (lf 136351656640566))) (node (node (lf 46732801155093) (lf 1396149973036613654) (lf 122060287959238) (lf 3244315)) (node (lf 1946378261) (lf 1135011022429913244) (lf 69825364451359) (lf 3539285)) (node (lf 12081004709) (lf 13826064583) (lf 8523735119) (lf 3359103)) (node (lf 8707709976289488486564) (lf 6375989319) (lf 69826438225983) (lf 131954818023496))) (node (node (lf 30238650343447) (lf 136901614280857) (lf 977398781112287384) (lf 3162411)) (node (lf 14832607389) (lf 69823216705567) (lf 1144036915261587614) (lf 3375461)) (node (lf 1333091880732508196) (lf 114912455614601) (lf 13577312605488510795824) (lf 136349643374616)) (node (lf 11745452199) (lf 1513254010252525640) (lf 141304359002353) (lf 139652607492186))) (node (node (lf 1253401) (lf 103916399583387) (lf 122610245001371) (lf 3424567)) (node (lf 14966595743) (lf 4228259873) (lf 131957033337000) (lf 3211631)) (node (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 24830951474) (lf 109963242962996)) (node (lf 132503030849705) (lf 12470404365078758056002) (lf 3350935) (lf 132503030849705))))) (node (node (node (node (lf 145140366901257) (lf 3691421747) (lf 51132995510293) (lf 3547567)) (node (lf 1261021641035644936) (lf 103366643761306) (lf 122060489179290) (lf 3391803)) (node (lf 14966579351) (lf 4765294659) (lf 15906463915) (lf 3408241)) (node (lf 1400875) (lf 14698520779) (lf 3080313) (lf 131953475846196))) (node (node (lf 1433759) (lf 103915996881045) (lf 1761367) (lf 3227925)) (node (lf 120407194837147) (lf 68723570810925) (lf 139103053717661) (lf 3342667)) (node (lf 29139809902627) (lf 14228717765) (lf 16175177901) (lf 3506553)) (node (lf 7315365933) (lf 15906513101) (lf 1711436585126035516) (lf 117660227125306))) (node (node (lf 12147957909) (lf 101167352037526) (lf 119311441764553) (lf 3178789)) (node (lf 4093878293) (lf 4228341791) (lf 122610245099727) (lf 3490135)) (node (lf 3691323431) (lf 40136939708425) (lf 16175194287) (lf 3506559)) (node (lf 7449485359) (lf 14966989007) (lf 1720444884026638398) (lf 1736788))) (node (node (lf 1252047979033116695) (lf 1116994424628641944) (lf 52233044189211) (lf 3457325)) (node (lf 4228128799) (lf 140200551866551) (lf 195720318058532) (lf 3539301)) (node (lf 128104447402149) (lf 128107132035269) (lf 141303419347177) (lf 109962437656616)) (node (lf 16040583343) (lf 132505178579145) (lf 141304291852528) (lf 136355548954736)))) (node (node (node (lf 13423018121) (lf 3691405347) (lf 12544200348022960848916) (lf 3178765)) (node (lf 101715094462601) (lf 4094124077) (lf 51133398294557) (lf 3408193)) (node (lf 2214846489) (lf 5570617411) (lf 130857723052202) (lf 3359091)) (node (lf 12550774955) (lf 5436448837) (lf 141303956054201) (lf 102266795671606))) (node (node (lf 1237141) (lf 103366241058964) (lf 1540282755446358086) (lf 3375385)) (node (lf 12550660251) (lf 139100906021045) (lf 1135028616763637916) (lf 3342673)) (node (lf 3020234789) (lf 47833655337027) (lf 139104396091565) (lf 3375485)) (node (lf 12684992683) (lf 8707854109071898132676) (lf 139104127525053) (lf 136351925076026))) (node (node (lf 14295670933) (lf 101717107974297) (lf 119311441666201) (lf 3227943)) (node (lf 12684861595) (lf 8523341879) (lf 140202699612319) (lf 3440987)) (node (lf 10846928735012546469922) (lf 1477224663142154248) (lf 17114718383) (lf 102264782405656)) (node (lf 4228243495) (lf 16040714443) (lf 140203773386943) (lf 119861129461846))) (node (node (lf 100615985504407) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 3391797)) (node (lf 6375596059) (lf 140200551833759) (lf 24025546790) (lf 3457383)) (node (lf 97318121808009) (lf 128106595131529) (lf 9445818464107210014928) (lf 1376296)) (node (lf 7583703087) (lf 131955422757064) (lf 3195139) (lf 139654620758136)))) (node (node (node (lf 147339658756124) (lf 33538661834789) (lf 119311307415701) (lf 3293453)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 12839352759550854397980) (lf 3490115)) (node (lf 10805821592) (lf 5167947843) (lf 7584194605) (lf 3506547)) (node (lf 3288703019) (lf 7315497029) (lf 140754200232120) (lf 119858981978166))) (node (node (lf 1220629) (lf 1396149973036711974) (lf 122610110881943) (lf 3522841)) (node (lf 981886983952629915) (lf 139100905971869) (lf 69825364451415) (lf 3424597)) (node (lf 99517413531813) (lf 5839052867) (lf 7584211023) (lf 3473789)) (node (lf 12684992677) (lf 7449747535) (lf 139104060407996) (lf 117661166649416))) (node (node (lf 117110136348821) (lf 136901614297241) (lf 136903762026649) (lf 3424553)) (node (lf 14832378013) (lf 34638576148511) (lf 1004422578034032798) (lf 3318163)) (node (lf 12215238823) (lf 128106595147973) (lf 62129856946225) (lf 119856968712216)) (node (lf 11879702695) (lf 8781650092566125297862) (lf 1153061708313116862) (lf 138552827412566))) (node (node (lf 14429905047) (lf 11584834533905444192282) (lf 122610379350219) (lf 3522869)) (node (lf 86441664369572614550798358) (lf 1144019321196232862) (lf 136904835670185) (lf 3309933)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 139649252048936)) (node (lf 11216124826914795126824) (lf 6107619411) (lf 3285391) (lf 11216124826914795126824)))) (node (node (node (lf 13691617436) (lf 1387141674136125460) (lf 120960776315028) (lf 3244303)) (node (lf 50031738724379) (lf 4094074909) (lf 121510733455517) (lf 3457353)) (node (lf 3422855203) (lf 5704884293) (lf 8389500973) (lf 3408249)) (node (lf 4094042157) (lf 14832738507) (lf 2072701) (lf 138550679928886))) (node (node (lf 46732801187861) (lf 105015777091735) (lf 122060287959190) (lf 3277083)) (node (lf 6241361947) (lf 1135011022429847708) (lf 69825364418639) (lf 3359063)) (node (lf 1368103) (lf 14362935495) (lf 8523735087) (lf 3383707)) (node (lf 1433647) (lf 7449731143) (lf 210015244632158) (lf 138551887888456))) (node (node (lf 47830836387863) (lf 136901614182553) (lf 1117012018962530456) (lf 3195179)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 7315431461) (lf 3391845)) (node (lf 1333088032240467976) (lf 128107668906183) (lf 1657386792661942320) (lf 138548666662936)) (node (lf 12819226795) (lf 1513271052884099148) (lf 141304358969585) (lf 1966192))) (node (node (lf 18143619768341) (lf 105015911211163) (lf 122060556427466) (lf 3473719)) (node (lf 10671579287) (lf 175926021685296) (lf 136355079848104) (lf 3244399)) (node (lf 8560081976655523119240) (lf 1663051) (lf 2039929) (lf 116560312827956)) (node (lf 132503030833321) (lf 1744981) (lf 3416479) (lf 132503030833321))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8639186e0938f142424346338e4618ca377c6ef0e89271628684869387081c4df891e8d3b1c8c34e49c190ce08f24dfc7350cfa08e2341c6950d0526f628682869377143414449b98542087a4dbc5131245104618e84108ddf1c3437784ea936b00cc14149b3866a10bc27589b190761b124d7c8d712da170a441c2c3048517fe2ff86588d871c8c361842e8e171c3438546bb8d76220c10f49ad859217024d5c31d13531ad420449a78a6a0cd447b85be908708e442182368c3f187c01249a5866a10ca4d1c5dd11290c361868380934314cc2ba499f8a2613824cec5430bb1266e2a185e893330494271499787ee2552425c2e70ba517fe2ff87308e1f15f40af884b0e1d265629a85be8e43160c28987208e7b1cf44c9c73f0e09264648185a4931f1c842c1498d84ae025a4c5c2070439262614585110b65261601b8984930f013c117426384c6015413349858626108247dc13109c519e647d86789307142c144498188a2241a4bfc15b0ab525f628884e092f721643594979889a16624bbc03d044125d616788f912e708dc3a1867d8e4619f24b8c5350b8b17144b7c4ed12db1d0c4b5c7230dd925a6098821d0ce6215a4b3c6b508152596387857c8d031b1c36d868092c71b043998710904f0fc419a831d085e209c20449618586170a4afc28b0b4923ce479894692bb04c4272495b83ea05824acc3f10c0a10c24abc6bf0e39255603084308c0b1814363494b9296087a4a9c5230ae925460fa855a929f0a2c10e494d87e210224a5c6bf0cd9252612d8594928f0fc42054945908e138a3fbc57d0fee161a4a1c5dd0b651a4e2ee85b08c0f181c3494941841a08e23fcc7f90dc124fe1288228927b0c6c270493b87f217aa49cc061126f0b1411c4935828e13ba499c31f09c124c60888039010917be39685ee8c231844012492f80c210ca496c061047524ae1038238925300e410f48ad807a22b2493c28d06011fee104828d0439183e30780168e431fec390492587e200f42054923863a13822f6c88509c117ae2f685ea92430cd4217491f8542169248ec03d043d246e18e84e10dc61022350c72b0d410af61ce832885770af400c82ba923316d42d984a7118d245e1d0838a922b1eec489c44d0fa124461d48328921f10fc1ac8444903f128c40f490d826e08b2485c6010b011a7e386869e9213220438f46058b061814393490784ba165a482c25d0b29240e43a872e920311442cc48ff8a86213247ec673044523ee39f86dc91f30b3c2e148f790c610ba47ac7230d8523ce413842e8d7f1cfc35f48f190b21b72477c5230b6123b619a84ea91d7106411746258db217f601285fd0c4923a614b827091cf02d424348e584a21662471c2af0b6d196e303865a91c314f42df46578e46195a46fc10903c60bda46ec88510ad231e29688c691b71fe433848d98ff21ada46bc53509d5235629a84ec91a70b9c14146558dbe1952448c5d311221752468c1e30059233e35d85a50c0a1ce2410c8210e792336128859691971a3c337c7330cdd232644585be8dbf1ccc36f48c78a5e007a329c8110ca518d636d863490f3160429a8878918b13c42c948c38646106a460c6790e7e1a32300c6010e4118e63958638917f13dc43f48bd82120be245dc5c30782170230ec025014a187431dc72d0c7522e628984e2916f182433648778b0a21dc2e148b5885e0efc2df46098c121cf42e148b3855e0a0a458c54d0ba122be392883b09d922b61f8840c91570944122465985261692301c6030cb122a626388a78712121a452c58711471694450c71f113f1ccc398489d90ea19b244dc4490b2d2266408866c912f12cc21f486790ce19e244ac5430ba1224e12a82468cef181c33b489189a6223e2a5802c8d6b1ad42ffc5ff111b1c7c2c2488b90ee1612444c24d048d221e30286ba910b1034371c6e30e1a1ae2441c6db0ce9220639986b490ff096c2cc487d89ca19ce418867290f70eb425748798b8221de38e88758e7e1cf2439c8590e3921c62728847908e161a437c7210e461c22436c4c9088917de2fb80a490d70ccc27548698bda19740c4464f8e36193a342c6090d09219e304871d0b0d219619c842f078213aa431c6c30e461d0a430c3f7096a0ce42174845888e1102331c587108a19ba2fbc63f0bee198c0c4485f84a2091a42ec209052e087242dc207028e0884277866d10b31cfc3744857863a13921d0c39f07412156224843e90a70f4c4274851824a08ba427c1e7005921362ef85d090971cfc32943a1874216c2424c5490bba1742423c6df108b1ccc38f484380c62002420c759007a1e1241fc23709da20f633f883b8e1a1bba41cc037081520de17584d30bb120d606e8282906702d424048318c061b8a417c061047120b618e84089057051c11b48298eb2018401e84310816209e41086be904b0cd43dd48238bfe1ad420548218c121aca40bc0010266205a40fc4a1003d2076159880c8c2318742f8c0170be218422f5c5eb0001206e01f88198002205e00b85eb0e56183a40ac23710271c74408c73f0cf1203e30d872b0d5120362958529003d202e1c48809899a11fa403c5810fc1201628988038542168a400c14b029a1ffe00080250bde1cb430e47fd8c3a00923fdc5a10ff3180439a47f78e1e1cfc38e47f5809e10823f9c0550841) (q (ReplayFast.packedGroup 6 0x247a56fc8db043d2b7629e83330dde238256dc3f9085d2b661f8842e95af01cc122498d80e211444c64ad58b5211fa569c2c914d30a345344a9b953611fa568c2d9105d2b3e08180349537040c2424813828e160c4098a3e852b082414a4a17841209c413780ef15350a5614a8a16959b0e642f84acb851a09c2093c127044124a610482951251066e14c85a3033609ba564c51f0d952b1e02680de902b051c40a8582958b0e6c1f44713923e1c4c39a46c3866a1b0a561c0d701312b0648185c2957f0e0400b86a6957b03c407380888da7072c0c44497892e17ec36946638cc6087a0ccc11d0332062255dc7f90b451c4e33887129573114453d4ab79076186245ac4bf11692ad61df842e956712fc47b88e0817702ec3c24a858a6a1e1a30ec03b011502ee54287e50ede119436d828d05920824336866f0d0a21d4347827104de17042e1830101de07341e080bb0c392ac61fa85ee912f19ec3a082390b86016c44b4aaf87e21f62556c6950dba138a530c45114c12aae04d84809553071c0e8815c954f11341be4aa587e210c2551c3f10c412a861048295153f00fc10f4a9d800a058254dc1cd0c392a5e24e85b50b6206ec54b80d9003e0e8454cc03109092a5e24e841f0846114c54ac3ab06492a4e10487f695231ac438f4a4989162922547c66b0e912a3629a87de95170884202c40509c92a2644c86da950f0fd42f54a858fb61e14104876f0fca0b2436d828d116e19b4342827108d61a52541c4b300b6215237cc521002e1be2540c4490b2529fe09889858dbe19bc2728985044129f62258a7b80e210fa53cc3fb0d6129de0a281410ffd29d6146821e94e701c4122412d825a0872538c0dd095529be43185be94db269c3dd4a6b8c0e1d22534c1f505fd299e05280430c4e18f216ec2dd05b61842532c5f30cc20622531c45714c3095c2cb4a5f8c4e184a52ec2c50f41253e4a785b294b7095c52cc4590b2d295e0fa86d094ab08243584a47948e028a529c2570b2929464608a4f8d621d02526c4890a2216c2525c2090afa19dc36d4a49863e102245bc2c9116e1b6a523c63b0ff929161fb84309487161438e887514651b6e14686da94831f943ed84b70fa128fe1068236947b06342874a3b878e0f441bd436586ca0dac2b94a39820e01ea51ac3d1068125964b28a338592170a4b2c8f90f1d230616c85c28e7f1ddc49a87a08e67009c2a8472d87aa154426cc02709b9135626c802909a91cae38987788e471c6c257841a8e37108406d841a8e3301dc12247178a26168238ac2970a261c4c46d85a28857051c35884ef085608ea389c13110b91c46027870d845a08ac0db81388e030e1c23b832508351b6e10486d782620872368c20d058a051c11b86cd91820bfa365c12f09c51b1e1038a348d17075451940178d16005a000c68b0001009636b80248bf31b5c2fc46158e0218522fdc7010bf517d638085f48be71c6c2f946498e361922315c71b0c55189e38d86268c1b1c6c30646a38e5a1a8a32fc72d0cbd1976395865c8c431c8c31046b18e661c4234bc7330d991a1e39986868d2b1cfc4b246898e7e1b2a335c6950d1118de34a863686231b6c18840f78db603da333c6db0da1190636d86c683531c340d4457d8e3215f2311c7170af91886389857c8c331c542be43fd8d620ff2188c6970621084e33582128353199c0d440f78c8203da012c623004918563108024802f186400b46138c26005a2fdc615002d00062fd80008bf317e400045f58bea00022f9c5f30001166e12f859a941f097c5074a37835a04f251ac20f026a138a519c1ab040528c606e84b1145f00741604a2d871211fa515c571079215e2514c3450ab1289e1c483d69447288c2c24a2580160262283c507090919c6391867094471cc438f4a2182060a0a50fc3f70f8528762928527003d286e40685b29433063c140461b8c36009250bc0c9043d185e00b86d70c2d285625b83f7085d1a06103806104761a0421a45ef8bde0002509c19105011a6e396869a942313dc2ca459b89ee11642cd4a0f8016116404b4a0d80c21d4a505c86312a91cc639987310b45282622c8598940f06b41404a0583ba0a22501c14b09d9203e407802494030c4c27249f9899217624c9c51313f11ba64c986e893ff13dc4bc49fd89ee16624fdc3f70f8927e62ad85a3113e1c1a4fbc20d05b209c217ac10502122152179c2f5004e0bca4fac3350b02255c21a49f38982170a376c6ed0e461d0c2e049f185ca214a4f7c4a7094a007a0b9c17502e60df24f6c3b3085d27ae00d801d0571279e08482f690e7160c43984ee874f0e9c1f449e3841a276e162823692a713cc4a4489193ce177c44889eb03b2152c2ef89e7118a278c4ed89528e231c442be49eb93ce00b426988fe907f051c41f49e98a960ba42e949e789a221224f2c3f31059231622688c493c715c42bb852d07d12786176802c93bf0824103878e93bb112420f49db8ad20fa41d285b093b300b417784d30ba9275609889d511f5275e08284448cab19540af461b8e56186a4eac673043923c627588f109c1258e2be8963085d1bee2f485d08c5b1cac37d4065804a019431087010c59274e104821c8dc7102437184e493a3176c2e849cf8bbe164a4e6c1f50ac1272e24486589393144c18e85a111b2102235bc7230d6d) (ReplayFast.packedGroup 6 0x1b642624c1f807a088a55ac3c1156922d635f88751169236646c8b86983b0ed41e0855898370b3c4174c1983ea0c1260bc31d10e13056017822c9827068417f45578a22155c2db828b05fd05a612581690489304605a8286981f0a5c10f495792ae16024dec9bd0909300e2898c02981b211c27049b387e226ca605c3250845302626d843e980f02d42424c058d7e2482601c4e1180320c439b85a097ff1ac433d882e97fb0fdc5278ba2824f082c09342138bea084a5fdc27d0b6d025e04c802f012d2fe6288857297ef015420f4bf589e62fce12a859497e30abc1404bef848e2e6c1224be9845a08a406c8be897db08a45f5c2ab055a007a5f4c1bb003d2f9e174854f0bb12f9642c84ea97c7096c12e800c97c3112420d4615875a037400f43fb87f617ca1ddc69708da2c142e183bb01da02f40e986150c3e18fc2f980a304221ac2523c2b10b6511d623a846d01da02fc5234bdf8b6a16c415988c697bb203415b85b497b7147449e4bd98b8222ec5cf81c70ff9276e3d889db0f3d2cce599848097af081c4b14bd5840e08da5e9c7610ef21e1c52b877a97a32bcc3d345ed863a17b25e7c1f30c210a1606e80d105092f3625b85be97970e741c54bc98366080a5e3c1ad03252f16115822f04b604e25e1c4c105a6171a1c1c31f06321ba2188c865066e0e0c1884bbd977e2ef45e08bc2977b138c3658bbc978729dc3fe815d034217c25e0c145155213b25dfc12f177b04a440c4bbb8256082c110490992121032442c03d1109236e46d885c977317742e94885863a22145b2429d853a04cc1114bab800a2eaa5dbc28d04122752502ca0502a52ed625e85c2976701e412544bf897e23825d6c3f717592ec618a84e4975f04fc4394bad896e10c25d5c33106992ea62ef854310952e9e28e8496974b0b4c3084ba3896e170a5d0c54d099a17625cfc0e701d2170a5cec5d90ac6175235ec6070d792e6e0f18152973307940a94b9785fe168c44f868e972b04fc1254b93839e070c17f435186a20d341d983de972301845524b8f896623fa5c6c2af045d2e2e030823c971312342d24b8787e61234205412d853a04b25c2c29d043a2e0e0ce82fe9703112c2104b7f877a13aa5bec1e705f12dee0c882e905112de615082cf040e1d0c3a486710cfa181c10e823716ef056c5ba4ac1891a12dc560891e96eb0a8417f4b73840e0b340318238953f0a7c54f495792ae2482493c2c5124d2dc629984b30ba12dbe18c85f296db170c45d84c296d717bc5874b6983220a2235dc03d0d7624925b3c8db043d1a060a383350d012d96098885695bf2b7c2d14b6395621ff2003c6990c16001c01e832085c30b8411c80f30b852d861ca85a096bf0b8402e823896bb16144ab843296b712742114b598d0608ea5abc445088e0cf25aac28b14452d4e0a388af915e160a5a8c03d14e92d3e1f9840a81870c0c06182fe969b0e3c1c8894c96972d2418080c50182251a5a4c0cb018e251a5a3c2930b452d16099829d04392d0e1678236968304c44a24b3f8212040c14249a1950e191c09a4161828e28fc33d867f0dbe180c34f883b09c205841a884ed0a2207ac1ec89a0967b114459dc25f0b2d2ce60fa815c9633144c58c45a78542169a497c6230c8224ba4a5c3f1007a252c4aa40f98132025407c8114966f0c7c18c8818966b1a543974b33879a1212598c2c3165f153c2e94b2d81fa0452595c25d1653015411549b1851608ba362c4330c6f26c427742fd828e018419a8005125e1b1436486030c6e1a0c0b0808905fa08f2593c33706721ffa592c2b5056e007a591c6830af92c861d5801e963f03441434b1d850606bc1444b1b840e2c6615089d4962f0a4c52b486f8ab221bc2c14b1583ea157a589c13112fd2c1e58384e09623254436f87069453168c2d082a505460e4457c497f8dc2138a441c2e70501186630c84e0902f082c31046e98256205a325c13f11050a9e153851f0b450f6e10586b0868b144c29a864b0b820d1427586eb12d6227c38485a305f6156a1a2c5350c96170437485bf0a260d1438487070dc2227c27184e10b42168c1ca80cb03460f6a382c25104850d1629a864b0b7e0ef41a285c10dd203d428985590c361aa438284e110621cdc2d0839107b91c161de838f07b9192e29a85130e861d043a286e112d6227c38584e309c223544bf85a10b46068c08d83950196185c325880302690d1629a8513068a16fc3a187450dc21c2c51484e0868b0d1429a85130e121c1c38286e1113e21d427184e10b42168c2e081a30636032c37483db8be22c3a1a2c5350a2615642ad83db068a138436e883110ea1cdc2e085a10b461ba458780cb033e17c2374c5350a26073c0e288d50dd2156a587c3bd01ea1ff2586c32315d12c2e25d88e0961311041e8c3d106792c1e189841a960b0fcc2374663807a198a581c03d010d2c06397868908d92bfe335873a95fb221c311462586ae0c92261c62509852bee29a85c08c3320c430c415f8262057a16dc2db0a76170257cc3dd002e1aba57bc47508da027c245881895eb0a6428d85a292ff2354289897f09c52bce0a38a3e828305042764af1873a0c92577c48115db00c42114aeb866a0d2a56dc0370cc50cbe1978ada95d3111c20d4ae78896107a572c49d083d2b8e338821e95c3227c33d48db91b6))) (q (q (ReplayFast.packedGroup 6 0x1ec43cf87e914ae1dd26bfc5810e3e227c6bec5a50fc535e63f68c030fcd35de5f5822e9a8f32a46a38d791aee35aa6bdc4cd005935de6bc8d771952351c01581e705d235d4578836b06ae107c017884509b92c6e58d87ea9af320cc6a34d779a8e0af4603455189e215426bac50f04fe1212516ca2d0059351e6a38ca905ee32a46a38d73901600b26b8c47f09022bc40188d6586d6107a6a3cd4719520c4c0158d6d15e20e1c1b58357083e00c40178481108a359426e4d6f8fde353e6a787ec9acb013c66c81d903be0b0c17685cd0b623594092813b09ee21c43c484e50dbe20ba6a3c2bd1a8e35b4016847f07aa0ca400e8cb89adb079c51e8cb89ad700b41e68c069a3b082468e4d69806611126b3c5350f592f463ca8bd10ed53596027804d057606f400f4d639a7e1e9c4aa874e959708245654d61911635226afc02b05e135762f1857509f1320e641877a9ab701dc21f4d579aae15d42c585e29ab309641154d5786ce0e8c1f44d558ada13d409d82bb037918662708619106234fc39b8b469aa7110426e4d518ff22d1a6a7c3450fcd353600d801d057d1a063b887bd0f361d6c34087d29a9708fc2f285969a932a342e04d47821204042414d439a86351605d87b09a8702ec3d983450f5923a610488e8921324242c04d418f920fc43e94cc399861dba69fc7a707e21e9269ec36b06ae10f269dc8710fdd34e610085e30ae934de12d82289a6b1dd43cf878b05f7081c17d4b1b8eee1e3458d87a09a670cd43de4815840e2052417c67b0e3e16043ce875d105e1f52653c2b3003d0b5e5f58ca685ab0b5416b87fc9a6311041e8c3d1087d34be15a852f0b652b6e56d84229a5b253420483f30f9d134e26884d3005934ae03a84449a53112c5fb4d2788962e0402a841f075227bc5928d25826e08c25c0c0551701027e04f88189a47033c05b4d218bba33a268fc06b04d1347614b8c5115ff2bfc1384bb98a962ee2652c4471949346e33481c49a3305441254d1782a2092268ac2ef00e6092a689c03d15bd2ece1778bb29a2307642ba461d82221872687c0770889343632486129a1717a42ea4aab8cb209c42448aaa9a13060c0c081b10405341e1268c729a0b006409c4d0385ce1762680c54703fa15ca67fc1930a1d2d761f88b5c99fb27a42e98549005916be2d7822b00a2231a5ecc56d0ace06f2590c9dd17c203645904b75890211fc0568acd870e007a0d0c2a10d221cd43a18b750602200c48f81a117b203145664905920a241c22c84fc91970bfc465821c99f7095c12a800c99f3112421e4cf78562286267ac4f708a633ce12a859899e309345f44ce9923233a46764cef88a613c44e74ced8b6616c42528b2499d716d42d88ce98a5a2c92673c5b719cb0acc158801e99c717746718919056227ba671c5dd17bd098e1148263045d304e0d38c129707068c5c14ce18d0e27da66fc80d0b6d07862e985d503c20f540164cdd84fe32d266dc5450a8e00b266cc049188d335e1f887f699ab04cc27181a70439334e291850e99a3127c24d801e999f03545944cc180aa3302666c1b70279332e0dc822e99931334663c4cf00590eae1d583ad0845331616787ea887710ec51c4cc3828e1e62660cb29045a32fe0db8cbd81ba0afa510c1bb037208c2434c585058a21a21e7c3cf090e00cc436465b8212288232ac65509c90bee0a3813109ca1b7437388110cb619dc11b815d05f6087265dc49b090932e665a850e90870b144214cb78a86143c2e98cb583be064a659c4a1094632c65928a1a97bb2f742d84caf81b608aa567c107159d32b61e5838a995704940de4ca98212328a653c0ad050d329619d843c994704042404af585de2782434c7290c0e1c74408871f0d0e227c149820d0cb22d1c57a8a3f04e209bc1cc80bf0c1e2e4c0908868994311cc23680ef0145327e2a485d0993b061c0de4c9b820a00d20bcc179001932661e18ac4992f01843a64c9587e22722649c0bb0ef532461a28786991f26b44818b46991b240c5194c8b913e2d1a478c33511e132263bd820d0ef1321e59a85a0990b1eb43b28b1b0f1d320e09887648e571cac3b14c818ef60a4c5e94c7f820a0bc263ec019096131ee28987ac90a7175442985d098f31f1c24687da98ef0f0c1cd83ea98eb0af4243847f01a20ea42584c7382a2090a638c0d9058131be12a815298db0fc44b1857d06720cdc341884298d71b6c4658a68965f0bb459748b189a222c2634c37906f60e8c1944853820a214a58cc7d316321daa633c1e50059252e103894a895b033400f44a98952006c2564af787e62bda632c26b12c9318e0ee819298c30f2c19e4c5f809200d262ec8811299316e173824298b301c4127824698af0a5c56f4c5580aa314e12c822c98a30a5c2d14c4f93ba00bc42a4c4d88ae312e12f859898930b3c5ea4b5996b21bca623c455083d311602a822e944b096422a805514492c6e2898b1a838b0c0418281c503ed310e08d84e2988314fc2e081cf09d930fe28e8610905f081c417419f833e07da61ec5170c1d30ee167814718731bb42764c378e8623d45524c35827a0612619c0c5060130c61fb84b7124130be0788430985b0a94615c4950b4930a65bc88f8984f095c2cc4c2581360a0a5e7c1ef179d308e28d81f30ab5308635a894c8db32f6418044c58bfa) (ReplayFast.packedGroup 6 0x35bc3f1841f045e12246d34d7982aa13e463a81e11af235ba4cfc71f0e3a36e436f8875133e36f629a879b11821eb26dcc71f0e3a1b7c43a85bf133d35e6263802d06d60d5c58384b30626322420f8cd108ee28f4299858311921c7c36f899e960f244419482bd003a121454d803308820d9e39684dd0a1e00ac0c941e182aa13e41b5835718ea0d9c513832b0626078458387af0fda1f9c6bc85130912138420f8831009e1cdc6288788960f055427c832b18ea0d5c1b38a2703c2133c5838db599a236b623b802d1a17153c51e4b0782aa368c27c836b06ae0d9c5138c75099e0cac0f083231a16107c01b804d003e223419586df0cde00b42a781f9031a07a40b38151037a277c1458dad160e087c3c54b078a262c1a6d6c21f0f0d342e6db8489083236b466841e1899e0af4016854f0a1e17a40f04c7582aa368c6858d6f18ea35c4244841919a236b46b787e31b4f160438f889f1b4d36b609b822f051635fa6d3c717123e1e1a685c1550656342a6d1c15509f5354e6a9802c9aaf13843fc8c509aa705446d74a8f826e08a23f7cc510f09158e1158175045d09260d7822e82ab0cac0aa8d470d26158c6d184f5073a36942428a99153616dc259809b00660a2c4f58cdb0492143c0c387ef0f560b246328a8f04e51fbe3d987ef0f42160410682c50e3e1a1c136456389fe0d5c1b581551a8e1a4c47785b70ac6354c1918b251b093556167878e9aa7351c19482bd003a11fc2428a9b19fe00cc0158d529a770a5c13a4c89805e11020aacc89062605541d48911083233441928da306ce34ec6aa85090162121c08380349aab34ec2f180b10aea06c40d98035045e016c03980bb163635543d74d3b8bc6336c2ba81ab03f6143c68fc3890059055664481551b4613d400e839d064e2a6454d8cdb0a1e064c20f802b03fa355a16ac24b1a3e090a0aac15505aa142454d42d582aa13fc1b3836b191234ec0138329003a34e20aaccdb09fe32246dc835706d60cac16a8323083e2a641c4850d1b5a00b40aa801f03f607a216acb1b06260af423f84850966026c01984411b6a0b544ef89650e861d043108da71a7d36e664484ff06d60cac6dc8d3b883e0c4c02780bb1a761eba6ddc077088136e619482bd003a11fc24281030066336c2878da998c6092a644cc89075218941928367144e150c4888cd11b520cac5ce4db38a862e746d4c4cf08ee28f40164d5593be160c38f871d0dbe19bc408872b19061392395c9370e55322619585430ba636a427a8db306d636b46dc8c890646107c00f80311aaa14342424c8986260af42878485030e026c3f085850e3e1a1c4ef8c891a7536e66da8db7809e107a6dac329057a00746a68485027200c41174db386562e7426785430ba636a41b5880b1b5a36c4191841f003e00c4242804f0a1a35526d8c2bd005a143c24281dd1b5f00cc1254dad80360ca4026841e9b530cac2a18af1064a0c9c6d284ff0a1e121400e84c9030e318c04d80330062092c20f84611a9a35643f085810e3e1a1c6d44dab8fae24843df4da993be1eac644c27504ee0a4c162879e93bf277c644473f85b21e4a16ac7b30fde1ddc3d087cd041a051c2c3871f0e4a1c7436f86b11076204427283f50e7e13b411b81290bde0efc16a424989fe09346c581670491369e343866f0e560a4c4fb4da595e20c941d4847e9b3b0b243d84d4f82621e2a6a3c49d12212c6e3d8879f058a204a2a8c7bf0fda1f5c19a88728657351c1d48d4f1b2e0cac24482c3062618941948325093a33441b384f7031e36742a8838908f60a1c1458beb1636368617282e300592c6e69a8b1b132235222a8c50f03ce15441ea88e69b3b0ba41758d9a9b2f13c41924d6183be07640de4d4f9a8e365c6ce83a91b42368c6a7499f8fd6267c3f84d4f893a0b0c3f28d611a9d368e27a83249b4313ec6a383a9064a0d9c6ce8d9719a2127420c832b0bc634446d082f9020a02cc01a4da185ca063c6cfc02d19b60e242874d9d9a8e0cac17582e90752189419283671b3700b4513c4cd0a9a289a6ccc4c90879365e4888d469b2b32043c54d9181761eca6c6c0db01ba08ba6c5c24d0459352e0f385d095d72bac3dd4af3849e08b2195cd47065611dc6b6810915e60bda69dcc8310e12bce08484cd15ea0bc2195cd47075218941898d8906d60dbc1b38911083212741958af305e6362c69d82f71ada352c6cb4d3b9a76079c17b4d3b89120b0c5138d8d11a207646b6847b09f600d411f817d024a34ec6b08d7895e712742788af29b0b02ec3d54af39b163612195cd471b12244420c836706de0dac19583a90c4a2bcc6c88d95138e127c2e8858d1b32362e0828d8a9b030a346c04d99822a0bc404c8d6d00f6365e23d80349b2b12742f48d938ba2271e0f382f10202271a6c8c2ef05da36346c7c54d00593636513802c95e7351c6c483670752189424483130a860ca420c849d19a2289c2a1884d15ea2bcc1788c7f1b17040401a4af389ea150c16181df03b215d46aa8af30e6a362c409c7b10f3e1fb440987749b171694145822f024a139441887250b0619643d74af38cfa18042c187af0ee62bcc3ce4d8987520c92195cd470656042423b84c71b0f35b4016432b9a8e0ea4312832b06d610f2195c3a90656104c21e4d8585ee178c688c1e71a21360e01984869b03)) (q (ReplayFast.packedGroup 6 0xdc437a843d0fa1384e38f86df15922d84392883b1c221ca4303871d10ea227c2598465185a17c470485c1117614cc3fe80e906060c040f582930aea1eac28885270b4212245ba4e11828a14fc2764d9d858636745f582810506063c09c84ad045d2d2e2608b4b0c2135be3e5831f1ade383e1cc84e09c1b063c00f4e0b8a22138a619c7290c0e1c7c44f82a5186616925b0c89f0dbe14745b084e09c131c7c36f85210e3a21d4392883b1882227c44085bd01ea13ac1de86f50985381e40f8b749c0b14fc615c2d10b812f061c383ae974b0aa46154b49862625f40494a77835a04e237bcc2d17491bd626087fd0be2125437a442d828e10b237acb490b49148618f851d09c110b6277823d085a03cc26141278a421bd437b8617007e049c2f540138262160c38f86df09ca0c645a083970e4a20ec3018bc10e52181c38e887514ee14f400982d31c09004e30d86f50a42004c5de4e059826148437a86f70c36185c5cf829f060129de09885830e3e1b7c27283190b061c9441d84eb09da1c7443a88c90b820ef407a8a76961f0a7c111469b8b061c7443a87251076232427585c1161e0c1c34d83209c07013c2114e01841a2b2c49b80eb10010ff622a87f2800300041fe4dff888a0d7c21f4ded9bf2334457643df80ae37b21a6c5fd0d5e0d321a7c297041209ba1a6c34d069e0e3c1ef4dfd822218426fdc507050d21f62e185bf0a6a21f26fcccd1090137de1758df585d200b26f9cd6b106537c62668c9e9bdf0a0c23c8b9c9bdb33442114deb805e10826f4c0b510662c74141848719a203746f3c39f0961379663084449b9f106c211805508c131f600e8c7c902b1dd43f6879f102a1e2a049cdcf0752024c1944ddb9bb6054a3f4c2c914b90cae3b481470f25024e6e7832b0126334405a8b1c8e271dc43f487ad0e261e1a6f1c7a30ece368c3c84de18fc632343d54ddb83ba376a6efcb130e6935be6b787ec925b1e4c49687529bbb1dfc09887689bb7075c0de4dd982a207a26ebc3f1124137561e383d50ae9374e2ef89e89b9f0cac0498dcf180e26ee23e89ba9ba3133c05a8b7b1ad5373e41980929b7f08042ba4d4f856216da6a3c7770f1a0bec3d04cc582ce07a2503cd4f0ee921f6662879a89b32c1c3ca436797d6281c6bb409386560c4c049887d06ce351c2d885b70b1616342f0828b09b227ac194832515ca13dc54c8d71079a36fc5e980bb1b971d9417d878e9b7f1c6426e810717dd136604983671a8e16c42c585b7164a0e7426c8a9915c913661b38d47012616dc592839d0b62163419384f715321c321b3c0931b7e21f41b384f11b2e2bc400e83a91b8a112423f8a9b09ba00ac2a28cfe86d700ac26c4367812636fc43e836b15e20c9400e83a91b8a112423f8a9b06cd371654c841e86d7024c27b887d1a8621f404984f706d6179446688fd91fa37143f487750f3e371e29a8c3a9b8b23f46e1c3450fbd23f647e87f0962f00bc5f74a698cfa181c49b879b14d21d8a47ec7b30fd61ddc58b87a090fb21f404985db152e24442d8487d8656024c6df887d11f9320e642877a91fb2bc41928da50752133c2668a99005a107c2a7858b0ba521f619580931b7e371c6e2831309ee21f46e187b090fb024c27b832b1b7e371c6e2831310fa122447e8c830f5a31ec3bd88b90ff2169a47ecd790e6a19c460187710db61e1a43ec4f706d6371c6e28313083e00dc54c887d19061eb43bd88b9054223f243ecdcb0ee221f43c34dcb9b9636542898d569b9b1fe42704dcb8a12174c017858d17dd371e2ef8b9d0ba6133c266888e9b8b3714578832509fa0ea46a6825b153208aa6e2c7e309ee0c4c6e38dc5091210646e48c030ee21e6c6d18ae195c219626e4c2510e19371e3b287ad18f6138436f870712a214cc2e9858d0e2137161b58db68d031a043c34dc18cda20446d14dbf812624441948327057a13c427b87ab1b7e370238ac7690e2a1dfa6e0cdc10fbd370e3ba878b10fb04c443e86da9b831f8c3b787150f0936fe6a6801d15322f126dec29314ae1e4a6dcc76f162e1e626d8c7691b461e4a646cc8d0cb1369e32c89031359368e0a389e29af31694149891f0ef535be3e58c210fad29ae53589ac94bb29743d94aaf955e1f326b1cdbd0b7d34364d687aa992f09341144c758162120260cc2c90f5503b607680a4933f161438f86870f56267c3cc48ad8ede30643ef46d38f8e1f443c288ad0eb109d613a86d304e1029e053801e97a31e9c3ca82c517a12c1e4908790905f1f0c49087b483c3343409a4155858a1e4a049c1e11a8e05542d885e703c2351c0498a9b057a133c6b84169805e05a21abcd630f1d024e0f08d4702aa0cac27c84fb06d60dbc1ab80930b6e0c8c57285b11ae20a2c5928037006203642f382b9166613242e481b3035e00bc0b489df160e1ebc3c4879d19b20b1410f866f105d2c1e66c802d03d2162409f871f0e3a19bc4088799043e08ec64b87808127351c19482bd003611fc2428a99006612cc583809b099a1324016854f0a1e36c42db81870516045404987e10b021c7435f871f0d0e1e646b1899f841a0b14136472d84ce1c320f0c15506560c4c6d18c75096607846b7872d020e16040b4899e8e5b055427c836b06ae31d40f08b071af21cb426e802b0712143c5e38193035e369c20c8a989b4f) (ReplayFast.packedGroup 6 0xb24104871f0e3a1ca40b486b110ea181c0958ab10db21b2a71ac0131b86179c2518a1a8a0f02b428382d69c67370c00985e7196732cc5ee4dc39b861f92510ca2119a11b5610d84e48933005c36a84989b87004c6e187e281ab034c06a822a8ebf1d3c32c875e9c631f4c1a287d681db082414b885d0256066413a80ed069d12562ba8ac50a1d100622a8bf686231ac410886df0a42125430786a108020c442f544018632100435882110bd5004e00987e491cf0e244734de7806a121c06d8de69517082434a418b83160a02216c49d11dd073e50e8547147905a636f866f15161ac2009c7e1002605a40e7842c9c5f207c23c8e2c839f290c0e785810e3a21d429180930b860b0c6538387075e15ac2d845b999ca16e20e7c81f08f2160438e8875039e38b6158818f050d10b6009842d02d12d8e10d8908885b10b452141cf94661eaa009c7e102d2073c00946cb851a0bfa0e7c4b3039e148c04983bc839f13d42918093039e13d43658b629a371eac104878496c71604392883b16c6305e3dd88ed0fa11b2e27a84890d961eec3e3831d1841073e25981cf077b127457741cf8b021c9441d871d10ea109c23286cb16c6170427584ed01ea073c1de84c296c712cc23f83870a4634e4240809b0b0210b438f86870b7a1eac56587848d9716043dd84b3085a1c9441d871d10ea122468d85c109d613b407a81cf077a1b2c18e8c171352046c5b14d1b903e07fc244852308ca16f41e0853f0b021c7c34387ab0f8e130c18e8c1701de26a4092857b04e209dc1458c9c959b026c565442d9c0e0ac46b241c5818a07120b4c7e11116346c566842d0026160438f86df0b860b0c4b28b491c5a05a42114e2d891237826fdca330ef5346e44587e31bf610b4566801302b2160438f87290c0e16fc2e1889f03a60ffc2a9846511c22d8468d87849bf710b40098d5d1bf63344715c387180d37ee6ae8cd1108e0b5c00f827f07be37ec049442d885a1f8270ec15100591d7612c875c9a370a9c150891f05a6125c01280c51a3510b63f18acd1c3a1f1c56e85810e3e1c9438e86df107621d44918c410b86147c2164e1d802613d43dd4acd959a1f826aec5271c390a6628f82990b452b365668a1d0a4e1444259801309ea35746688df908fe0334712caf1084535762c0871f0dbe1eec49187c6959b1f8c2c08d5d09661c7c44f8e251c4e12245664e259aba12cc7128acd890211fc0558acc9c4b004c6ae871f113e12cc24485a5051638941c3801f02eb036c0ba8d8c9c4b121c018856282eb05d41154d5d8fc612cc6ae809315de357400984891c4a38a62c0871f113e389e48f87849c4b122409b85810e3e227c4af89869abb12cc63e801303fe007427a848108fe02c41c48cdb1ab9388e2448d789c431efc49187ca993737a464d802c9c3f007c5f580db046132be657801e9abb0fa46ae42d785ae007a70ec2ab03fe063c09b81bc8ff31fe447d4dfb97d637ea3fcc7f91005386e265819100591bde16886f69c3314f419c84ea8027004c3f04e1795921fe41b84d65831e30421adccd116e9004e27f8013095a0d6c24e8523012616dc69c842301b2007c1588d8496831dec5a08764919333441ef80571ac90d6e009835b09fe12b43b78e170b12232438f871d0a7a14fc43a85c305a61ff43f1866f113e1b7c5b08ac90be20a943c285a5026203241114e178b021c7443a85c30586211c521ca430f55211e5f58e1286b713fc009835b095b14941c383e70646126c1d7435b802612cc1ad852719a237e425688471692108a1adc76f11161604049801306b6385c2de8d0c9c2f180470b80bb1a8a06843bd4e179c06122438f87e3140f227c34dc6590f550d6e392883b1c221c7c36f889f09fe004c1ff834306b60b0c2de8e1317d61f8c5b0869b09ca04c43c2435b802612cc2e08533106612241ad828b1af90d6e668818f1c2e143a009c35b09fe281c3b785230126004a70ac3b309d5004e5a580131c29385e23d82869c2b160c521871d0f4a21d42e182c3194d004e2c1871d10ea004a5a5c523070e0f9c25083ae8027170c291859f0aa6004c5a54d9d870e0f9c1d74ca79c2633dc6534d39964a16da503c35b1a721dd43b4858311921c7c38e853d0a7e227c43a8371085a170a093c78b140e23ec66a84e50632049a69cc35b09fe1f1c2f185830aa623246ce8533003a14941c383e71a7215d4704c1d50a1d367638f86df0e3a21d42e18e0915923672709c283050202b47064e098e4a20ec708871f0e3a21d447085c3085a36766ce80130f1510b644f8b610ded0d6e27f835b0ede160c21687c68d970b0c16487a519ee381a216c5230aa610b438f86df0d961ca4303859f0026304c5a5ce130f0910b629185530e4a20ec708871f0dbe1c7440888750b3e119400987851c2622ec5a5842d063e1e642708e09073230843e84b4b9c261c7443a88bb1695384e16182c90f56238c67b881e96971c9441d8e110e3e1ca4303871d10222204232842d0f3238245a587d09c1312cc37acd5b06be343a1adc35b0eea1da42a984650b061c7443a87251076310439486070e3e2d8444f8c2d06e2382430b85f1117619a43fe81f701d20c0a1b8c51f0546168a1adc58109fe178c3f1871f0dbe2b245b087251076384438e8875113e220425984650f8e382470988bb06b6)))) (q (q (ReplayFast.packedGroup 6 0x2a9439587a48ad312242c4871f113e32d401a81051b3e0bb41fe445b891202542c4871f113e0ca41ef80130a86007c1c38cb90a1e318c16a83fd9af22c6a1efc095065213fc049801307be17745a5881f0b710f7e04a832900260ff46ba80ad002637441ef43fd8026150c5188e490026150c1fe83870a1e33746f743fd8026007c05683df0b9a384a1efc013173a229c6fb43298026150c0c983290bba37c42e885d3099e361c23b86928653004c0c9854302760aec1948df10ba2174c2678d6100590ca60098c7d03260aec09d8bd9031a3324118cb9d194628b20c9c0130a86063c28783891bee26ec5ce4095812a064c50e8527055a232454a4193812a024c0c9858104620ab600c83de8463024c0098231070e126c71b4231803e380c09b8d5d0a861c7440889b1091208c414581af0a1e11dc23d804f006a26746c5805b0586228c3cf89410f6108c609b89868327025427f84ad0326232400f41938026025404985431c06064c2e88df10461064e2b580130126064c5d08db28463133c6d6419389fe0ff40098b9b0e22013c13384211a2a0bb41af8d9a82eb2fac6b24095802626c42a181930ace32dc2c0871f113e1b7c50e8511055a13d422d81750f7638842d1828b009632dc3e885d10966133c4fa805b012a045c0bbc0ab01bd025612c8177012905d60ba8a1c82ef05dc11842ad802626c42a181930ace149450e85690a2213fc1568a070651314e5a387aa865332dc2c08c53001a117c194837510160d0265bc4c90ba1314e028871f0e3a227c35f80ab006a120402d806d00d612cc3e88b1b08622d1c69f4a079362150c2448a07165e174c6f88be985de00b2503c5830e3e227c2d08b1a855b14942938a1d055a02b4469813917d208bc0288266925b387c00f4813863a1eea2a8cb1b0b061c7c44f87d10e3a1afc392883b0d0e1c9c2a887ab0f320c44106819a8aa32c6c1abc583140e1c7a0c9ce4306ae064c04980130a86202c2a884f5009602ac2408485006a133c264850d005a07f424a85cd03d2341c0b38c5300f5154600984ff0aa200347278e4d005a012c176872c8aa3006409c84ff0026014471e822f15e6033c2c08481006a1c7c392871d0966016c41d88110d7e2f4455284310ed21e4c2bd842a86af390c0c9809300260d5c00f8387178215ac65b4357802626c472585810e4e1c7435f88110e4a20ec38f889f1c86064c2a18465032a204c40584f5026e07fc19e84631b3236c45ce84b3099e00b40c681e91a0e06f409f8357051615442d287d10f320c44106892c9b6306542328e4d005a358414587c70b021c9c38e86bf0e4a20ec38f8d7f0fa20c443f1481389fe00340098543032a26c42c0871f1c86064c049880b1c9e39341618465005a0bb42c182670e4a1c74393870d1076204435f8031090212cc264835717a2204c6d84e4f80262e742e989f9146a15ac7204e4d899e328a725ce430326004c4d88e4b1c9a007c15f838715323562726c13718a5392e7218e4b0f4a1da42c1871d1022368c3c9824f00d62fba725c093032613fc6ce801f032a390c00989b109fe1604393871d0d7e2044392883b0e3e227c2328e3d008e1c341278bd11c962c6a409c89f1026392e34d831187e20c443d54e438326004c721801b015a211c5bd82eb1be5390e0c980131aea35747214d758126150c00f8387178235d42b585d29c87064c04984ff1b3a007c1558d648327004c0c989b18bba32ca0c9c4890026064c3e589b109fe160438f889f0cb2390c3d24e4993d2174c723cdf11c8b0bac0164dbf9742331a0c9c013136213fc6df8e4302ea31f42c0871d0d7e1c7c44f88810912150c25883871972143c5ce89f9032612cc23c8d0706ae28e401a8037128e19643eb4e439c8605d606e81749c8731f42a184b1070e143c0c88e3f05d633746f8802c9c7f2e846638b9c9b7f36fc06d80dd1ab136fe12c8c7d0a8612c41c383a50a1e36fc629c04718a536fe0b881770aea33745ce89f9165a116c04b49b198fa13d44d88dbf1c7e31f400984b11c86387e1c38cb69b7f13d463e8013027236fc721801b01a2037470f88d304cd390e2b584f5001a31f404980130a8612c41c3850f19ba2e744fc8a351c83117c1ba4e3f827236324d8c58113621c7a6dfcd8d18fa150c25883e713d236fa4d8c89f09ea31f409c8489136133762e68cdd090d38f6264806d1bfd26c63f185a5008e26c2623c053188d070e41d870b0a7213b40e1855a8027004c3f24e3b81ca044a71bca99084538ce40684a31b8720742da46518ca2138a36cc5830e3e1b7c4a28651870613822fcc031083d0c3e2508ce50b6507260ee8156802738cc6e1801309f6056436c87e71c6e0a2c2f381c9103a38ea0e4c5350f121ebc1648209135a1d0c3a0867112d6188434388d511ae0c3c1378121039217e43288665029e06644c54e3b99ca12842d84e378026370c2f38e37101a128c2da4e378b66370a558c191050d1b666e18e370db22ac440e8e3a9563004c2f38ab10b62370a71dc5350b061c7443a8d0c8db338dc5588e331b86004c2c1871f0dbe2d242f385b1101a207406c84230db138e61c38ce49c6f2ac46e180130bce16d271ac2cf12551b663c386d9051a1eb2558ce331b86004c24e881f1c6a0a2c15885830e3a21d468685350db31e1c3e487ad0b02) (q (ReplayFast.packedGroup 6 0x36f43b44c9d992e004a41ec01311fe13c464e8cd509e613c43d580bb192e1f443dd876f066a20f43cc4cdd84ba1c4266ac44918f533164c286ea996f08343cc4cb58c4206824b4c76b0f0208244b44ca38c82188a0b0c31d02c1237618e822b045200dc09288dc993b004c47f84f30f5602ec00984f1193a1eac27987bb192e2f9e3b787d10f8e1e6419a83f117cd327600988ff09e613c463d85911b0a3274630848708fe034463e82bf027208a263dcc7b087d325e1288c96993b11146b48d83090200bc1c384b101ba08aa64bcb171b91058600282d902c1318e4408c6312991b16362813f04851cfe39f87a498c7318c2064c7b887a31846c148c98f621efc3ba88c90f3d1ad635a894698c7032424c4be7841a2adc49a4383807e0e0a009c0130fc12bfe1068293168e0b1457f4b4b83de14e44c94acb8f36368c3b84a478052357a496c2ed0bb1004e04a801309f505ee0db80cf003d004e009817b0a9e1b2e2a685f7805a0f4e28483d289f30bfc18081c101c617da1cac3951c1d05ee009892d148e025427c86cb02f632cc5a08c630bb11b2e009892d012a13e42c387290c0e1c74408871f0d0e19bc5238be713be2d2c63d8c970d96120404d8acb0efe335c3c046cb903e14ac3654c9798f605541628cd70f291b2e2e885d90b5a0b0c3654c7b8f4a335c3d34b4b93be2d2a5f3c013125a161c39486070e3e17442ec8be718c7202c57a4be785861a1c337881f0b5216b45ecc7ab0d971e1410487fb051a1b2c092826f03d632720bdcbd902f611fc1c385031a7105ee6598013103e12842d485ad026e024c5f3802907d60d041178229008e05ec7204be7826e17646b082f097b332cc6ff89f918fe00cc24084870a06207c2d681371ac12d2e6ff89f900b60b0c11c87989683207c2d68a8b826e325a523c49d046128c60dd822e87a702c424343cf87a60f3a503cd79140e1752496c92d0fc526c619c8337108524b60098095125a17542e881e70a9a00b408089b10901210e1068842940f122465149c58a262d1a4d8c4890b061c7c44f899d8b4216941498c7a92830c1c275463b9a8218ec3cd492d812a17a2464c335107b368c41e893491470bac6f44895819e0afa262c0f3098914be40f852f148d20662e7872b83be334c23b88ee8dfb083414b89d4812b02543f046939b461e7232fc1370e1918ee10686b08baf0b9c67e456d8a66340a2b3c80109dd08d627782350d2913d63da87b70efa0fc4545441d8f8623b43da43fd899232dc6f88b9d0a9603b4016435f85da174a076c4c9020a04042438dff1bc9025600980ed0ace02542a185d1099e13346fa85d2812b03b450e80b90026150c2b38cb70a46144404a85810e3e227c6f885d10966133c1af84f516822d1c0c98b1a86bf160438f871d0dbe19bc35f83110f621efc3c58dab0fae2514270820919aa0fe4095831b10310c4638f889f168e1c7c44f88030ef508c66b88aee83272cbc01640ed81da0c44216819300260254076831106be0ff426784cd0462150c049856d09ea00b409d82bb0bae107449645d78576150c6b085d28adb13fc1f485750aa307f4016435f80262254188c0ed0126025400985430bba15ac18882bb06be13fc2eb84cd099e17341fe8bc1005a154400f804d084515462b68551031a33122ebc0ed01262bbc00985dd0fc602542448e2886bf004c2ee809506220aec076809309ea0d7c26684cf02760ff401684ad0aa2007c20ec0ab009a107406f8455022d15460c68bd887fb133c2668db486bf03b40498aef00262e740768cd10026177404a8311057613d409d8bd9031a12242c4871f113e15ac1af802d05de0ff21afc093144e0e241af848708b700c42104311802603b418885cd1ba20f7e668847916390c462a1835b17ce063c287899d071239120c9c0ed0026064c6688dd116e908c600d801d125903b6009854304620f7c07684f5112a1334267802d03fa15d424a83e9031a387a118c3df01da13d404a801308ca17742c0871f0e4a1c74393889f10761afc3dd8231173a12cc26487d108b635e43d582930b46147c18887c688b7375c3e542318026173404a80ed09ea0f7c2ee856d08b615ac0498bc10b021c7c3dd866f0dbe0aec11881df090202ac00f81bd024a1eac2a888570f95154642e878488b70b0c2c0871d10221c7c44f8543091231f465c8cb5070e11ec00f80db006a016c0828d9f05da277c11c879f0cb21e3a1efc0130a860f7c2ee845b0bae38bc349445b8bba116a1efc0950026150c1ef8e4888b70ba472343df87be116c6e88b9c88b728c414081911c7d0f7e17482eb0b9a37cc194ca31024f02d44e28c1081db0254009832901da207c34940ed8b120f7c38e88110026150c23280ed196e37c42e885d3099e0b0c01682ed0f561e6451f8551065503b6009809509fe0f7c22d83290126367400f85430aa615b405c85bb0156202c2428481099e13242e6802d0a1a162438f87d1037e1c9441d866f0dbe11940f4813f0f5613b427783bf0a820cdc37e863b0cbe17bc10880ed0f961dd46b7812681db1eac343866f113e0a4c2d18cd70a3e03b43bf45b98b1215a638f889f1af21f8a22dc013012a0f7c2c4871f0cde0ca438e86bf1022150c22d80d101b615a45d08b9d13f212cc26784770fa200b428781dd006a0b5402d8b1b13be) (ReplayFast.packedGroup 6 0x8b46a6804b09621202000c4c1112a000453287c6800313040008ab908a2097c21f805b0c3100064bd8013098225e463d8451000229963d587df1a361e143ac82930a26344a000c97b084e130423287a50efe1f242898805041200024bdc4c1112b1f1c3ef8d1b0fa21e141f88b3510092086226802d020204146f28486898323fc26046f595461d0a260c82109821f8c3e387ab0fca0b2414986f50f0a346c05d883904be1d6237ac7e504a2096c3cc876f1b4619ec37a84808983208444a84c0907300f432fcae3034113063f287e30f561f1c3e883f10cbe1e1468d8a550c421d0439a8d0d097e28cc4018c2d06e214fc2608c3e8cbf20843f280131072197c2cc48398f8e1f441f887ab0eb225ec41c879892f70834358867b1835197e3e387d107e2208422c87bb11ba120406782bf008e197c116417b806208ac1168d4d02f522560098599089a366241cc481006208b41158dc9026e2252410cc7d197a122423287e30f8e1eac3f28de10d360a4c1648da707821cd4397853f0d6e1a144108d1b041a1e6412884f4904309c431080ef07e2130a280c451189513d62bd883904550fb641387be83130c7441e40cd8f562f9c3dd4013802606241f68a97093a162c20f848108360334406809287db062400983ed13a2176c2ea81e70a66167c232882109ee13cc27a8aff05e20404280848914ca1f4c3de87c9063a23b44bd894c909f1f4435d87589043062400983ed0bb62c4c2ea89d103ce0bc408088210a03176c4e885b10a02120a410c01303120fb42ed8821109e2c4c2ea82c30946286c1458bd31512277c3b788cb83ea04c44654a898ee21eb43c38a8915952c4e1f68aff8312004c4e885db0baa2b7e17781e71b1d213e0c489a307d920861f6818900261fd62ed8cb2882301dc5f743ed87da004c42787f509ee13cc6cc8c7b091211443ef87e50a6a1f1c3d587bb0f0a1d6401e89ad10421042427c0130fea13dc42781890b3e11943f28ab78a6a29963e389db8f7623c43e8484f80261fd427987de907b2bf420447f587da36123bdc767176e1df220ec31d0dc50fb60c4801307da1dec27b883d023705643fa82150fca1eac29a89ad0e8625ac20e84ed0f761b8418e88570f3213840d2811b041a268431047f58d9a1f7a1f6c7f50ef6004c27b83270312004c27b87e50f5632cc5a086cd0a6a26b43a186e112d613b409f885f0e0a041417b802b07da213c2888529133233c2427cbc11a711fd63bd883d0026096c27b87f4907b004c27b818918f6162c65947f58026062436687c90f7a350446e8b2509420e1c23f477b8026062436687df192e1bf63f2876f1b8e1e62366c5e11a5e207c675431b8d9a2f52185cab711d90626009831b0312112442a8d9b09ea34f46f541898fc620f43fa8013031213dc18d84530616144c37e89df190632045a382930e6a1b845a48421006e2b7a37ec013107a1fd418d818908a613dc6a1830b0a261bf43b2877b16261c5639a88048dfb004c28984f708a62d1c39a87370dc21c2c5a484210dfa23ec3b746fd8ec2254429985d90e2a2bd2185c7ad0ee21e1c0988bb70616236a0c4c1890fc50c2e24485110126106a0c4c6fd0636366c1ff87f508ca144c0c489df109e1e9c3c082970b46000639a86e10c4222e4270830b02560002427c7ab13be144c5a387350e6e1cbc33e896b0c42070c34283f9109e23b427584ed0f221df419c89b7858a3802427c7350dc222e439786850a6617641618785069e04ac0998a6483131bf441e84fd0fea06243e847158062229a0c4c2330f56144c0ac8b470e6a1cdc39786e112d6070c34288b90f0a082409581330c420fe42f985ef0cc219340a784ef09da0efc0c4861f058e0d3a37ec83d0fbd1bd604d8ce086371fd441e80131b361bd418d84f509ee37fc02d8d950c321ba66c087b08c3336544ef8c830fbe144c5a387350dc219f447d89370ec513d6427801286371fd437a89df107a004c18d84f709ea1ec43ba879f0f16051c54489da89eb004c27b8c83136e144c6ce87a50efe1da437e879286371f8c37a87f5107a1f7c3d584f50a26277c3bf87930f6a201457f87350c3225fc62b80bd062a0c6c37446f59b36004c3fa883d0dea1c524dbc7ad1a821dc452587868deb1bd40098c7b0b16175459788b117d11c564db87e309ee1c543ef87ab1b3b144c27b8b470e6a367458cc78104122c626cec3f11a36188238ac7c90e2a1e924dbc7e30f8e1f7c3d584f58a262d1c39a872f0dc226dc27a4d9b907a0d126ccc48108fe31846b44d0f88fe31846874345868a1f8a486c1e302ad1cce01487328a630eb429848539bb635b412547f58fea214c00984f71b4a004c12d890c8feb214c41e84fd0fea024c1918d878a6235d60dd8d6f8372261a3fac83d002613f422987f49aa317542e88b2f0a9a2fa2486ce03009e24346684c9d8fbe36e43d548538fc632746a8801310a613dc427cc7b0b1603b62ea85d101da22c44274853802620f427e844d1bfe10f4429858d1abf00bc3864d51907a0d163ef83450fc9318e18e87c091e30fc418e88ed11e21bac28b851518c51b16455805b0d8932763f1883d0026327427b87ab0f8e1f7c28987bb1aa226da64ec7ab107a32746af8d6f0a2635c65a387350cfa2f441f88cb70c4135be3b8879b0c7619ec6d14d5f8f92))) (q (q (ReplayFast.packedGroup 6 0x228a4a5c4b1068a12c42bf80cd0a6223f644a88a3905a00b244ac0b516f520b626788a28fd7116437ac4f7189514c62668ba107121534404848718fa14c413f850e8c7725ac33e820716e618841fc8b270be613ac29b861e896315fc06684b10a5f17842978bde89631e143f187d109621f943f587c707e200ac014857f019a18ec3cc86f5091237ca3f5c78509621fac1b584dd020e04243f187e50fa21f1c1f8863b0f3220661228c6f04951fae3c287e30fa21f1c25887e50afe03341f8863b0f321bd424488328deb0fc448f87350d6e24943ac8257141220b43dd463b840e0b3c65a44b18afe03341b9cdd30bbe37c466388fe83af157c28a83dc8303083452840cd819a1f820abc1850302075c0ab411b8d6e102a066c7ab000212cc1b987c7019a12c41b589e7023618ec3c087d90fa61c14164813f12e118ee258800106d6279c25987851156016c3f28c371465046e1b987c7019a12c400084b3103218ec3c087d90fa61e5443e87430cfa368c3b588950dea046a31dc3730f8e12c400084b30c761f943cc8cc3041a25d231dc37300021f1c06684b1096618ec3f28799112a083437a894a8c771fac43e863b0e81206606684b1000212cc40c89550dea23f2258c4b10bb632cc3c2495f84b62842258c001096603342588001099e13343c2802d05da283a412c881113e1ac44af84f48d8b1734639802c89631f8c25887d107e232dc4128962896312c43e88785117e11643cc83f10aba1d62066c0010966033436286cd0bc21e343c08dfb07e202ec3a18bf513be1882362c36b13ce12cc3c28a6d1156041c01683c707aa1f8c455870504a21f441f88ab30f760cd43624ab387e2016c2788431182a1b0444f8153168e05945fc4a6d896620644aa825d141313c450449558fa232dc4a548198eb21f441f887990abb08346518954819b000426684cf0bbe033401688190ab903362ef8001099e1334259878512a603340168a3b85da1572066ca3b0199232646487d69477177c27885430ba60b0c17881d90ae214446b887d70f3e08346364a0f9a0e325a1b9c3730fc1094e1298d168e57152c2ee872a8b3b13cc2ce497d89ee164a4a5c3f10c461ac432087411bae28cc3e0457794da1f921d3c577074e15c2465cbf50175223e2ed8b2e8abb177c2a585d286e70dcc3d545579b821b6a1b9c3730f8e155c2ae46f588b2002c27b8a3b09ba041c07e8a0e8abb1f943ef85350de9155e55983730f8e157425984cd099e223c2ab87d08807100c10f455788ca155c3f185db0325155e14687e30bb61f7c2ab88cb14ae1dba465c209005a1d8c59888ca8aaf166c3cc87bb13b60b1418e8dd7104e1b0436484890dbe181c2ab84e0911f2acc2ae84cf099a1f1c25987e30fa2176c0c98759051a252c3cc484f89ee2fca1b9c7ab1566157442782150fc602ec2f08372909f2acc2ae87c7109e2b2c44749698f6e0a344b4488f896615743e384cd099e177c4be85df11de1284251881f07d2231c4a181b3111e15d24bec7d7005a1efc2a5831d1bae174c36081d903be1b7c4be8494909f213c3f1472b8e562ee2427c5df109d2c4e24488ee909f0a3410488ef0912213a57fc1b30ae90dce2798bf506e52b2e2788459139d15763d58acb0f8e157410486950fbe1cbc4024acb8f5612cc1048acb0f8e1f441f886210e862b8e51987e49597133426787c70bbe150c2e9855d04121a54397866d005a200c36d81d90a221dbc27985708abb0fc43e843b587820ed42ae4ab9807e102a55bc5170266138a559c0010fc10eee1f983ba90730a8441c48cb851a232a553c2591a4d186615e8618942f0f0450b45078a0e007a551c0b519352a3e19c8ab283cf079c5f44367803a0d9a532c20918ad24de1038936938f127c62341cf8032073a44ecdd110651fa61048d3a8c3306ec590461584d61fa215ec1bb0c2905262f8860f0ffa17ac29c814909d905e629c8b9309d905ce29b87fc811f2cd46bc4001802600044e38a650c32023c659817318f6163c0bc8d99103e16b415e8a8f0df90af653287de82f332cc64b8b411a1d05ce226843f0b32360c5f18c77057a0df2047c7ab14ca00040098619011e31ec2288aa30fbe14d43e387851a361d6414689ad113a2472047c44d087e16642c98d8318ee0af45538cfb011e0984019817902e6120440f85ad0b5214340de461994ca0004551861908ca167c55b87de8c33004c55c861915722a8c53287df159622543d54acb800232cc1288c971682120423f8031070e2c9411548958fa214d444a4ab9954629943ef87ab0a6a1f1c3c286f584121bd2551c9c70fc922564d687430cfa2252534c44d1ab51bd64d686f50fa129964e3800100261784366837317ea36121b9c5e111de28ac1b984590b250dce2f088ef0a4616cc40f86cd145606cc2b885470af206dc2ca859304c20dcc0ab817e94571284251881f118e16cc0d98a0d8af228ac1f449c78002176c6a880010bb627444e385d492f728343e148218ba217546f8854b10410c6e4bd87ad0f1e1d94150814703ea0c6a4bdcb470e6a29a439d459d84be167230cc4590c3124e635b86d2912b1e640bd87588c3309742cc44c184a216520bdc20d127100063f1800102f6096c12884c1193912c66dc87de82f7000426087ab0fbe144c5a387350dc222e4092817b0452) (ReplayFast.packedGroup 6 0x15e61038a4e8a63170c48185a28a5f06cc143444189fa164a21dc66d131510de103891c800f2e7c1804003840e2d9a000c003000e132400085df07fa20842c940018006001c264800112ea14c40018007099200044ba88fc86532254016412d8f1a32443c5408783fa05440c14007810e0004259812d000e1f944b2874302cb19f4093c7ab0f32368c3b74007825a001c0938003010e000425984f310fe0ca412d844d0fca1f1c0078157024a225c3cc412d824e000c00380870002131c2658c9709e621fc21b8888824f000c04380010966001c0968165024e0ca46a28d910176324c3b2878f16f22592194c4f30a01049e09387e482cb000c04380010996131c00385e111de207c23b81cf005904b600180870002001c09680871b0904b626584c709e609544888598810f001c19484f1000611342cc8579025a2f8c12e8c69067602d404384cb087600b401a8225156104b60018329089a001c27885990af20594130852f0aa61a6425980b500da110401a832d006e04b43bb878d0f4204c442d412d919e1f2c3c587750f3e34d41038147063e2d0c33d86df0cde23ec54f812d0df115e60018329089a001c278859902ca094400187f514d1076e2bc856f03b60802194c8c500060594194836b000e14bc04384b3098e132c3f887e50f8e1eec3cc875919861dbc47c8005063a1d0c32a86e10c661a745ed861d17562efa3f8c7f1005a14cc0c88c1117d614941c3850e918b0594194825d008e1c321b5c25108210ca63f28165000e0dac297812700060ca43fac4c709961fd4016432980060ca4687436b800e14bc00181650c5e0dac46284b3119f1e643b78c290f09231600184510d3301b421f436b8f961efc18e8d3482cb1f94001800709e60594226887f0a020dac46285e1024d05963f2800709e6000c467869910fe096c280800f02ae021c26384cb086e00b405a80350322059244bc8f90e861b8442b87ba8d33233c34c80068807081c15082cf112e227c33786b10806169234cc4f30d32000c28081268d33178434c48cf86d6000a41cc5e117e9049e3e387e30f321d643c282cf040e20e2003c8cf024e001a480c37b06f20e8c1f5418184ba2402093c8cf024e000425980030302113445f89df12aa1f946b187430ce225ca4bdc2cf047125ce3d587c70eb22d443c2495589ee14020c0c1270002233c259815912aa08543f287ab0f8e1f7c3cc87bb18ca0b244b8831d0e8606040a586e109ca138428b89a092ab1f943d587df0f321eec3c28c65059225c44d787430e822b74198867d0d0e26da444c88911a222aa4a5c25513f9233e09388cf192e3612467c003024e000426584c704aa233c488c4371c3a091a467c003024e000425987e50fbe14d42df874312d613ac1968dba908f036c02c481785c631ca407c5b7075e33923fac0b50c5e01dc17180350506036402c46cd83b6060a0ddc1bb0581049e0018127068918be038825717dd049e18780b507da22a41438e1b024d1826226897c87db16b47158ce486d7095438c80b500ee0b9445488d1048d0b5e167822d92e61702001c0030fa1089e204820f16dd05be2ef895282cb089c14340078dfa1f7a001c57f019a1fd41b980070afe0334043836b0fea15fc06680070d9a000c64b816519b6021c25980b505f200b46f98b1d05060f1c24482bd04020a2c2ba85730f8e13c42c683ed0e1a00dc467894682cb021c32d8109159e0a2c4dd8037180e12244aa87c6810f02d40938817090d000e00387f50afe03346ae80b500060dac0c88487070e0b5a001c57f019a001c3fa86cd02ca02d412d84f30006336c17c802d1be6211c6f482830912244415e83e3096628d414585730f8e021c116803712a9021e113816f006a0ddc02d83f1154a1b0441283ec800715fc06680070fea1b340b280b504b613cc2cc8d5d005223c4407894b08ba34dc0ab8bed006e0f9c1b6828b000614941c38bc1090e122425989550f9a1e4c4bd8753059e1824317808682cb15fc066816505c6283a0b2c9db19b6096c0168df30712059469b822d057a00bc2878279115505964ed802d016a0e2424383c719b613cc12d89e7182208ac282802f0ae6059442f49e793b600b405a8389090e0f1c6f98cdb09e60af46cf857304f2059438249db85ca01cc45548f387e223ca3f8c7f10eea30ec3cf4955928e1adc39a8d7c901f02d401488f11296089c608865b101d252e05a803514722a8a478c04700d200d23fac57f019a001c47888950fea2552478c57f019a001c1a28507855e359440f88e30a52141a40bc38717d5203e05a8b751bd2121c13c8387195d1a665158bde8c170cdc27544bf899e12c617585d486431e4c1958c48800f1e143e883210f8e0fc425889e71296167c2bf80cd08ca1f9429a88f10c161dbc0fa8a110a2a145c00387090e86157c5e18d49097e0f74168880e800f04c437086570ce2205c2728163063217ac3078007161d182e2cf84650a6a276c478860b0e8616fc6a484b305860b3c3cc884f04aa091401982830b5a1202305c4f702b20fc4319896b0c42205c46b88d5040e0cdc09f85eb0f32182c12a88930012166402d845916061d62190c4b10fbd0c1e29a8a110a2a1b844b584e511ae050418383210bd61a62508cb1111f5279e4a5857f019a25d62ed830f9c660c3c2d849558a62)) (q (ReplayFast.packedGroup 6 0xc442a180950dea37442708511009e107c230819307b20e445e843d989660cd44fa834b00b60f6401a857308fa38221c8c2ed00d6159a188c3b70626033c36284c907fe0ca43f184650b020c442c087250d3e1c7c337889f0fa21eac3c28e2715d61fec1c88295034a125a1dbc4cd019e150c04b8095076e1bd624f8cd1093611dc50e83e90d37143c0d5857283ab07542b940cf812e033c3f0432f86ae1f8a0c9c0551ab2353419240cf819e0ca42c0871f113e064c38084890d361f8a0c9c097019e132426684cf0bd20ca437a84b30626064c1974701812e0ede26483b708c2106a37ac7bd0f7e1e8c0168869165e1e421dbc04908450ca626784cd0651033e24e83b70b6216d440680cf01b212145788b5a8acf093c12243b78b9a13242598097076e159c23087008acf12cc26485cd076e2bc40248b5a876f1eec24e8a9916b60c4c19787d10b021c9441d833513ea016c5ca84ee865f1e643e885810e3a1afc392883b0d3e0cd44fa832f06962f9403183b70acd17262e485cd093a329c4dd85290a1e2fec24246938f3a1a4c0bd875d0ee51ba60ff8137030906e60ff8185037215ca373c209051a2b6a366c7d702f61e7a362c5dd0859169e4f187988a131fbc3d544358bd2174a18dc04f01d507e61f4857281d735dc15581ad050d025e04b80eb099229a407584c919a903ae04b80eb0bbe176c0fc845319ea1b1464b84350b1a33ec18d831306f2202c5d0848905861c4c60187750f6231ac3c543798682240218dc097086a33ec075858d03f233d464b813b08a60c6c51a8378886b03ac2ed85df012e07e467a8c970d8a114c2cc84350b9a169c04985110a06371424487130a1219de1898c028b4f108401782448a131dd43d88bb70f1510d60098d031732316a0fcc1f901d6176c3f141f9812e03ac2ed86c503f209542c7825102760aec21a84cd099e1c046e2848919a2126c1928421005a00dc01788530a221e1453285a71bbe1d9221ac0eb012e094412a813b0b1e369418dc31b01d6176c04b86c50576177c2108031090e1424281850d0bb206f4176820483f3025c07585db0d8a177c373859903f212cc2e68677192e10d45788413090a00cc5f74435857604ec5f7824300b600bc211848919a2376c28885a10e6a1eac47a8b19086a0cd43bd41f981d6177c04b8da503f237b400e83ef067e289c5f78d8300e61424496802c83f3369404b80eb0bbe176c36286cd001e37b400e83ef067e289c57a8ad703f11b9e27e867700251b3607585db012e1b142ef845704ae166427e8013099a133c2e685c90e0200b46e2815103d23342362c2e7112a2e844514677899a133c36240038542000a04bc0eb0bb6173c04b40d7822a034c06b841e8bf3081c49a81311989173e44a882d092b00b40b2c0b5112d025e0b280970026115c2cc825f01d6177c2ed83731b2a12543744165812e03ac2ef85db02ca2154019848109121f8c42a805b0f321eac10682c5137e26720b2c0eb0bb61f8c07585df02c90c6e6fc8cd10bf107e62ec8013174200b463386cc812f03ac2ef85db099a133c2e685c9063612541b984570f1600b4374825f0dea16643808dc5093e334459681e902d6025a0f4c18d03f207a224ac37308ae1f7c3d587851b72097c2cc8513100a299439a80370dc22d242104375809210821b9c45717ee015412e8a2108ae09743f980930b310c6e07585db0bbe13243f18165897e1f443cc87ab0eb205ec09ec2930e6219ea076c453117d03ae075831b01da2cbc12a85951992004a076c0ed1b261752076c4cd099e0dd407588cf152e03ac45387e30b9e133c17880ed1472291c46881df03b20dcc0b288c9092a04f425fc5130fbd04f6007837313be03ac25f859502fa049409e81b90126108c01b84e30dce19dc1108784897f003c1b980eb0b2205fc09e801d064a108c01b84bf18a5125623c849491932a5c380850f0a222a5420d84210912154601b87e30b4212fe4ef87350ce211064dc878486e703ac4af825b1292165c00984cd099e0dcc1bac8c50ba503ae0758b2f06ea36fc2ea4375965e0bbc1ba8d8f0ba10dd61778d7a81d703ac18dc895097e0c6c5d0802c8637225425f869d1af61742075c8c906ea059454b8d950dd2277c1ff8465058611042298597190a2a24130807d0a263474532831b017a03ac53344418aa2115c220455184c213f42ca437581da23241ba855117c6296400640ed9502132407648c98baa174c5d084cf118b153c016437582ca291c2a884530b26004c26785cf05e2077c6db8cd1093611dc1f5850f06820dd415e81b911d515460b284fd0b260dcc2e8854f1b4a0bc463f8aef0202125620a803486e7133c2e782f103be0dcc70183fd95e22a54287437399a211dc20a850f037228c20b2cdf119de150c47f84cf02ca13cc2a883a682cb0dcc2a185d311fe133c6f889e119de150c2e983fd1be210b446281df03b21254288852719a22a5420d8457119205945a387a70f1e1d943d182fd0e9d233e22b8b3a87fb0ff454042fd911215ec17e48c5909a174c26782f082cb059439a48a788a625f244bc4cd114d222619a814700c22d6449a40d581aa045242dc9910b7d208653b8286902f23e43cc47f58f0e1f246a0875b0ee222143de47f1803628ba34ec54d1bed1a6619a8bd68cab00b4319c255102d) (ReplayFast.packedGroup 6 0x204435f8a3f0472052c0318b2717ca10bc29b83f910850456067858481c700243e340cf8e3a1afc058cad90fa1029e4b48780812f169c3d540958f8e1eec6eb87d081271f1c4a387d0801300242a18093022a0254058804f006a04142ec4095819e00242a18097012a038c668849f143a0594053802c822b038c00484890126025c36281150b721f820b2c3e507121a6a08ac1650011038e0498c751ae6029e0498097019e002404a85430d8a009c44a892d014e122424f8cd1143a04540e7818d03f611ec2b985d9058605dc071804f006a01ec5128cc116360d5c3d787d515c21a4a071c2bb037a04940714177888e10f421f83531bd5038e0718c5f00b605dc2c287890f5e236c3f6417793be1c7c38e889f102208e43cf891f0ef1038e3f0807b0b0a00d438f803707dd029e06780a70012024c2408543006212b420f80ab02ed029e5778093899e1334016800901c6133c04980cf0802045c04b8009095a150c36283ff08ca380c189804f083e05dc05c80a705161f842c2871f0dbe227c27087e30b4a21c40d28ba682ef287400f81fb06c9024e0048cc90126038e6688477039d024e04b87e1099e033c0048cd9022e1b1419482bb01c6029c067800901261b1419482bb062612b450e801f031a06f4092887081c712b40fd801f138e045c05340938012024c6688477039e3322053c0ab158d024e19480970721010e0fe8dd88013033c04b830f06460024049804f0086173c0098d8701c605dc01480b1014e120447880350912104c03a83790b9200320bbc02d145a15341248cd081c7033c18783230012024c24a8043893a31d402140938012033c1878323012e132426684cf009e00b42a7804303f2024c66c8a39006a11f4055801f1aea28f2049ccd108ee154451e4043809e033c24e8d39164a336408b8177101900260498097061e002418980430b9e1b2c071854d005a02c424084890dcd038e021809700121bea049c0970086002423c40438012033c1878313012e12742408c75113a33641188031145a2b942a7844706da24b43664009861e0c4c26684cf005a2254004809700861b2a044c7750a261dc2021c7df181a144c3f14009899a133c016889509920c3c0678097093a336400487e113be12741898583181a1c7c288866f0b6e024c14586cd0f0a0db410f803715c9002604b87e1099a133c01682ed012e0c3c067849d19b222540df83130686160438f87250dbe19bc41d804304d20b54122813f00b600cc24285030b6e0a2c27687ab09ca00243c2813112521d2a004c5810e4e18d438f86870dbe30342728785026208243a580090ee1010e067830f099a133c016854f0992127466c82ed046622540df832306260d0c1ff815907a6354c0a8805b090a07a4281801f0b6e02e414587ab0b021c9441d87270c6a1c7c343866f0dbe303427281a50f0a04ac02184ed029e19342f885ef0a2a182c3e94043834a082410f80430fbe00260d285150a6e183c309865d0c3618340cc800901122af4071826c80871d6c021851514bd1b3613287e1181a14442db828b199a055c5e986cd1b951b2e3f387ed0a261b2a053c0a71bf11b362c0871f0e3a19bc40889d317a204c43b1817b0e951b2e3c487af1aae1fb22e4c04f026e261c6c5828b100e1c7c38e889f102216943af86cd0f61154615e8cca862304946bb430f8b920c3c18885510d951b9e2c0871f113e389c3f145c9812e0c4424e830f0df5154624e8495812e11e62a786fa86232bbc187c4cd099e0c44187802d08ee334468582bd1add0c3e2e48097061e0c4423b847919a2122419484c91992342c28884951472154401a45c9819e11541ba43119c060c4224ac5e9165d0fbe33783bc86230ca42118037012e0c3c18887e70f121ebc3f6851314c90f4e1768d18877b277c3c287ab181e1f8a187c097093a2d6c1878a99070e0e44156880d1a710e463f083118f561b9c3c2430f8b920c3a0fcc2ed086906c669c8b25199503fe27d800d06ed033e04b87e1019e025c07f8543012a0e440fc802918ea127c668849b143a0fa42b981b30362261a0fcc39101fe0c442a180cf076e127c6688a1d03f2092601583890a1e013c5e38248872303fc2a180cf0bb203fc1888391019e268c0808481091216e21c8c39101fe0c442c0871f113e07e4711880a83f303fc04b8095005a150c06781f90bb10ede6d28aee83f307646d28aef093e126c50e81f88723033c07f89a30fc50c4606781658a8605946fb85d881ff033c1c883ef076e1bd4188802901fe12241ab4311819e0c4404b802d0bd222c21dbc3b7012e033c24a8391077a00b4067809707a61bea24ac49d1b4a373a1f7c3b70722033c1ad82ab003a384c175849481ff120419e80ff10d90f6649d86b0877b202c24d833f07de289a1dbc097019e0edc1de85e90b021c7c44f83d9140e1bd61de87e287b30e446c783bd012e17a406785d0877b033c18843b7819e0d6c1db8391077a153445143bd819e0d6c1db80970df50ede24e852b1a9d0e4604b80cf0a9e1bec188cda5077907562bd8270819f025c06787e083272bc4192850f07460752067c4cd099e160401683d90e3a204426484cd012e033c36283b70622150c04a86f51ba2013c20f846103260e446f143d9812e132438e88110e4a1a7c38f86df099a033c36283b70626))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc4638d8d01a22082264c7590fa21e642ae87aa898b1f441f887c6895b2abc004826c88fb0a1c140810116f909b623e826d0f85126652e86151aa911f613689fa88f3185451f444f80560802220c4f310fd0ef658e8c710505087610e84b310aa016c1de8d790912277401b8495113211021dec4990e69087622483bd006e107c244821c877b25943a18671077911064ef844087f31a3443a86910cfa2594541897a80eb1124227859904aa21fc23c85db07f201d45f0842113de00dc018802f1912215419684b31c5a12b203ac44f089221fc2cc825508f20fe403a845f108a0cec2ed8855065a11f426d810305ea0c8c01a8037098a339414144c590aa12cc22f8845065a12b223ec4b308be0c8c2ed844915ca132c01b803108fa12b63f28d630e8625ac2628615095a26bc3c344c591ae1eb2256cd630e8619c44ef8a7488fb339470982f395620be203ac44900ea00bc5724075889e112443f859904aa11e41fc8075094e00bc4ee407588be0c8c2568cf9195a329401985db003e313c03a802d08fa16b455882f288fb33e41968ca50bb6313c03a802d0b522c743f28a3d0a6611f2256c05b0bb611242598107005e136c20f802b0b5a0be44da87e51ac61d0c24cc67d0929117e224845e892b1e1471a879888fb1bbc686444f89ee11241fa84f7089e0fba23dc07707df11241f744798892229c22fc3f507de113e224802f083e129419243f989e6178454043f5884200bc1f7cb0910a90fb622b8374879f16cc2da852b13dd0e4628a8c3c86cb04c4289897e86670cc419987fe82b7138c2ad8c43033a056c0f043638fbe26543f2436198f21f8a1afc36300210d6633783db044617ac14f860e86a70a8432f4339857a33b2194cb2b00aa16b45928323084907b617f830103da37f2187c10705ab135c00484dc858b0eb425542bb89a210f2136c3f307e21f3a124ce310fb108e62898abb1171026602b825d08ae333c04c421f87e61f7210ec965120635e20fcc2a1059e247c0d0873b0ce219f4303821d16ee2d0a0dfc2a1091a1aea0b2c67d034105562a6833c81c7318c3e640e185ce1752058ca29139902ae2a5835e8013002400087e102aa02c407080e302ca0f3c05589f882cb03840aa80b51151038e070815501620594458880b174208e440f85ad0b520b0c0df81f90b0103860588165005a03841248105001204046f3848081c305540b2802d043e041443685850e4a20ec19684eb016205940aa802d043e0bbc65480e3020a21b4244810101c2268c1968035006e259c1fa85850e4a20ec27787990fbe14dc400421f816205544fc81650bed07e638f87290cde1a1c3038bd882ab1f840fc80b1043e05542a68ba10157174405585e884cb161438f889f18a61f8a055c3890a9a0024405848718fa02ac50e8cb8839f14e40e74253841a1fda10fc1f902aa00243e387d10f56160438f866f016205940df89a30b3e11943ef821f0f0a04cc55086d90a2a137c24c8c20837f15341c485d1037e202c243850f0b5a00c45e3822e82ab1f440b281550b021c9441d82530a6600b4276813f1a29094e058816517d217620aac0e30f3211942dd81f90b021c7440887ab031a0554106814d046d07e605888e703f20bac0b2802c83f307e405882498bb2266c2ea42398a9a08e42e841f983f215340b28e450162175470383ed1ac907e605881f902ca174401682398712202470385a90463063c287421f8f561fec3c241fb840e335a0fcc2eb0bb1073e0a684ec80df01bc2b3417790261f1a0b2c00900021f842c2871f113e02c444a81770a9e073c0b287d113f2004c0ec802b0f5607e45a385111ada15cc562890f0066272c24041f98e3a204438f86df0a9e27e400981d903c60b0c496802b0f3e2c6c106823900b621b421f833d06c20d640bf8d01024a382a0f4c89f0d0e060a0e7c0b10a9e05dc37d418385262aaa0bbc177016200ac44a854f125a073c4fc82c303c607642e881bf1ada0e1c05885810e3a20440098799024e083411c805b10da10fc19e844f06c2060c0bf8265026e207c69c41cf82ca1f420dfc50315a906363d582c50f31059607184270012225406681bf016216ec232854f125a05561f885810e3a1afc408872510761eac0c6842f16ba219426241158a9e24b2067c28f0be102c626784cd005a02c40048000816313243e88009099222540668585001212cc2648895019a02c408a846502aa038c3d585530e4a1c74067883b0d7e0ce419b8aa500b60bb40df85bb049604fc2768cd70a8208442f986fe82ab05943e587a50f260a4c0aa8585041a30cc38f871d0e52227c34388110c0e066c1378271147e048427c4115837e17a4597811502cb160438e80cf10221f4419c83370f56210c3cc41158f861f240b287a481631cac26487d1001213240718895019a160438e86bf022a0bb405884b3099a0d04552805b07a613ec2c0871d0d7e2a9402d8245012a1eac0e7824f08be003463440b1899212cc05841cf8b021c7435f8aa500b608cc39486070e3e19bc0df87851a360ce414689730cc6094c45680e500c905de44a87aa822b045426487d1001212cc26481bf112a03342c0871d0d7e05dc408818d93621e6208ac0090966132444a8115019905de69f87a70f1e10bc2188063164e083c66b41658f26055410685890e3a) (q (ReplayFast.packedGroup 6 0x20ec301867b0dbe051c49a813102be0d1c27242fb8efa1d9c3c887c1040e04c40a382cf168619e433d85110cde253a053c42d0d9a13c427980a702b6277c17d87b70f72378c1fb8b2285f7029c0ad86cd09e60bec3d387810f2a155c3b542fb814e056c366842d09e60bec3bc87630f1e1e5c26cc3f714950bee36684f3085a029c0ad82fb066a24d43b6876107ee1a6217dc6eb0cde0bec1fb878303621ea217dc6f10c822482053c6cd085a13c4279826d014e1f0c3da87690f2620bc0a383350c6d029e36684f10f7617840538bdf09121b34278842d04da13cc18e8d2d0d661afc26c89210d260bec3b540a7885a1b3427884f30bc2029c3d287a70e621e8a053c26d0e021c4c05387319626209a395c78d0f66292c3bb47198f4e1e04525876a8e271df43d18a4b0ecd1c063d2876914961dfa216c5e1085a000232dc65b0f2d059e0b3854b0ddf150c377415b8bc2056c48c46ff8ef21d8c45b87a082c31f743dc876d0eae1ea43e281610f2d196e3dc876d0f061d5c32d87c48df71e0c1f9877e8c5318a43c046cd8a461b3237acba30f011bbe2e981090ba1152e01682d50a96213210fc21f0f991b6612d822a8daf1de436b87628d9b17842d885b301ba164c366801f0366283422980010d791b362f080dd003a12941d281db0236254c15c42c58b6a0b142d946cb91622cbc4ec405180a22b0a35ec5b114e216ca1eac2010ae50d661ea82d4811716642cb84f10bc90116022808a844304c436f866f11f6139414e8221072e0c642bd835881ab095c5398c5911be0352357cb010b41156629b8e150ab105ae014816a8cf3081c47d8679105515e61068b23147d15de2bc88f889af0a8460f440f875210821b1c2e316d1056e67285e1094a2f7a091c1230916123c0ad8613166e193c27281e1042e0d8a0adcab70a2e056a1b1c12303c2081c0bc814e86631f1c3d5821b8f3208340c4411b800212a406d87850aee000425484d70bb6178424487c70fb60fcc1b184b304361d6401e811b0f8e122400084a909ae17842ed85770fb60fcc1b184b304361d6401e840f06621af4205440f8fca1f7c21387bb122a252c3cc82cf15f50cc63e38489000212a426b85e10bb615dc3ed83f306c612cc10d8759007a1f941a1840b0d661ae442c883102ee20f410587df10ae085c29a88d702f217041988b6a84371f943ef895508a21eec0bb853504361d0c2e082cf14f61e621b1c7c700021f6c1f984a909ae176c2bb85e109121abc4aa87bb02ee0d8c3a1821b8dc21adc31088570436103a357c7c70eb200f400087db07e612a426b85db0fca16b4244840b0d6621d4344846f013625841414577800212a426b85db0bc2036c24485770f0a1f1c52087d10eb22494359887506c5192e143828102020be22bbc00104da12a426b85db0fd615dc00084a909ae17843ef4577948215dc3e8459b8a6a2f3226bc0010952036c244864b09ae20e4357826d0f8e1e643e886c50b361b32357c7c70c1220e43ed87850f320fcc35744d780021b643e386090d96192c24487db0f320fcc12a84d70d6621d438c82e706c51b6636587c70c9612243cc87d1109e1b32365c7c70c961224365859b167a1f44366c8270f751b2e3e380010952036c24486cb0c121f6c3c287bb07e6081c0c446cb8f8e192c00084a901b6122413686c58f0a20a43e8464b8f8e12cc32585d10d771a742ea464b8fca00042548a410c12036c24487db07e61e1432587990d5f081c57e84d68d37081c34a464b80022904304848917ea09543ef84dd0d6614d443a88590b82192c27646938efa375c3c0468d893e0002331c7a10eee368c3d945078212275a23cc3f70a0d04f609e84788cbf12343e6465b8262081c4bb867316c918a63aa876b0f6e22143e146158f362d4c3b8460d99721762302c24f14e517265d188631759141e25b88f71745110e1d480dd095d0de6344872e86cf16fc0e985c286370fdc18541b18db61db20b3ca470ba60f542ea40db855e036c2ed85e106ce059c027860504562f141288be30b1a163c00e842106360c94057837902d700ac17c416786ce0b0c06d85070bc2176c0b582af036200c40178ab10886059c17c80290cb634ac21f844d0679059e157816b01b6176c2f0850706ce0b0c0d8802f0886109c128885f192e08a40b3887f0fb61f1c48a83f311b9110e3e8844310be04fc2e441b18a0e0abc5e2801d003212ac0d8460586ce141c06d85db055e013c4c3844900ea0bd46e48a7705f20a1c0158033181117de128822a86cf0abc459803106ce2f122e7c38b0a1d172652087e512e21f7a221ca4104da1d643cc8a0b06c50d7e3a188f5012906060c789ee81b70abc2da8a1b0032036c5e2416b855e0974023822a8237046c3a140d58302114406a8c5900e205ac1af8442869b00141a645b98c0a269223ac12b07f61ac20dac1b504050c361fb84b708ea0c3421745a7975a12dc537456787ee12dc4d3455b840e328a1a9c2cf040e0d4a2a8c5970b3213cc2f243bb88420ea44ee40fb877616fa06ac25d131a29cc07d80d48433227c44083f31712168420481a7018e0e5c2fd86290082086435843b987720e02281c019095d033e14880ce89f3317436044df8fa205ee3cc875902f61eaa1a8c6af06a113763e384d782ee1022267c8f90f2913362f08bdf055e) (ReplayFast.packedGroup 6 0x166e2cd896d11a91c3e2e885d305d2134a386c4ef065a11120fcc5bb03f10fbe01783ee8e0300a419e41f983f21de20b9c53902e51bfe1fb8bfe8aab123432c434b863a0cd4476834b0aaa138237dc9510de71cf45e646f187ee12e402f84308433123410c46ef84b203e2372c4ef03a213aa003c2d3000d1b5e1278b288963177c6e980e381c612c2366c3f310491a662248cf304391a4e470853d16fd04d608f81348cf316044508ba48ce7081c1704663897a0b4c2e142178dbe227c35888b9042e168a32dc2a1171119061ee8560807b00f40b046318a6a18c219cc3cf06722f72220c2550aa10876224808d0882087231bc4570b3118c610382cf107d05a6095816907b50f061e081c70c35008e1f9846f08da028c01183808c5300dc01a462596c23104308462385a627ca29dc53b185508664408219170d05a62bd81688c3b176c2e946099542285a1fcc23307f1056e01d815a8a8f16ec43e41938a8e064a2f0cd1b12e516be1068ad08af306bc28741158056009c16a811480c712e40318aa48aaf16fc5198d6685af0b5c3bc44e787e61f1a258c4d3096200b2266c8030f09117e5838431124201843a8443b87e222d2216c05515e510a61038a7e82cb05945ea441d80aa1c321b2c3cf056220744f785b0868f081c098869508750cc61038131155903e602a80f88657114c04542fb9576139a16bc2cf0f19087e29a82d683f31d843c68a851875079e10381f882cf20141b2873482c331e446c891e82b7187424788230c61038e2688c9e8157153446240a78c12176c3f2408d811a02ac2f080a701c6233422487c681c7038c2f080a70156058436684f109e61c04224855707e9038e05580e2814f02ac05380e382b61f1a053c7ab01561f1c36684f302c20cc405387190bc2038c377854b109212cc49086410f0a082431140e38d9a13cc05d80a78bc233a2046c1610d9a13c427980e302ce056c66e871302ce1b3427984f101c6023466e80a70966056c0b0842d0bc210740f388ed0a66274439584b7043d079e379868302ce1b34279815b024d059e05587c6811b0234071c0e30bc233a407180db0156058436684f109e61ed43b487930ea61e94195820d111215e43e1889105f5038e05581610d9a13c427980e302b61ed43b487930ea61dfc6ee832b000a081c38740e393be02ac0b086cd09e213cc0b387b50ed21d4c6ee832b01c5059e0b086cd09e6059c3b1878f14961de20b3c6cd09e2117c4ef816109e6059c3b3876b0e960cd449741678d9a13c422f89df02c2051c0b387b70ea20184591823a82cf1b34278845f13be059c3a688890f01059e4ef81610262059c525874e82cf051c071c0050e1d02ae2f080e311220d1c0b380e30d9a178405581e7173a21245f441e781c617840f3833111220ffc0b086cd09e213cc259845d119a1cc4314434783ce0cc4071889107fe058436684f109e61784266845d0c52165c13080e105ce12cc2e985331365079e07188910d9a13cc2f081e7099a0d1c05384b3173a2124175854a83cf0ffc0f38523085a17841b5c5b313d61af20f3c0e311220ffc2f081670bc234bc675825d112210b436684f3015616bc10086bd074a15d42a4854b03ce01ba1a3c0e104ae0b9c122810719f90cc636684f10f75038e36684f10f76038c36684f3068e0dac07180db07fe17840b08bdd09120cc21a3c0e3085a178452087d1104e057e2448bdc81c717840af80e314c2058421686cd09e60d1c3b68783110a1d5a1a3c6cd09e61dbc0b085e102be038c5308785063a22140988a4b09ca1d3c3728bdf110e12244f240e382c210b436684f3068e038c3f243478f9e1db43c1831d0262139436e8a411809038e3668161085a13c427985e1068e2f7c5208489063a102435986b90d7e20c4071882712ba1e021a3c6cd02c213cc2f08719096e1cc20afc7990f0a1b34279831d0ede081c0a3815f1686351a10fc76d0f2e1f743c18207028e196a0b0c42d0d9a13c427985e10af60d1c1368891043e17e431284290c6e0fcc3cb814702c2260437d865b82be2d0a0b0c63707e610a436684f1085a0d1c136889109e6178432d80db02c110a6366842d068e13cc136842906d61bea214c42d068e17841368a6108521b34278862509e617e42bd81310c6e215c33989768c6f0d1c3e346258f720fcc3da45f98eda0fcc3b444298ea60fcc3ab4347868e10a422485e10d9a13c446683f502b6155e48c89eb064910a621687d107ee1f6a1a3c15b085a1b3427884f30bc20d1c22b808d083a33741fb80a70eda1e0c3cb84290bf1023622b86cd0bc226042cb80a70966215421e808d083e10842528624868f178436684f109e6056c216834708be10763db87950ed61e9c6d1815f19d21e021a3c57b07ee1ee43b6875711121e5a17dc73f0f99038e3b389210ed5029e0538891068e1e142f086cd09e613c417d80e30f42107437f878e883b1b342798763026210b43cb85e117be056c244832107e61072071c6cd09e6029c44884f10aae198c0ad80e31a8d155e1038891059e20ac21686cd09e61db405d85770eca0fcc0ad8768868f1e1433d86df0bc21b3427984f1014e224417d83470aae1d8c4ef813102b6215c3c945578cf619bc36f85e10d9a13cc27880a711220bec1a387630dae262447d43478d9a13cc3b7815f8cfe))) (q (q (ReplayFast.packedGroup 6 0x12e431d864f164e13ba043c003002629042ef8087024a023c3cc80ed04721f7a076c28b05261eac17388d3006622aa047c087024a056400187db002629042ef87d107ee12e425a87df0a2622e404786dd10620a8c15288590e6e073c2d0861b0922183a043c25b02b2000c3ed80131482177c25987d107ee12e425a87df010e1e64047828b0451023e28985a316961cd439b861f0c361b84310870b0c92152c35484e111721b1c18a8317033a1902043c513042a056449f8d8b03960a2c06c86950b462d2c39a87370c3e1b843858649117204d42cf8195184615b415f40038026167c00485e5011e13cc04380030f561f940008c4d01da1e1408e867b0d5d03b604780130b3e00242f280010966096c076837319a20eda047c0030f56021c3cc820d00121f943b78da30cf6227c34382c90966060a043c0030f56021c0048c970175021e00082550026167c00485e509e61f9400187ab059212cc6268cf5001e021c6d2808f0f0a1ba4156804f057e2f12047c4f3189a003c3d580090fca04746f687410a4e07fc2e081850a662f1c0dc8c990a1d000e00480130b3e1794000810909660d6c66d801d0a4e063c419850f02ea02d424483890f0a2c7448f802d05861cd41b1867d0f3224ac001805b0c51004e2598013011e23fc52081e90f5600042c9845304bd07a604784b311fe29043f2801304d60b24185879905ee08342998d0d03d21d02185c4b311fe130446542f7811e12cc47f87e514820bdc3b789530f0a047433d8001119e1aba17bc08f0f320a4c00986d11b4607ac33d85710a22322a047c08f0f560a4c25f801309661f443ef830b0fca00242ea85d10fb6153c17b83f70f32295c106876f12922cd4284430b811e1eac25f8a8d191d004e2598013011e13c4185844f8baa17441758549089d0c2e2598a410002097e084835b19b6149c0c7850f1822326457f408f8b3e0d1425985d50ba20bac2a6844e802712cc04780131481023e3d582930fa212cc00487db07ee097c68d808f0afa119c33582710ee6063212fcb8f0fbe1f4400487db07ee12cc12f87c70aaa1cd4310820d0ee61e6212fc7d100121f6c1fb829309661dcc2e887990a66295c106876f061603b43dd4259824e097c0bd405187ee1ac2005c00b04b2014437746178c2e19a23c3c605173631623c1ca5b09fa294a3bdc51303ea2e5a3bcc4531b760cec534807709b61dde01382e510310fbe1f789dc8e3711245f0871b095d0e9e0ec83a68baf0b9c51d85d7020e20623b9c0e111fe2cbc2e882f70ba91cce015802705a9193e30f864f029d120e259848314810bde56f82f68af315e465c42f78e660bda194c0ed08a6023419489048edb2cfc26d46fb8a6a1bea3b3c4d119491d96015854907a9140e00e85028eaf096469246f785ce36bc469418b9ac2062a357c7590fa21e640308494889f0b540168d4b0ba90fa60ed8a0d089e0fa221cc43900691a66122824b0b8b09340a943df8196125a084c0b30212120424e8df900122c740c7834f05560b940828489006a00dc3f1879900061e12084c109020e0f7c54d80b305062c741c38757003d091e1238245027e17121b8c371185a183a219c71d0d7e1c9441d823508650b1e16387da885310a433d46818fca29042a3874304da18822fac5f50c7d171616185c48bfb056434085350bf9048e09188d48c231bac41d889f0e8a30b433186108bfb051c4b785be89f32a3c25b848d0b860d9c33185fd0d4e1a644798ad909f21b0407dc31901f51a6625b848d066e1d3c1c086af08da147c33387390ded19962ba8d110401152e10785f288eb0bac057828288d31f7c3b78cc312b50d3e01380290e96192a163c061052f0b3c2e440fd8022026206bc45714fa263407e80d6852b029444642098412124c2488616841316942d082a50a3a185a0e5c6dd0e5e138c2d18125051634da052c6870cde227c14b820918a216941cc885d052a06942fd86170c7e19940e582c708d20292163c021058e06641a741cb852e082413887e9039606621ecc5130f9106c600487db113e0a5c62885a5054e0e6424986130cde082423a87fa823b047444f8c510d0e066c28882970b4a122425f85df19de23fc2a185d3058604241a781870a1e0ff41e68be10a95066e0d8889f0b3e066a0d8c009023b04743f2419b86c2247a08ec687113e0824164891f11d21d9c08e800108d21f1208ec209113e247c401868705921d9c47480bf0732066c08e8465092d047644f891f0d0e0b24474811d0cde082423481b0823b1d94135811d09e61a6208ec7d1113e247c34382c911d202fc4018399069e08240cd866f10ba183c08e83d88ecf227c14b83ff171200043ed4765913e20143ef446988d21ac23b1c49311491d7e66883df163a00cc42a437389e60dcc00786e88ebb084434a475b9b8616c23abc0d9006906de0db80d9003d1d4605a84851c7226f2376ce110a7e0b44376474f8a3a3004290437d88420df401883e5077a0d8c172802c88b727bc158818f08b60a1a3a6c049083d1bce379855e8e973684140405f80be1ffa27cc4f915b103e63e887990fb61e1407c87588c6f095c31b473f809e08aa39ec44913ba1cc66c4842081f30fdc1038bfe8133097422b809901f11cae21183ab06491c6641980b506c61214599802d195226ea389c0310779) (ReplayFast.packedGroup 6 0x6565858194871f1f8c00287c686e725ac60b43718bb61d6a1b7c9ef04510da653b888286bb0e5c37c4353831204cc2de8871128217ba033c06712610d4602a8d58866316dc0c0c181050107362a185dd039a174a18bc45504510c5628683cd079635a4143430b8e1e1734269819100260a1443d42f789c6248c5c18af8857f0afc71d40f181e203d455242db8daa242216cc049009e09a2163c4330b0d0afe2fd8644855b1a4c312400b88aa002c20042379886083c11b425f80660a220f2c1e51b5e0d8a11cc71d0d7e1c943858ab5183a27b443741b7806206dc14342298836107c191804d003d07f624e875083d313bc372864e83cf0c7c18c86df04422adc40d41d789e631320e8cdd51091073617582e9005a15242918849079a143c13c85b283970534165823681cf0bfc0738304837f051c4e0419b880e13920cbc54f09a506266098b8312890596389841f02ca10820bfc02d09b610fc0178033083e10842218ab082df13dc2c985e5088205bc486816b05ea00b466d81fd0322062427b8ccd0c3205fc2b9835d06d23224210418998222ac43b68033087d05be389841f08421d7c0b2c3a9095e034441a411d8fca167c10a826b01760474220874112c9056e0cb860e81db198c585861a81c7357c5f740938f02059c3b5408f93d2038a01ec0bd01450016002809309ee00f4047809d992e1e62047c3ff00021f6c1f98c79013900f61ff8005012600043ed83f318f200f427b876f0fbe144c3c2808f06621e62049c03d07fe167c00083450fb631e41f980930f32027601e87df0a2600141a185a11806321c39a873706320c7c107854b0dc225ac38585eb0d5a156432383dd139a15840f986c681271f6c1f9803d0fbe0ffc63c8513000a023c12888e5025e25e448987590b42300c00180ed0e6a0c643108b4b0dc223d445c8861154a047c02f408f807a1f7c28980050f0a023c38a844d0f0a1b8447d894b0edd023e1f9803d0fbe144c00188050542321c60182170e6a1cbc5a5820b06321bac38386e10d1217cc328855908de027430f403d87fe0004002803d089a13c44e7859f011e11043b7897904a21e1412b87590fb6196c39a86710262135a047c00509e200f44bc844d139e1f941ff8799011e1e145f1825b00021dbc66187db18f20ffc3768c3b1c2e31a43a7853d065a1844277408f800a13c401e844d139e1f943cc82cf042a0d4c0b288410fd6330a01ec03d0fca177c1ff800118f21f6c00187d1000a13c456585950eb2024c128808f0f0a346c0df40938eb21f441ff80010fb613143cc86c500c22e442ae816f0d821b2466188810d2e1a0c5c58093129a11b4237823b059a00ec184820f0bea028a01ec3ff000231e400284f1007a04bc50487eb0f3209743b781e70f0900f63e883ff000231e43ed84c50eb200f43c2815b04a213e4412874082b70b1c3cc40658b5e0b645af82db16d900161ff80050f0a0194420800102b505860bb840c82b70ffc0b087da80cb0ffc0028785039a1f7c032815b001231e40e887ba82b7177c228859d0c5e12c43d58127033619ea032c07d0b3e1f94032845102b61e64220862e82b70014201878480cb00143c283ff0fa2000c262800105420ffc3ed8c791582086442d82d3059e0b443608ab500ca2eb2002c21507fe00043ed8c79039600143f287bb0e9e0fcc1ff817709ba246c37181890d661adc28f811f10ea1cd45858663185a0dc40f086ed0c3500163dd81d10fbe0fcc1ff81770bbe05bc3b789810eb21374002891b0d72056c28e851f0d3e005c1a841d18fa2000c41341cd87fe1e140bb88050a2637320e5c48d07e627243dd41b98f76159c3e840d381a604620d4cbcf05fd067637587070e821a4c70885bf097a186c4a881f50d52075a07dc6c111ea22043a1894d01f6102a0cac66306ce1ff20c1c71902121a346688cdb143a063c05a850f06c6347a0a1c45313f904d61038429105504be22c8c26811f175c227408780120fbc043844907520fd2043c3250e35004e00482e903220a14287839f095d000e2598013000629043ed85df010e1dbc3ef81f5011e1c2439a813518f21f442488493097212d40b3851312a202c43c285a30a660d0c15180ed0c1e1e6466e85d90c36050c3ac82c31716194c09741358006004c52085df0fbe023c39a8716825f2a743dd408f8fa2000c52084b3010e1dbc00985df0fbe144c09a85a10e6e1c2c4a885330bb20b0c0fa873b0c0e04bc061808e825f021c3b78013000629042ef87df0a2604d42d087370e1627341c78c02811f000c3ed84b9002629042ef87df0a26021c3b781350b421cdc38589cd03ea0ed44a8808f0f8e32541ee86a90d56186c2f881cd054604bc0d4408f8006290425980870ede004c2ef87df0a2604d42d087370e16254429985d90586059c3c2867d011d04d6043876f00061f6c0098a410bbe1f7c0b387850cfa12cc63c87d10922124c09a85330bb20b0c047c08f0ef505d61b78424811f000c3ed84b50972290414582a301da183c3cc861b16560744047413580061f6c3e884b50972124c2488c79010e1dbc0098a410bbe1f7c0b3878503ea264c14582a301da183c3cc861b1656050c165808f97161d62043c15900061f6c0098a410bbe021c3ef87850a26201415087350e6e2d2c370870b1172307409587d112d6)) (q (ReplayFast.packedGroup 6 0x54c175818501a201ac13c850f03760af402680fb00f600d20bfc18500d605ac09d8e2d13de05fc0168105006a01344068cdf04f2143a0bfc1df15622074287413b80d605ac0688091058604ec07c844905ea05fa09dc06b009203ec01a8503020a04ec179418581a20244161806b022a0bd408280350307012407c416f82ca01ec22b840f01f5059622483ba81a301ac0278035020a034408a8165031e09e45e24165850e143c1d58bea822b02ac5be40d18a1a0a1c5f5839f073a108a048c06b0012042417c809103be0a1c5f58387197502460848009058601ac0b582f916fa034424080fb03fa0424004806b05aa0fbc224809081a300243f281fd0fc601ac2448cd115620a2c15e85a5147a1cbc23b88750b86000c2248855087a01b4630809182de0984195406b812201ac0048719093a060c1a2406b82ca1f8c0688ba905ce045412a824500b6024467a8077006601ac039802f00060a24469800f01561a2c14585d30316108c20f83130b16061409287df0a260bea0c5c28b0fb612242d2873511ea29143e8416581a2054c048411581a2024408a81538bb60d9208ac11501a20b9c281815302761c1445580331409054e173888311a600cc12581dd02a504ee06e82c0822b0244068837105ce325c389816513ba108c2298115064a054c3f886f681f7115c3a640d181a21f8c04687db0fca024409d844914820d9407d84890b5a27bc0c78cf7050e0b0c04d8d490e821a5c23783f70fa103ee04880d10fc606d407d8cdf0b6e013439540fb812204ec22480d10fc606d419f83650b16163c22b800f09aa1f94672818b17de016c0198073005e03ec1b1802d084614cc1c283a307ad062e06d808d0c66090209dc091027603443f181b50fca062c252832508b5062e048863300ea06d4046841f0836013401781bc827703443f181b50122036c04687e50276062c1da89ef083e106c018804d005e0d8c0deccdf10320b0c13c8d4907fa1d0c2998372836b024406d808d19ea114c09d836f03170ac4295818f037a062c10240d18b3e0d142cf8091036a03443f881db06462bc41d1847b09aa0cfc0f2828105060644019881883cb0b9417181fe83b7034404881b50b3e08c40ed841b02ca0fd41d2839f05ca0b8c26a833f03fd076e2cf81b5046203443f8809103ce112422b84d5067e003c0ed842300621c4c1b1828705ca00b4286850b03c9076e048801d074a0e7c20a8201006a090c12a85910b1e076a121cbef048a2fd42798c3504fe15942874201806601cc1b181ff99b606de1eb802c81a302440da859f03ce1f943ed8243040208c4391825708ae003c0db8423095e034406e8035060e0a0a0dbc091009a00bc00f8bef031e07fc27981b70309095e048872304aa16442c78a0d07d206cc281818f15da0a1a118c0910656114c2788cfb06f9080604881b50b3e079c1928d97065633d42298cfb02ca0b941718cdb005a0f941bd8573195a08c4100424381221de423d41e7836a02442cf85110a4a2874266872f10ea079c3bc8a950e35079e3f280030b8602a41618505051106d62cf809104a20cac048804f192e1cf436c84d5067e2fac0da80730caa336c1c281e587c60f5a0dac8ab04f600d20cec73511ea2eb43e8412f8f0a1fe43b740fb84861f6a048c38f000206d406d808d01221f6c07d81e504ae04bc0f3861d0fca1f7c1a187850f8e1dbc5468841044206720f3c09101b60d0c000808d05860b9c3f28a410b861d0c3a086b712d62a343ef82c50ede05043c281e70da5095e04680010fb6095c16182e706be1f943e884790a6a34ca12bc08d0122036c000861d0fca2a343ed87d10b4e016c122824b04ae04fc2cd87f483cb06d4048853303ca054c1b6825f06bf000416182e70fca29041af85c686db0db40f2c2e303c90db604880fb025e00340da85330002036c0a9825f05860b9417389f1005a1f9452083c90b8e0ddc3a183131271097e125850b04bd090e2d387d081f700040da80910fb603ec2ed858d0fca2fbc121830780b60b0c1db40fb811a024427e80db00021e0c3ad8847060e03ec02d80010fb60b0c173823f0fca165c2e4891281f71d6c000809101b602343c18847060e016c24481b504da1f6c12f850b0ba61f9452087c70fa203ec21843078eb600d4068880d143612ac13d827d0742092c28781e502a5090e048825f048606440a942c58ed21dfc0988306836b06d4226800114d201dc6dd833b0eee00b444784da83732074406850501520a1a0dac1b501b602443178001076a10442c780770b661af415983a100b200d413d827d04962e6428741b5800206d40dc85a9057a0b142828b1e83731d6c2c783b4836b1044048c2550c660e3c04680db02361d6c0dc858b012227fc280800f0482337c2db8019036a30d2120c2b1179230d2048c38f01220db4019805b023600041b8875b0372162c06d808d0c6609543ed83d105860a0c40e824100e600b21e8c7e5076f17243e8436d871e046c1b887e5011a09544498245027e0b0c6a4874312d623543ef42418b6e0ac46728bc9186a0f841c2836d101d02461c7811b06e20004520875b0372162c3f280db011a18cc12a845d076e0244684824119ee080c61a41b9871e046c1b880010fca02343ed894b076a06e43ef43b784aa0914161835f1a910ed603b83d11b75) (ReplayFast.packedGroup 6 0x346c06a879880d7004400787ab0ede01ac04c8d1b0f0a0a3404f80090bb6024c28889d4813f02640078d84813301ac3e380010fb6003c3d58011011a1f7c3b7875904ba07d448285db0fca1bf41648535135a1bb406a87430e821d1c3e88a4112d61a5c37986fb135e091c30581411c320e4c28b805b013e2bdc5938abf021a03da035c0110eb201ac19480fc80d71d6422b876f002202343ef800f0f561e1402687e50bb6298c3cc818d026901360358ad2802300443ac87e3000a1f1c0eb87df000a1f1c289800f0f56271439a86e109c20c4c1f640118eb21f8c00287c708ae003c3d5804d020e19ec093863701321e14084801101ae000c08e85df01b61f7a084c4f10fbe144c09740998c6e115c007809900aa10b400885f7197e05d2083c759000a1f1c22b800f0f56227c052878504ba02642cc801109e203e64e287de809b00143e38457001e1eac5318907009902563ac800f0bb6041c33d86c10dd6025407c8126812b233c3f5809516e2305a083c5db0fa21b7c440866f020e233c3f587c702ee1384526894c820f176c046800f0f561dbc48280fb8db61e1207cc5db011a1e0a06dc7d100121f6c1fb800f1a361eac3f18b351389034600787ab00121f6c3e8876f09b21e12049c00f06d501ee2ed86ca80b302343f1800500b21f1a035c53514d5016622483ef0e7a10641fa404d824e00a63c280a50cf5003e01487e3000a003c3e34029801e000401480930fca01ac3cc81b901b6023402680590b6e046c2a387430cfa1f6c0fc82070c420fcc1904059809a003c01480930fca01ac03d80db011a0acc06880f900b2151a07cc06d01f101663a086970e8600043ed805901362c143e340f988a2255469840598cfa01ac02c803500b61252068c28b009a003c01480930fca01ac06d808d0a8e000403587990e92181c3ef82cf05fe07d43b085f90aed024e2ed80918e1e1a740cb85d4809b12cc048804d0fc902460dc80db011a003c03587990fbe1e1404885b7023618c43b7409180d61e6400780010fb60b3c06d8785040e12f425d808d0fbe1f1c1458ce5071a02442e087430e9219c43038a9f035102460468a8c80f706e406d808d001e00043ed806b0f3212242db875b051633942ed838d0fca0b3c6a482cf0e861d24338867d0c0e1f1c3c28495086e123c1038b85057e0c02014c07b001e036c014811b0eb6176c3f2800104da01ac3cc85770f0900a600780010372036c0358785011a1e6410386810bb616cc145802880f7003c00084b3148201364e885db0d7500a61368799068e1dba007c04d005214cc048807b015202d4057850b01560a04007848905161f945208093094a216c3f1409399ca12ba007c02900f602bc0558cdb001e036c1a2400f81f601ec018841f08a6003c02680b5005202bc0558a410fb61f94048850b050201ac66d8799199a024c1b2858f0b16055c2fe876e81271f9416780f880f700a40488982809b00a4048804d0152260a026c0290122013400f81650062260a026c091031e01340a989dc809b024450c82b1031e00740bf84ae8053024408a818f01260a0c014807b1b6e106c11483250fe2024401480fb022a063c03d822907de0cfc20f802f009a106c19283a30126143408481910c3a135408c83d7021600b203dc091005203ec049811500d61434224807b011a036c30e87e5090603442a3407b8122024c03d817d006901ee2248091022a04243ed806b005203ec02d807b020e17643f2806b0f320a5c3e840298122024c141828b022a04243ed818f091203744f7801f0fc600a40b7803502ca016c18785d90fca06742d2416f822a02440c789ef012605f2014c091022a063c4f780930506037400f806b005205bc0bec04f077905be0b780348127045403580910392143408487db0322063c3cc80a9006209f4057801f178a00b40b28a3702fa27bc1d483a50fc6000c210845308ae024a0bec09100d600c408a818f0152007c0b2827d178a28dc0c880af005a0724286850502121f6c3cc80fb083e16dc21184530fc60e8c0018093801e0cfc1eb84d50ba6177c2c782030fbe05f4049878507ee156c22f41098322063c084835b19a235aa08ac091022a05fe05a8288822b024408a815380620a2208ac17f022a04b61d6839f0a1d0456048817f050a024400f8cf7095e05fa048c06b012209fc08080b5006202a408a817f025a054c40684a502d6173a096c09104fe00c40358101022a05fc05480b5025a12bc1c283ab0a1d05fe20f842308a60ff2096c06b012209fc05a80310152040408a812d1bee0d12096ca1d0a1e04b409dc38b17960e7c211412d82d60f3442640f98fca04b4124820717f903463a1867d0d5d02460688091058601ac07c850d050e05fc0c1813b0fe20bac1c583cd11fe061424481b4830701ac1b285ad036905fe07c850d050e05fc1b28ce50b5a0e745f0417f889203e4286828701a2024409d87f105d2134c656843c81f3034404882c300d605fc17582e9005a054c0c185df0b9a061424480fb01f21d9c1f74185830a00bc024885501f106163f18035030a1f7c03d84570cee0dd20c2c7670e79060e048817f02a61f8c17582e9005a061406882c300d61c3c2e883c703160a1c0c78505036a12240c1803500f6115c1ba8b3b0626199460187de836b03ec07c418b82fe)))) (q (q (ReplayFast.packedGroup 6 0xcc015808d0a86021c00482e905da07646b68bcb071635341cf839b1a2215cc2e684ff1bfe2ba4036802f06c2099c1158028806700042a184d30bb200cc04c802d020a02746ff84fe813b150c26985d9006602640168105011a002404e8cad003a0e6c1ea409d8a8617646fb808d0a1e32e419e81ab121e15ca04cc001011a150c19d83cb078a13fc287857303561d92019c0010a86134c2ec82c3011a021c04c809d106e340c6fb844500b600cc017806d022e1cb43c28815013e143c1eb8279031e0f8c00f80df0f3212244e1409f811a150c1e1850d0ae614bc3b2409d8a86134c2ec809d0a0e0bc204ec5430bb2111411f84108133150c26985d1010e15ac00084ff09a6176416180091bfe10f4283805b088e00b41b083d700ee0bc400880990eea06fc3cf4099914a0a2c18a40958f5606c43c2408d811a14440438265002102362928a1d0a22021c0048011011a024e04387e2811b161438f86df113e1684266836100ae0c44271408b89a6173450940878a46250c2ee88ef010e148c0e685430012037415c81b3035e074448b8cd2810f148c2ee81cd0a8634bc2d98bdd164a174c1cf8cb8809b013469440838dca150203fc65d0bd606645d8407b866a0b1a03ac0090fb61f2c1b08b0480d7000421a404383220b8c02140658812102c01dc03b166d0166000835104c501365c083a906a231545538beb197d00a62b48585002300043f0400f975e092a002c035016a02bc26d8b57087d000e00487da800300a4002800104a201ac014800104a2000c007801100fa00143e8817b0cfa1d0c0c680928003000400787ab017600040688005800a1e14000876f00061f7c02681670fc501360148001002201f4002826100061f7c3b7800f0f561e14026807b0fc9001600787ab005209443cc818d00021dbc00187df03ea004400287e500121f6c0938a570cf619fc33e828b0526220430186910fc611a418185db01060ce42da87c709122d3a002c00f0f5600a41288799041a000400187df1986087a001c029002200043b7800f0f5602343f1800505261f1c00180590fca0b2405d82510f32330c10686d107f208b40f88301027a14f4087851d03d901666778058800702343f18029002201f400787d1000601943a1807500121f6c03f83f704a2132203fc08d0fc6000c032874300ea00040684075801e2b8c3d540658fa2003c3d58029002200043b7807d0ce219f40bd825101f500a600787ab005201943f280750fa2021c3ef808d0fc60014001807f0f8d021e03287e5001e1eac16485531a9200043b7800f0f5601943f281f500ea1f44164801100fa1d0c3a486570ce219f430386db02f60bfc3c2828b0bee24fc092815d027e00bc42f407f94660cac3a186c30f7501d600787ab00ca1f94164801100021dbc37680750fbe2a340fa89ad0e861d143a4896b0e16181c46b89510abe0c0c06183910766043c30d4075811a0164226808a80cb019400787ab005200043b78a4b0e221e12032c00f0f5600a4000876f00ca01ac52580e30f09019600087c7000a1f8c04685db0b2e165422684fc80530044000876f001e1eac01487df03ea01943f282c9151a26b43a187450e9225ac385860709d613b44a8855f05fe0c0c0a283b30726033c08787fc80cb00043b780290fbe003c3d580090fb60fdc1f987d10f8e226c2ed87e30526295c3cc8c9702ce1e12014c08d0fc600143e3802900121f6c2ef83f711361f42014c08d0fc600143e380010ede004400787ab01760cac3dd80590fa20bf404e400182b200a4032807f0fca01d44ff87c7000a1f8c04687df001e1eac0008a8d0fb626b41f987430e8a1d2437086b712d6188438586070246137203ac0750892154203fc0090fb600a4008808700ea139c03f408780ca00a43f180050f8e050c043407f8b7601f403a85db014e1f1c3dd807f0bda246c0af884080ff16ec05387bb00ea1f1c2ed800f0f5614442d884890d96086a032c029002201f4007825b00fe1f8c03a87c70bc2210433a888700ca16ec00487db014e0fcc0b04065802201f412d800f005201fc3f180750bc219b4342881110ea02343ef87ab0f0a0a3468d82550f321f9446080650d3611ac4fb407f84aa00a400780050f8e112403f84f3139e08743f2407f801e1eac12d8785014a1a3c33d82550f3200443ef8513124e299403f89368053026404a808d0fc61f4400787ab04aa096c01482588133025404687e3000a1f1c001800f0f560a4c27987d10b2a050c2ef87bb0fca0cd416485311466323423c851d0a3e1d0c3a0849711ea1a1c05f81d5124102563e8801100fa003c3ef809504aa026400487db07ee027c3f185db109e165c3dd845d066a033468d831b16e2258a066c5db0671027e3e8800f0f56001400187c719ea1eec49086c1113e271204cc00f0f561f941648d490e8625ac54680950afe02643ed80cd19ea305a04cc00f0f561f941648d490e8625ac33880950fbe1f44008807d0ace1eec67a85e10b92016c42f813f11a902563e8801100fa003c0c6817b0cfa1d0c03580939a921f92035c00f0f5600243ed80110f3208340c686ff0fa1004604980110eb201ac3f5808d001e1eac04a87e505922a346a483730e85024e0358011011a1d6400787ab00ea2cf400087c70bb61f6c3f283f3151a26b43a18621041a) (q (ReplayFast.packedGroup 6 0x5ac071813c820f0ce40a2808313de129c066804f006604dc11781ad00ee00d40a980b7820e02dc380844482a70d3c3a58315027904de0a28095809e02544f7403380b200ca04ac22f026e02520a6c313181900a65d187d08037006c0144005888e013c6dd80770676001401a8107087d05162db8cdf152a015c2114101814a04020a1c325170104f666d8cd28277231c041413581060ce2097c56f0aea05c4009412d856a1d5a091c53710d503d607a8c2e823b007c4f7841f01b216da08dc2df0a7e053461c4117814a036a056c0ad01b900060008b16822b01dc1e984d30889043605a80dc82130abc5f888b3006208ac117824d14ed029e05d80a70059041e08180b6820300c406e407988aa230a015c3fb0c25009e00485110f0a01e4080801b85da341c013802b0006153c03b8411049607745f8850f01c6006c1cf80b70b6e089401a407980f21e12080c0610d9501e62888028808f12242d684f48053134c00186cb0052013c03b80350d3211140808af505ce172c1e580b700321832014c6cb005202ac2e58bb300f21714122402989a6176457a8d0300ee111421f833b079600a42bc860d0f0e011c3ab41058ece027c2238df719ca03fe1b7852b066101a6034802c81fb31640f1860481f702e406d40f788ca12ba075c46509b5038e232838a816f119405b40df88ca135206ec4850fb5036e23f87da81af12043ed40b5816a1f6a06ac49b0fb5034624f87da819f128c3ed40ad815a1f6a059c0b30fb5033624e87da817f12843ed40bb89961f6a05cc3890fb5029e26387da814b0e1c3ed4023891a008a051c859046901d630a8074803b0074075409f894a2c3204ec4870fb5026622283c5121e0cf2000c00105b10256000872c8127000407f408f8002373a046c00104cd021e0008268810700042f3407580021f9a036c0010bc5018600085e880b3000423040298002118a010c00109f5004e00084fe80130004043801300421f842dd84ad00120d843ed87e30f8e1f442c088a518421c7c392871d05260a941518319063e1a5c41d86bf0c1e219431c86a107023282010c0010fc2008400487db010e004c2a985850e3e1c9438e883b0d7e00a43e888610f0a1f8c00487db07ee227c2dd849309220a9c1ed86130c1e17cc31680428053008404386e68043021c009808d0a86154c0108011005201541a88c55051604942c0871f0dbe35fc244804b9402108a014c0090fb6150c043808d0026154c010801102b216ec01487d107ee1f8c3ac85810fee1c7c392871d0e521a1c41d88110d7e181c43286f1009612cc23380590f320184219820f066e2c9c40082cb0479016600487db07ee08cc68185d90f560b0c149875d04e60bfc0f481c1164d012e00487db132e29143cc805b049a091417382ef009e00d4691822a80531f8c3e887590b020fdc452871f0e4a1c742ff898f054a0a8c34b883b0d7e147430788650de218e4350862d0146010c1c08472804300043f080090fb616ec2c0871f0e4a1c7436f889f0c0620ec35f80290fa221843f1849309221dbc56482090c261c0c0108043866e020c30540218be62ef40a080210a8100a63f1800100122294145802906ae013c3968369045d00ce027809c8053015436b805914ee143c09d8139070a140c21184010649004e0098543011a024c0478011010e00a40048361106e37dc01685d916f612cc04d803300ea242c36740298002134401483e5078a10f4222806d08c500a62a1808d012602540148009010e12a42688043057610fc19d83cb005e0c9c1d78098808713440048087095200a404980951aba150c0468043003e012c04ccbeb1aee08ac2b1816d0ae5010e1c283af07ae0d541934013812602542a1808d106e021c0278099013a004c211832515e20ff41d1819109a600b405285d88027024c0218543011a02540278087013202743cc80110052357441b80090fb616ec244830b0026176401682c30762027c1cf83a5025a02961eb827f0871027e2c187290c0e1c74408872510761c7c44f86df0aa6007c6bb80b90152049401a805b047a052c0a684e5013e06241ae8944813f16942d082a30a3a082430987030be615044a0409d8e6236da04cc837088e1d9c6db8013005902562a180930086023c008802902b2021c2a987e3111a1e6400487db113e13342dd80990b4a124c24887850a3e081c10486130e06025204cc89f0dbe00243ed85bb05160a8415282a30a3a08243098703012a083c2a5808b03c217642728bb11bee0c643be87670efd02562c1871d10221c9441d86b103960fec0a58a0310e60efc2a040938aa6021c0148011012a056400487db0b0a1c7c38e8729113e2044303809318a6147c3d5818d0f320824149820d0cd20bfc0e581f6812b00243ed809501321f8c126888d06c2227c32c86cd0f4902563f180951119010e01485431a06010c26940998012093403b804f006a091411581011a4500ce00487db09a6022c0c88b7b0516143c04d85a506fe0de4238402980020234043854300121f6c019802b00521764259809903220a04287828b06fe2dec04d803102760d8423886cf0cce180439c85830b4a1fb204cc001010e026419787e08133021c04c80010fc21f8c3d582950f090266000808700120d842448033011a36dc0278447084613fc0c940298002) (ReplayFast.packedGroup 6 0x277c00787850006160c38f871d0cde1a1c40887ab0f32063404b828d0ff6072c1378a93029606641fd8660803300440078019020a006400e844b0e9a12941928374803b003c0068019003a0b9c03b82450496021c0a8811509a60554681401d801e338c00687850f76160c38f871d10221c9441d80030fbe19bc36f8ab70f321d6410381cf024629e401086b1003a0b3402e892a803b187c0a483fb00722eea00cc011003a003c0068785005e161438e86bf0e3e1a5c67180030fa21f7c1fb8a45085e0f6c02d8861066e0144103879905ce092c09f88af003233dc29c831700be1d62017c00d001e338c3ef84b30b0a1ca4303872510761c7c3c280030fa212e41fb83db00a2081c3cc8d030a66182c27585eb164e05e40e1829f0721007600e80108043145449e401d801e007400187d10f760fdc4ab401d8966003c2c1872510761c7400187d10f760fdc60b8533066a16e468180a30f31003e3f28011001a003c010800d0b0a1c7c007871d10ea1a1c066801d00ae170a00ec4b30f0a1eac06b82c91599003e3f2800f002100661b2848913de16b4237818f01360a1a007c019001e007444584b3013e339422385c3058603fa00ec00f0032027c6728447003a0d940418523023a063c017834f19b500be0c7809f19a632940714019803a003c06f804906ca00c4041802f0032148c2db8ce505660c8c1f38119009e108a024c00d0b0a1c7443a8029025a074c2de86bf0e3e012c26783f7142a03d41ed8b26805f115403c841f19ca014c093401d819a0d9404185230b6e0254672400f8fca0044006800f003a00865218d1b0f561e1402b828d0b061c7c343827108d6295200ec011001e033400e84b31485003e3f28011009200bc006800f089600841b285830e3a21d42e1874d058616b40c04021889612cc25d84bd14f61e143cc8583040e046c38f871d130a1a5430f812b07f5003e00683650106148c024802f0b0a1c7443a800f0b860b0c1988ce5071a161438e88750b860b0c1b387270c6a1c7c33784270f761e143ac881711f2198c03b824b15ba065409f861f10e618ac199806704162d142f8400f801a161438e881110ea1c9434f871f0cde0d940418553009200bc25987bb097612f43c28759004208cc03b84451c0a0cb419e8c61069a21cc2a28cd30c9e003c13f8629177500863c28799040e00846244049805e033400e80bb014e03341b28191010604f429180a519cd007606b801d01b500be3f28011009200bc2c2871d10ea015c0144049819a00bc049800d0a4616dc4f583250846106c0248058805f00bc3f28011006303344f782b1111600a41618180805f024c29185b719ca004404a80df0fca161438e8875012a00a409682c30a6600bc20f842300b22bc41d183fd032209f419f803507ae01a2017c04900b2034c018802f0836042c57883a307fa064419f81b6812b029408640938fca024c04a80cd0022222c09680290b7a155a04ac093010600341e785b113d6203406c8c0a8127020c1b2404f8b6e33940188417005e0d8c4078385005a0b94085404b85ae1bd200cc01905620dba00cccdf00320dba00ec0311c490036008800d164a129400e80550b121c7c36f804f085a0494025404f801a2c94252801d1a521f440068011009e0abc00183f700ff1eac1298798809f003459284a50022007469482b5055e161438e88750672020c027815d00af30643f2404f8a52129405280db01ba1ccc0818cdb19fd00760068b25003a015c001807f013e013a03fc00d164a129403f83231c0501fe0068b25094a01646db405781260034592807f013e0e3415780570021024e0068b2500fe0c8c2528101084501fe00e800d00fe024c027c2b7055e013c03b80b70069024e00e807f026a003459282b5055e14b425280a501b601dc05d80a7027a35b46d4407f801a2c941c682af0022016403f80578b0a1c7435f88750e3e1a5c0af87e5025a0b2402b83bf142a1e9a03fc4a50202107a02bc2d305a20b243fe87a70d460c3200ec00d164a0abc008801d013e219c26f401d801a0abc00e8d2100220a2c592818d071a1e643ef85890e52181c38e88110e3e1a1c36f82ff060207bc0f987bb0eb21eac04b8111041a183c137812100fd007600682af002200743f284990b0a1c7c38e88751022259445d80970f321eac25e820d004329e4400401d8672020c0068b25055e12941458011014a036c06e8103013604f40c3899e801b004400e800d00aa1154117812508420c4c438400d8672007402b89ef094a16a404a8a8b001a04dc690801b0042261c0d681430276024c209837a82770d041e5813a82870fac63b813b8a9a143a09bc01100ae02544f785830e3a21d438f8697067216a425380cd0912007400287d10fca0fdc25b812d08da14cc1bf850f035a261a04ac09500af337c02b85b70a2200440a68422825b2f343e841278b6a04ec2db41078e3e1c7434b88750fa200ce1fb8029096e0b0c612846e803b00440a289ef0066162438e881100aa04b436b8127028a27bc0198c45035a041c008852b094a050c2c4871f0d2e0154066848908ea0074055809b0a1e0dfc3e883f708e500ce083814513de14ac09b801b0065041e0a289ef0672129406680110106041c36b8157028612642c4815f8e3a21d40aec0290fc9055e67b818f069e))) (q (q (ReplayFast.packedGroup 6 0x1740b9401f81a2007a00ec01d0021003600680f6808f0034035403f801a022201ec00d068900ae006806c804f0034030401d801a1f8c0138785003a0ffc01587de804f002400683450fca1e1400687e30aa600f42c1871f0cde0aa445280250262009a01ec5830e3e227c36f80370e3a21d4392883b0c020ab416981a08077035404a403981720272015c5830e3e227c15386df0a261c8410b88b90b460e5409580cb00560f7a012c5830e3a21d4392883b18821c7c5b086df113e00dc3948607004a2e7c1698c330c2e014a012c69318820ab401282a50cd2071445240378a3e168c0d184e28063160c38e88750e4a20ec38f803105361d8a018c89f05321a4c5b0862505ba2ed2017c5830e3a21d4076860f054a1d8a013c0c90196088a00ec0110f8e1e1400e8021801a1f8a00ec5810e3e05a42c0871f113e0a9c36f86790a42183c54387f7166e2d8c438401b8b02086438f4019814e03ec06b80b3005900561f98a1e801b0044034800d00321e1400180150012006200ac5850e3e1b7c1f987df156e161438f888100921b7c1ed87f7166e0b6a006c01100d2006400183f3002a00342c1871f1102102c01b872510761c2c38e89ab042a00743658027003625142d58850803b006400183f300421eac3ae80090fbe22042048319081600c435f86970fa221942f585f30d4a0e042368473097202f401c4015801a008400c8009042a000c03483f30b06123c24587250e3a1ca43ef87ab0e1620ec3ae8607002a009c2ac8c0d063a007200ac0190012000c03487df001a160c394860700421eac1f9871d0eba1afc392883b0d3e1c2c38f88810dbe122c24782150fa20d2c432801d09c2139428b805b03c2005458a401d86322cdc2f581f3051e039c01c400d803a0064001800d0f8e0fcc03f401d80d20064004800307e600bc1578475015600f4387808b0bb20b0c2c089a90e3e1c9439488810c06181c2058037171a049401b83f30f3200740c48d590fee1d64107803a807b01a400c800900060fcc01787df0f321f442c0871f0e4a1c74440883b0d7e018c0e788650fee019c30f402f80d200641578475015600240018489091e122c5ee88e30fbe1e6428885810e3e1c7439486df1022181c01787d10116176460682c3031208dc59b402f8e52181c38e86bf0e4a20ec34f870b0e3e1b7c1f9806304722f3c2b0802f0696013a017c2cb05ed008600c82e70211006600887e5001a008400c85850e3a21d438f866f11021f1c3c2866307e60f6c01f840b08120e0c18c87fb0be618f4017803c807f1f1c2c2871f110200c43c280490e3a21d433786df005e06542f8813303360a72017c7c70b0a1c7c44080310f0a01241f983db0e3a21d433187290c0e1c9441d84bb1c0a03b43fe83530c1d006600887e5001a00842c2871f1102006429187c707e61c7443a86630e52181c3438031005e1eac02b85c3135a1d7445d803f08120c6470287fe807f122424784670b6e0a2c17f82730782056a017c02107e6161401780190a460abc471848912ce00dc1158b8d049a29dc0a98106805f0084006802f007e00442c287c707e61e641068a90805f00443e38799005e1e1201fc0110f561f9401f888b102d00fe3f280190a46238c2448021001a12ec25e87c70f320fcc2c1811b0e3e187c44080670d61008600887e500b2017c02b806900b2003400c805f0f56148c2c088770e3e1c74337868710ea26b401f80210f0900fe43b84b300a200fc05f80cf003e16b42c0871d10ea381439486070e4e18d4392883b0e3e1a1c44086df10ee062402387f719ae13145b6804b01de03a4079875904ee0c0c042818703d632ac20240478422011a01fc03f1a71011e2bd8489008e0194127875880d300343e3405f816a017c05f809480bf0d8c6728283050e0b940c7802d003e02e406780ac80b31f9400680590b0a1c7440888750f8e1e643c282cf1c0a19cc0fd8b6c80b3006402c8499001a017c3e340678af6089a02fc7990f5608342c0811b0e3a335c43a881105c22db202cc523016a0abc4718287019e02fc706403d87e6220401e404b809603f4053403d8d2e102c01e8b0480973164038813f0e19006600c8010807f02fc08b40198fca003402f85830e3e1b7c38e88750e4a20ec3e387df151a1e1429d8169115e21e434985bf00322adc16982cf0986012c02c803f0441017e3f28a8d0b021c7443a89ad0b821eac16182cf02121e62028cbdd019e02fc658404987e6123c55c402f87e6081c3fb4021851a182200ac5390b0a1c7435f88610e52181c39286030e161c7c44081f500a2008430d86430d52012400a828f005e0c140d2811302c62ce404084e916b90126307805b0092273202dcb4d15f101663318b0b0a76193a029c303033e0c02028c291060a030406286b4804303c40108302809f186c3548391126600ba025c7fd0c3617c41c8893280930e5c1cc894c80331614392883b0c161c7443a8bc307e210ec29d861f00321fda01cc6a9072200ba018c3f3149100be1ee8bcf0ac1008625c80e512b100763ef876f19862ce200cc20b0be5003e61887d0801b004400e8233001a00640078785000600242c187290c0e1c9441d871f0d0e19bc68d87ab0fbe2d1414686db0ff629e40bc8a9302560fec2f786610c9a09d40a780a102e622ba00ec019001a) (ReplayFast.packedGroup 5 0x3aa00cc03b016a010455882870032063c00f401d804e007200bc3f3091a001c1358581114a26a438f82a50546227c34b85a1072e005c2fd86a70c7e32841848022804f00a40138159000e002401685850e3e1b7c38e87251076227c001898f09261244408800b09c600dc02a85f1023e1a541fb87990eaa01243e9402d801200b41738245008e01cc055402f8516017a014c025003b00f42a9801c804f144c00e80090fbd0096003800900a100760ac80248017002c0104015913e1dc43cd87d300ea147c28e82090856051c38184ef077e0cdc2a0854b038e074c06186128017002c03e80630052007402580150b0a013c38f889f00ae169428c851b0f8e01f44b380c70c26189c01c401d803a002c00187e50b0a1c743cc8875059e352200ec0630016001c013801d05ce0384425804d06b100a60058063005e00a42c280590e4a20ec385871f113e00c41a1876f0fbe12fc2ac80b080b3000c01e402f800e016402e802f027200a600584bf0051018e0058027000e024400ec03d001700240054005800a0072030c9870039017e39f801c80a7014c109405d8dae007202cc42d00390116029804480ab014c0f0404d80de0072020cbeb003900e60298040805f0aac00e402d849a0072014c01d16aa0d42005c00b0041006e3318028801f12342488769001b385c376802e801701f402d801b0fca0074005800d0026016c01c85810e3a1afc01580070f76003c452828b188a29dc140864b08fa05ac1d3400f803a1224694800e801b1f94005802d001a0162014c2a50559003602680070b061c7443a800d005204b42de8816801b007402a8ae717020c8c0068d051aed013602c8039803a093c20e402d805a00e2005c0210fca0174005804d00b301f400d404d809a160438e87d110ea12dc40b400b801600ac02e807d00b2006e00d87c680b30074003842d0dae01341458beb144601642c085110e4a04bc41d8533182d002e02e807d0036002a02ec02100b7017401cc007016a016c01c405d8fca00b600380b506c600b201cc28715620a0c45e850d0139002e00e800b0f8d00b602d8007016a0a0c16182e510ee00b4259803880b70074003828b17d62294244809480b300741d283a3011d0136026801c8053222c014404f8b0a2284027405784321f22003c021000e160c38f889f01f21eaa018c7bb0fa200c43cc40078012001a018c3f700f5001e01087e50b061c7443a87251076310438f86df113e00dc39486070f5600c40038623055a0b24619400785260b240038b6c804b00943f24053842a0072028c0270121008e1dc8022809f1684025c48d0f8d01260a58a030476)) (q (ReplayFast.packedGroup 3 0x1e00e8001004a160438f87290c0e1c7435f88110e4a20ec301889f000a001c00185bb04d6144c01f851f04121c0c00a87d304660fdc43087f70086014c0a0812915521502002c009000300f4000801d0b061c7c392871d107621d402d8005131e22940d3801700361f32002c00f0cbd0006003801d0002001400e85830e3e1c7443a872510761a5c003800d114a1f4414580330fc9003636f84930fa21dbc3f2862315920ab2002c03b016a01041438a7700c100060038019003a000400284910ede00343f24005803a002c046802f114900060158007003201dc0008035015202bc50e800519b6004c2b78099078e) (ReplayFast.packedGroup 2 0x4401080050002000c00e800b000e160c38f87250e4e1b7c44f870b107618d4004898f0b461244249848d0f921d4c3b482a30ab213844e681c30be2184c05883490ffa189c08780448013005c1ec40078b021c7c36f889f000e168c145899900c1))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have u50 := (R (R (R Z4140 u48 48) u112 112) u114 114)
  have u51 := (R (R (R Z4141 u48 48) u112 112) u115 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R Z1210 u72 72) u96 96),Z2122,Z3333⟩,⟨Z532,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3578⟩,⟨(R u71 Z726 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u117 Z2729 117),Z3823⟩,⟨Z1001,(R (R Z1875 u5 5) u53 53),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4053⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1293 u28 28) u58 58),(R (R Z2167 u105 105) u122 122),Z3386⟩,⟨Z596,(R u32 Z1494 32),Z2363,Z3661⟩,⟨(R u1 Z804 1),(R Z1715 u2 2),(R Z2777 u53 53),Z3860⟩,⟨(R u6 Z1073 6),(R u70 Z1941 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4076⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1365,(R (R Z2220 u105 105) u123 123),Z3465⟩,⟨(R u6 Z644 6),(R Z1533 u96 96),Z2401,Z3718⟩,⟨(R u51 Z902 51),(R (R (R Z1798 u67 67) u97 97) u115 115),(R Z2830 u53 53),Z3882⟩,⟨(R u7 Z1113 7),(R u7 Z1978 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4112⟩⟩,⟨⟨Z484,(R Z1422 u96 96),(R Z2274 u112 112),Z3521⟩,⟨Z686,Z1553,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3778⟩,⟨(R (R Z976 u28 28) u52 52),Z1834,(R (R Z2885 u52 52) u64 64),Z4032⟩,⟨(R u71 Z1152 71),Z2038,Z3301,(R (R Z4144 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1480 u89 89) u125 125),Z2329,Z3596⟩,⟨(R u71 Z732 71),(R u1 Z1647 1),(R u117 (R u113 Z2738 113) 117),Z3828⟩,⟨(R (R Z1027 u5 5) u53 53),(R u117 Z1892 117),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4060⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1317 u89 89) u122 122),Z2181,Z3417⟩,⟨(R u73 Z612 73),Z1500,(R Z2376 u112 112),Z3689⟩,⟨(R u50 Z849 50),(R (R (R Z1744 u66 66) u97 97) u114 114),(R u117 Z2787 117),Z3864⟩,⟨Z1079,(R u70 Z1949 70),Z3198,Z4081⟩⟩,⟨⟨(R u73 Z451 73),(R Z1373 u123 123),Z2252,Z3491⟩,⟨(R u6 Z651 6),(R u32 Z1538 32),Z2420,Z3724⟩,⟨(R u51 Z911 51),Z1812,Z2840,Z3886⟩,⟨(R u7 Z1122 7),(R u71 Z1994 71),Z3245,Z4119⟩⟩,⟨⟨(R u73 Z501 73),(R Z1427 u96 96),Z2283,Z3550⟩,⟨(R u7 Z695 7),Z1575,(R u51 Z2613 51),Z3784⟩,⟨Z986,Z1838,Z2897,Z4037⟩,⟨Z1158,(R (R Z2059 u72 72) u112 112),(R (R Z3316 u96 96) u112 112),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1234 57),(R (R Z2143 u44 44) u58 58),Z3373⟩,⟨Z562,(R u32 Z1484 32),Z2337,Z3616⟩,⟨(R u32 Z751 32),(R Z1661 u49 49),Z2753,Z3835⟩,⟨(R u117 Z1045 117),(R u6 Z1920 6),Z3098,Z4065⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),(R Z1321 u122 122),(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨(R u73 Z619 73),Z1516,(R Z2381 u112 112),Z3706⟩,⟨(R u50 Z860 50),(R u51 Z1749 51),(R Z2805 u114 114),Z3874⟩,⟨(R u70 Z1095 70),Z1958,(R (R Z3205 u122 122) u125 125),Z4088⟩⟩,⟨⟨Z459,Z1405,Z2259,Z3505⟩,⟨(R u70 Z668 70),(R u32 Z1543 32),Z2425,Z3739⟩,⟨Z929,(R (R Z1825 u44 44) u52 52),(R Z2857 u115 115),Z4020⟩,⟨(R u7 Z1129 7),(R u71 Z2002 71),(R (R Z3258 u123 123) u125 125),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨Z510,(R Z1451 u61 61),(R Z2300 u61 61),Z3566⟩,⟨(R u7 Z703 7),(R Z1581 u96 96),Z2690,Z3791⟩,⟨Z990,Z1842,Z2907,Z4044⟩,⟨(R u32 Z1174 32),(R u57 Z2067 57),Z3320,Z4167⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1275,Z2161,Z3380⟩,⟨Z579,Z1490,(R Z2353 u48 48),Z3632⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u50 Z1701 50),Z2767,Z3841⟩,⟨(R u6 Z1063 6),(R u6 Z1925 6),(R (R Z3102 u122 122) u123 123),(R (R Z4069 u48 48) u112 112)⟩⟩,⟨⟨Z433,(R (R Z1345 u28 28) u59 59),Z2205,Z3441⟩,⟨Z633,(R Z1528 u96 96),Z2395,Z3712⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u51 Z1763 51),(R u51 Z2813 51),Z3878⟩,⟨(R u70 Z1102 70),(R u7 Z1973 7),(R Z3210 u122 122),Z4104⟩⟩,⟨⟨(R Z473 u66 66),Z1415,Z2269,Z3512⟩,⟨(R u70 Z676 70),Z1547,(R Z2431 u112 112),Z3757⟩,⟨Z951,Z1830,(R (R Z2880 u52 52) u64 64),(R (R Z4024 u48 48) u112 112)⟩,⟨(R u71 Z1144 71),Z2011,(R (R Z3263 u123 123) u125 125),Z4131⟩⟩,⟨⟨Z519,Z1456,Z2306,Z3572⟩,⟨(R u71 Z717 71),(R Z1585 u96 96),(R (R Z2694 u114 114) u115 115),Z3817⟩,⟨Z994,Z1849,Z2911,Z4048⟩,⟨Z1190,(R u57 Z2078 57),Z3325,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z1213 u72 72) u96 96),Z2124,Z3335⟩,⟨Z538,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3579⟩,⟨(R u71 Z727 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u117 (R u113 Z2732 113) 117),Z3824⟩,⟨Z1002,(R (R Z1876 u5 5) u53 53),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4054⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1295 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨(R (R Z601 u5 5) u9 9),(R u32 Z1496 32),Z2365,Z3663⟩,⟨(R u1 Z806 1),Z1730,(R u117 Z2781 117),Z3861⟩,⟨(R u6 Z1074 6),(R u70 Z1944 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4078⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R (R Z1370 u89 89) u123 123),(R Z2221 u123 123),Z3469⟩,⟨(R u6 Z647 6),Z1534,(R Z2404 u48 48),Z3719⟩,⟨Z903,Z1799,(R u117 Z2834 117),Z3883⟩,⟨(R u7 Z1116 7),(R u71 Z1988 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4113⟩⟩,⟨⟨Z493,(R Z1423 u96 96),(R Z2275 u112 112),Z3522⟩,⟨(R u7 Z688 7),Z1571,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3780⟩,⟨(R (R Z977 u28 28) u52 52),Z1835,Z2890,Z4033⟩,⟨(R u71 Z1153 71),Z2040,(R (R Z3313 u96 96) u112 112),(R (R Z4145 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),Z3351⟩,⟨(R (R Z553 u28 28) u44 44),Z1481,Z2334,Z3613⟩,⟨Z735,(R u1 Z1649 1),(R u117 (R u113 Z2739 113) 117),Z3829⟩,⟨Z1032,(R (R Z1900 u69 69) u97 97),Z3095,Z4061⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1318 u89 89) u122 122),Z2185,Z3425⟩,⟨(R u73 Z613 73),Z1512,(R Z2377 u112 112),Z3690⟩,⟨(R u50 Z854 50),(R (R Z1745 u66 66) u114 114),(R u117 Z2788 117),Z3866⟩,⟨(R u70 Z1086 70),(R u70 Z1950 70),Z3199,(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨(R u73 Z453 73),(R (R Z1374 u89 89) u123 123),Z2253,Z3495⟩,⟨(R u6 Z653 6),(R u32 Z1539 32),Z2421,Z3733⟩,⟨(R u51 Z913 51),(R (R Z1820 u44 44) u52 52),Z2841,Z4015⟩,⟨(R u7 Z1124 7),(R u71 Z1997 71),Z3246,Z4121⟩⟩,⟨⟨(R u73 Z503 73),Z1428,Z2289,Z3559⟩,⟨(R u7 Z697 7),Z1576,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3786⟩,⟨Z987,Z1839,Z2902,Z4038⟩,⟨Z1163,(R (R Z2061 u72 72) u112 112),Z3317,Z4164⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1237 u9 9),Z2154,Z3375⟩,⟨Z575,(R u32 Z1485 32),Z2339,Z3619⟩,⟨(R (R Z761 u8 8) u48 48),Z1693,(R u50 Z2764 50),Z3837⟩,⟨(R (R Z1051 u69 69) u81 81),(R u6 Z1921 6),(R (R Z3099 u122 122) u123 123),Z4066⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),Z1322,(R (R Z2194 u44 44) u59 59),Z3434⟩,⟨Z622,Z1517,Z2382,Z3707⟩,⟨(R u50 Z863 50),(R u51 Z1752 51),Z2806,Z3875⟩,⟨(R u70 Z1097 70),(R u7 Z1965 7),(R (R Z3206 u122 122) u125 125),Z4089⟩⟩,⟨⟨Z460,Z1409,Z2263,Z3508⟩,⟨(R u70 Z670 70),(R u32 Z1544 32),Z2427,Z3746⟩,⟨(R (R (R Z947 u67 67) u81 81) u115 115),Z1826,Z2859,Z4021⟩,⟨(R u7 Z1130 7),(R u71 Z2003 71),(R (R Z3259 u123 123) u125 125),Z4128⟩⟩,⟨⟨(R u73 Z512 73),(R Z1452 u61 61),(R Z2301 u61 61),Z3568⟩,⟨(R u7 Z704 7),(R Z1582 u96 96),Z2691,Z3792⟩,⟨Z991,Z1843,Z2908,Z4045⟩,⟨(R u32 Z1178 32),(R u57 Z2070 57),Z3321,(R u32 Z1178 32)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1277,(R (R Z2164 u105 105) u122 122),Z3382⟩,⟨Z580,Z1491,Z2360,Z3633⟩,⟨(R u1 Z795 1),(R u50 Z1705 50),Z2768,Z3854⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),(R Z3103 u123 123),Z4073⟩⟩,⟨⟨Z434,(R (R Z1346 u28 28) u59 59),Z2214,Z3443⟩,⟨(R u6 Z635 6),(R Z1529 u96 96),Z2396,Z3713⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1777,Z2815,Z3879⟩,⟨(R u70 Z1103 70),(R u7 Z1974 7),Z3211,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z474,Z1416,(R Z2270 u112 112),Z3515⟩,⟨(R u70 Z677 70),Z1549,(R Z2432 u112 112),Z3763⟩,⟨Z952,Z1831,(R (R Z2881 u52 52) u64 64),Z4028⟩,⟨(R u71 Z1146 71),Z2023,Z3291,(R (R Z4132 u48 48) u112 112)⟩⟩,⟨⟨(R Z525 u67 67),Z1457,Z2311,Z3574⟩,⟨(R u71 Z720 71),(R u32 Z1589 32),(R (R Z2695 u114 114) u115 115),Z3818⟩,⟨Z997,Z1850,(R u57 Z2928 57),Z4049⟩,⟨Z1193,(R u57 Z2081 57),Z3327,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z1214 u72 72) u96 96),Z2126,Z3337⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3589⟩,⟨(R u71 Z729 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u117 (R u113 Z2733 113) 117),Z3826⟩,⟨Z1003,(R u117 Z1881 117),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4055 u48 48) u112 112)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1307,(R Z2169 u122 122),Z3390⟩,⟨(R (R Z602 u5 5) u9 9),(R u32 Z1497 32),Z2372,Z3665⟩,⟨Z845,(R (R (R Z1742 u66 66) u97 97) u114 114),(R u117 Z2782 117),Z3862⟩,⟨(R u6 Z1076 6),(R u70 Z1946 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4079⟩⟩,⟨⟨(R (R Z446 u2 2) u9 9),(R (R Z1371 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3472⟩,⟨(R u6 Z648 6),(R u32 Z1535 32),(R Z2406 u48 48),Z3721⟩,⟨(R u51 Z905 51),Z1800,(R u117 Z2835 117),Z3884⟩,⟨(R u7 Z1118 7),(R u71 Z1991 71),(R (R Z3235 u61 61) u64 64),Z4114⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),(R Z1424 u96 96),Z2276,Z3524⟩,⟨(R u7 Z691 7),Z1572,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3782⟩,⟨Z978,Z1836,Z2894,Z4034⟩,⟨(R u71 Z1155 71),Z2043,(R (R Z3314 u96 96) u112 112),(R (R Z4146 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1229 57),(R (R Z2141 u44 44) u58 58),Z3353⟩,⟨Z556,(R u32 Z1482 32),Z2335,Z3614⟩,⟨(R u32 Z742 32),(R u1 Z1653 1),(R u117 (R u113 Z2745 113) 117),Z3830⟩,⟨(R u117 Z1034 117),Z1905,Z3096,Z4062⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1319 u89 89) u122 122),Z2188,Z3427⟩,⟨Z616,Z1513,(R Z2378 u112 112),Z3691⟩,⟨Z856,Z1746,Z2793,Z3868⟩,⟨(R u70 Z1089 70),(R u70 Z1951 70),Z3200,Z4086⟩⟩,⟨⟨(R u73 Z454 73),Z1403,Z2257,Z3500⟩,⟨(R u70 Z664 70),(R u32 Z1540 32),Z2422,Z3735⟩,⟨(R u51 Z916 51),(R (R Z1823 u44 44) u52 52),(R u117 Z2846 117),Z4016⟩,⟨(R u7 Z1126 7),(R u71 Z1999 71),Z3247,Z4122⟩⟩,⟨⟨(R u73 Z504 73),Z1449,(R Z2297 u61 61),Z3563⟩,⟨(R u7 Z700 7),Z1578,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3787⟩,⟨Z988,Z1840,Z2903,Z4039⟩,⟨(R u32 Z1168 32),(R (R Z2062 u72 72) u112 112),Z3318,Z4165⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1269,Z2156,Z3376⟩,⟨Z577,Z1487,Z2348,Z3620⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u50 Z1696 50),(R u50 Z2765 50),Z3839⟩,⟨Z1057,(R u6 Z1923 6),(R (R Z3100 u122 122) u123 123),Z4067⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z1336,(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨(R u73 Z625 73),Z1525,Z2393,Z3708⟩,⟨(R Z866 u2 2),(R u51 Z1754 51),(R u51 Z2811 51),Z3876⟩,⟨(R u70 Z1099 70),(R u7 Z1967 7),(R (R Z3207 u122 122) u125 125),Z4102⟩⟩,⟨⟨Z463,Z1410,Z2264,Z3509⟩,⟨(R u70 Z673 70),Z1545,(R Z2429 u112 112),Z3749⟩,⟨(R (R (R Z948 u67 67) u81 81) u115 115),Z1827,Z2862,Z4022⟩,⟨(R u71 Z1139 71),(R u71 Z2004 71),(R (R Z3260 u123 123) u125 125),Z4129⟩⟩,⟨⟨(R u73 Z513 73),(R Z1453 u61 61),(R Z2302 u61 61),Z3569⟩,⟨(R u7 Z706 7),(R Z1583 u96 96),Z2692,Z3810⟩,⟨Z992,Z1847,Z2909,Z4046⟩,⟨(R u32 Z1181 32),(R u57 Z2072 57),Z3323,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1291 u28 28) u58 58),(R Z2165 u105 105),Z3384⟩,⟨Z584,(R u32 Z1492 32),Z2361,Z3654⟩,⟨(R u1 Z798 1),(R u50 Z1707 50),(R u50 Z2770 50),Z3858⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),(R Z3104 u122 122),Z4074⟩⟩,⟨⟨Z437,(R (R Z1347 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),Z3445⟩,⟨(R u6 Z638 6),(R Z1530 u96 96),Z2398,Z3715⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R (R (R Z1795 u67 67) u97 97) u115 115),(R u51 Z2823 51),Z3880⟩,⟨Z1105,(R u7 Z1976 7),Z3231,Z4109⟩⟩,⟨⟨Z480,Z1417,(R Z2271 u112 112),Z3517⟩,⟨(R u70 Z679 70),Z1550,(R Z2433 u112 112),Z3775⟩,⟨(R (R Z973 u28 28) u52 52),Z1832,(R Z2883 u64 64),Z4029⟩,⟨(R u71 Z1148 71),(R (R Z2033 u8 8) u48 48),Z3292,Z4139⟩⟩,⟨⟨Z527,Z1462,Z2317,Z3575⟩,⟨(R u71 Z721 71),(R u32 Z1595 32),(R (R Z2696 u114 114) u115 115),Z3820⟩,⟨Z998,Z1851,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4051⟩,⟨Z1196,(R Z2086 u9 9),Z3328,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z1220 57),Z2135,Z3339⟩,⟨(R (R Z551 u28 28) u44 44),(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3591⟩,⟨(R u71 Z730 71),(R u1 Z1644 1),(R u117 Z2736 117),Z3827⟩,⟨Z1004,(R u117 Z1886 117),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4059⟩⟩,⟨⟨(R u71 Z311 71),Z1312,Z2170,Z3415⟩,⟨Z610,Z1499,Z2374,Z3670⟩,⟨Z847,(R (R (R Z1743 u66 66) u97 97) u114 114),(R u117 Z2783 117),Z3863⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),(R (R Z3184 u58 58) u64 64),Z4080⟩⟩,⟨⟨(R u73 Z450 73),(R (R Z1372 u89 89) u123 123),Z2251,Z3488⟩,⟨(R u6 Z650 6),(R u32 Z1537 32),Z2419,Z3722⟩,⟨(R u51 Z907 51),Z1803,(R u117 Z2836 117),Z3885⟩,⟨(R u7 Z1120 7),(R u71 Z1993 71),(R (R Z3236 u59 59) u64 64),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z500 u3 3) u9 9),(R Z1426 u96 96),Z2280,Z3531⟩,⟨(R u7 Z694 7),Z1573,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3783⟩,⟨Z981,Z1837,Z2896,Z4036⟩,⟨(R u71 Z1156 71),Z2049,(R (R Z3315 u96 96) u112 112),Z4162⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1231 57),(R Z2142 u58 58),Z3372⟩,⟨Z561,(R u32 Z1483 32),Z2336,Z3615⟩,⟨(R u32 Z745 32),(R u1 Z1655 1),(R (R u117 Z2750 117) u125 125),Z3833⟩,⟨(R u117 Z1039 117),(R u6 Z1918 6),Z3097,Z4063⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),(R (R Z1320 u89 89) u122 122),(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨(R u73 Z618 73),Z1514,(R Z2379 u112 112),Z3696⟩,⟨(R u50 Z858 50),Z1748,Z2794,Z3873⟩,⟨(R u70 Z1091 70),Z1952,Z3204,Z4087⟩⟩,⟨⟨(R u73 Z457 73),Z1404,Z2258,Z3501⟩,⟨(R u70 Z667 70),(R u32 Z1541 32),Z2424,Z3737⟩,⟨(R Z919 u3 3),(R (R Z1824 u44 44) u52 52),(R u117 Z2847 117),Z4018⟩,⟨(R u7 Z1127 7),(R u71 Z2000 71),Z3257,Z4123⟩⟩,⟨⟨Z506,(R Z1450 u61 61),(R Z2299 u61 61),Z3564⟩,⟨(R u7 Z701 7),Z1579,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3789⟩,⟨Z989,Z1841,Z2906,(R (R Z4040 u48 48) u112 112)⟩,⟨(R u32 Z1172 32),(R (R Z2063 u72 72) u112 112),Z3319,Z4166⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1274,Z2158,Z3378⟩,⟨Z578,Z1488,(R Z2351 u48 48),Z3629⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u50 Z1699 50),(R u50 Z2766 50),Z3840⟩,⟨(R u6 Z1060 6),(R u6 Z1924 6),(R (R Z3101 u122 122) u123 123),Z4068⟩⟩,⟨⟨Z421,(R (R Z1344 u28 28) u59 59),Z2203,Z3439⟩,⟨(R Z630 u69 69),Z1526,Z2394,Z3710⟩,⟨Z882,(R u51 Z1760 51),(R u51 Z2812 51),Z3877⟩,⟨(R u70 Z1100 70),(R u7 Z1968 7),(R (R Z3209 u122 122) u125 125),Z4103⟩⟩,⟨⟨Z466,Z1411,Z2265,Z3510⟩,⟨(R u70 Z674 70),Z1546,(R Z2430 u112 112),Z3756⟩,⟨(R (R (R Z950 u67 67) u81 81) u115 115),Z1828,Z2863,Z4023⟩,⟨(R u71 Z1142 71),Z2005,(R Z3262 u123 123),Z4130⟩⟩,⟨⟨(R u73 Z516 73),(R Z1454 u61 61),Z2304,Z3570⟩,⟨Z709,(R Z1584 u96 96),Z2693,Z3816⟩,⟨Z993,Z1848,Z2910,Z4047⟩,⟨(R Z1186 u8 8),(R u57 Z2076 57),Z3324,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1292 u28 28) u58 58),(R (R Z2166 u105 105) u122 122),Z3385⟩,⟨Z590,(R u32 Z1493 32),Z2362,Z3656⟩,⟨(R u1 Z800 1),(R u50 Z1710 50),(R u50 Z2771 50),Z3859⟩,⟨(R u6 Z1071 6),(R u70 Z1940 70),Z3158,Z4075⟩⟩,⟨⟨Z440,Z1354,(R (R Z2219 u105 105) u123 123),Z3446⟩,⟨(R u6 Z642 6),(R Z1531 u96 96),Z2399,Z3716⟩,⟨Z898,(R (R (R Z1796 u67 67) u97 97) u115 115),(R u51 Z2824 51),Z3881⟩,⟨Z1110,(R u7 Z1977 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4111⟩⟩,⟨⟨Z481,Z1421,(R Z2272 u112 112),Z3519⟩,⟨Z682,Z1552,(R u50 Z2560 50),Z3776⟩,⟨(R (R Z975 u28 28) u52 52),Z1833,(R (R Z2884 u52 52) u64 64),Z4030⟩,⟨(R u71 Z1150 71),(R (R Z2035 u8 8) u48 48),Z3295,(R (R Z4143 u48 48) u112 112)⟩⟩,⟨⟨Z528,Z1468,(R (R Z2323 u105 105) u125 125),Z3577⟩,⟨(R u71 Z723 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2697 u114 114) u115 115),Z3821⟩,⟨Z1000,Z1852,Z3052,Z4052⟩,⟨Z1202,Z2117,Z3331,Z1202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
