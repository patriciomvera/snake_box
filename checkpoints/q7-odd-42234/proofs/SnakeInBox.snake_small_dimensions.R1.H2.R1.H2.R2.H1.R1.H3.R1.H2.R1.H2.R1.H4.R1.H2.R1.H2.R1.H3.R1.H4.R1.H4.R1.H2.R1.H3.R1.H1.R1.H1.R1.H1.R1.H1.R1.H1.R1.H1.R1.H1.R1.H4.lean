import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 101716705222823) (lf 139650460008506) (lf 101716705222823) (lf 101716705222823)) (lf 292768064398032928) (lf 17114603743)) (node (node (lf 99516339658901) (lf 141304358969537) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 13893165251) (lf 55531914428452)) (node (node (lf 2214830107) (lf 3326245) (lf 2214830107) (lf 2214830107)) (lf 270246767524872212) (lf 15906480325) (lf 495455339819909162)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 51682885648454) (lf 69826572574799))) (node (node (node (lf 147339658756124) (lf 141303956299961) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (lf 141300197630113) (lf 53332690051105)) (node (node (lf 118207768879251) (lf 9482770506747171569856) (lf 118207768879251) (lf 118207768879251)) (lf 62125695688745) (lf 14027382921) (lf 61029808365639)) (node (node (lf 1302559) (lf 3227961) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 16040730831) (lf 68727060930667)) (node (node (lf 55528088969251) (lf 1376296) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 14564384981) (lf 132507192058031))) (node (node (node (lf 3422724115) (lf 17181941996) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 138553498501216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 1153045214564909216)) (node (node (lf 119307280507029) (lf 3293449) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766697) (lf 1044953874094915720) (lf 9076843046387410583718)) (node (node (lf 14966579355) (lf 3211591) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 16174948559) (lf 110016824881924623630434348)) (node (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 15101272217) (lf 1974385))) (node (node (node (lf 46730922074131) (lf 141304358756543) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 15369543875) (lf 15772459235)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 106113677910169) (lf 3277149) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 127005338427555) (lf 1884262) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 68725718556701) (lf 132507191877809)))) (node (node (node (node (lf 1335443) (lf 2023603) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 125357211287616) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 810733705035423890) (lf 141304224751857) (lf 810733705035423890) (lf 810733705035423890)) (lf 11879702695) (lf 15503843527) (lf 128108474425541)) (node (node (lf 4093911069) (lf 3309863) (lf 4093911069) (lf 4093911069)) (lf 103915996995733) (lf 5436465223) (lf 130307900334283)) (node (node (lf 11208532131) (lf 105563317338136) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 122610110881991) (lf 61030076833839))) (node (node (node (lf 13691617436) (lf 1153058410315186392) (lf 13691617436) (lf 13691617436)) (node (lf 10994736874783114616866) (lf 123159664394326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 53332622934048)) (node (node (lf 117658348617879) (lf 3162371) (lf 117658348617879) (lf 117658348617879)) (lf 62126769446957) (lf 14564335813) (lf 60480052314150)) (node (node (lf 2080595991) (lf 3309885) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 14966972615) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 117659019165736) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 136904298930391) (lf 131407411994831))) (node (node (node (lf 5570224147) (lf 140754468831420) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 131956697071716) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 1859683)) (node (node (lf 101715631349909) (lf 3244301) (lf 101715631349909) (lf 101715631349909)) (lf 864788446912544936) (lf 1486230763086635074) (lf 136904835916005)) (node (node (lf 8191210140627843104918) (lf 3195211) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864792845361676440) (lf 132506252353741) (lf 132507057873101)) (node (node (lf 1026919682362613922) (lf 126455917625396) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808193998979228) (lf 14966939803) (lf 62129789829200))) (node (node (node (lf 29139004497941) (lf 140203773386943) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 138555109113976) (lf 15906250925) (lf 15906250925)) (lf 14295867589) (lf 15504007363)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (lf 12550824083) (lf 7315497035) (lf 136905372803241)) (node (node (lf 123705863938201) (lf 3277151) (lf 123705863938201) (lf 123705863938201)) (lf 105015911276699) (lf 46734747664404) (lf 8855504637150434525356)) (node (node (lf 126455515504802) (lf 2064508) (lf 126455515504802) (lf 126455515504802)) (lf 140200551866543) (lf 1826911) (lf 141303419347153)))) (node (node (node (node (lf 1122313) (lf 16712130791) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 136352327729216) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 17114587351)) (node (node (lf 954862087519273109) (lf 141304224686273) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819226795) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3244331) (lf 6241624093) (lf 6241624093)) (lf 103915996881045) (lf 6375989323) (lf 129207851638955)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 135804653068439) (lf 69826438291503))) (node (node (node (lf 148439304618014) (lf 1153058409375531192) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204227498147) (lf 131955757547606) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 123710025179345)) (node (node (lf 18143619768329) (lf 3227907) (lf 18143619768329) (lf 18143619768329)) (lf 11216124835161333678124) (lf 14564237449) (lf 131407277777063)) (node (node (lf 6375596055) (lf 3309887) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 1712209) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 128654135607336) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 136903762043033) (lf 140203773452495))) (node (node (node (lf 10403094675) (lf 8523726910) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3162383) (lf 119309428007061) (lf 119309428007061)) (lf 1080969475564863656) (lf 129206509478091) (lf 16175145191)) (node (node (lf 53330676293663) (lf 3178833) (lf 53330676293663) (lf 53330676293663)) (lf 1116998273120665752) (lf 5704933443) (lf 130307900350637)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 1654938) (lf 62129655382064))) (node (node (node (lf 10182836931263069331474) (lf 1153061708313116862) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 8707709976289488486564) (lf 1026937276964839618) (lf 8634112179769926238370)) (node (node (lf 10537361555) (lf 3277083) (lf 10537361555) (lf 10537361555)) (lf 33538661834773) (lf 6241755205) (lf 1925227)) (node (node (lf 1008894837821505688) (lf 3309933) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 855787295844221082) (lf 118761551593620) (lf 1957999)) (node (node (lf 26940786647049) (lf 117660227125306) (lf 26940786647049) (lf 26940786647049)) (lf 1144019871287689374) (lf 69825498701903) (lf 132506789224625)))) (node (node (node (node (lf 11275534473) (lf 16577781975) (lf 11275534473) (lf 11275534473)) (node (lf 8560118005452542083208) (lf 123159530176596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 141303956119745) (lf 47830836371475) (lf 47830836371475)) (lf 16040583343) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (lf 846776247694688404) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 15235113123) (lf 136349643374616) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 1108007568621101206) (lf 132507192090831))) (node (node (node (lf 13825851550) (lf 8389492796) (lf 13825851550) (lf 13825851550)) (node (lf 129205167055019) (lf 126458870415456) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 123710025113761)) (node (node (lf 252219172996677640) (lf 3350935) (lf 252219172996677640) (lf 252219172996677640)) (lf 132503030849709) (lf 15638143113) (lf 135805189808295)) (node (node (lf 12819112095) (lf 3227973) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 1513271052884099148) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 139649252048936) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 16711885013) (lf 8855513644349823500462))) (node (node (node (lf 12013756563) (lf 141304358953199) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 1459212463857246274) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3293455) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 13893198019) (lf 15638257833)) (node (node (lf 10625612834976808796184) (lf 3162451) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638576115755) (lf 12470386349580669698066) (lf 132507057823949)) (node (node (lf 1324114368627269666) (lf 1736788) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 69823216705567) (lf 53332555767837) (lf 141303419363561))) (node (node (node (lf 117108257235091) (lf 141304359002337) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 56630687883331) (lf 55531981545509)) (node (node (lf 12550660251) (lf 3178789) (lf 12550660251) (lf 12550660251)) (lf 270246767524986916) (lf 13758980293) (lf 61030076801067)) (node (node (lf 2617548835) (lf 3309935) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 118761551593620) (lf 62129856929839)) (node (node (lf 252227970163572744) (lf 128655343566906) (lf 252227970163572744) (lf 252227970163572744)) (lf 35738356260897) (lf 12913153249393488019486) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 116561118134336) (lf 128104984289447) (lf 128104984289447)) (lf 292766964886405152) (lf 15101321375)) (node (node (lf 117108525703317) (lf 141304358904033) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 14430036163) (lf 486444291670442020)) (node (node (lf 1946378261) (lf 3162407) (lf 1946378261) (lf 1946378261)) (lf 101716973740197) (lf 1062963875027697860) (lf 486447590205374506)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 51682885648406) (lf 69826572574767))) (node (node (node (lf 1417373) (lf 136905775456441) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 53332689952801)) (node (node (lf 118208171548823) (lf 9482770506746634698944) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446959) (lf 15638143175) (lf 60480052543558)) (node (node (lf 2214846487) (lf 3277113) (lf 2214846487) (lf 2214846487)) (lf 66524816023605) (lf 13893198023) (lf 62129722712141)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 136903762043093) (lf 140203907735759))) (node (node (node (lf 5570207763) (lf 140754468831420) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 139653010145376) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 1153045214564843680)) (node (node (lf 119307817394327) (lf 3326217) (lf 119307817394327) (lf 119307817394327)) (lf 132503030833321) (lf 1044953874766020744) (lf 9076870068535266164902)) (node (node (lf 12819095703) (lf 3227975) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 132506252353743) (lf 110016824868412175078228012)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 136904298930329) (lf 62129856946257))) (node (node (node (lf 29139004465171) (lf 140204310388959) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 136355548954736) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 32437673615379) (lf 3277077) (lf 32437673615379) (lf 32437673615379)) (lf 12148170915) (lf 1679437) (lf 136904835899561)) (node (node (lf 123705863954585) (lf 3342685) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 95668787273890) (lf 1917034) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117051) (lf 12839366271999003951132) (lf 141303419347177)))) (node (node (node (node (lf 1597587) (lf 1859763) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 126456722931776) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 140202833862863)) (node (node (lf 954848893111279762) (lf 141304224751841) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819243183) (lf 15503909063) (lf 128108474425509)) (node (node (lf 6241394717) (lf 3326247) (lf 6241394717) (lf 6241394717)) (lf 99517816152213) (lf 6376005711) (lf 130307900137643)) (node (node (lf 11476967587) (lf 116558433779736) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 122610110881943) (lf 69826438324303))) (node (node (node (lf 385055) (lf 1153058410315186360) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 125358687682646) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 436900847076114464)) (node (node (lf 117658348609682) (lf 3187075) (lf 117658348609682) (lf 117658348609682)) (lf 62126769446953) (lf 15638077637) (lf 495452590436827174)) (node (node (lf 4228112411) (lf 3162431) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 16040714439) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 123709622509721) (lf 131407411994799))) (node (node (node (lf 5570256915) (lf 2089087) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 136354743648356) (lf 4094009387) (lf 4094009387)) (lf 15235375299) (lf 6913040483)) (node (node (lf 119307817394325) (lf 3260685) (lf 119307817394325) (lf 119307817394325)) (lf 1080961229026328744) (lf 1486246156383649867) (lf 15638257893)) (node (node (lf 1318945) (lf 3244363) (lf 1318945) (lf 1318945)) (lf 1116998273120764072) (lf 16175079633) (lf 132507057873069)) (node (node (lf 1026919682631049378) (lf 128654940913716) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1564735) (lf 1818826) (lf 62129789829168))) (node (node (node (lf 46731190542357) (lf 1153061708850118878) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 139654620758136) (lf 12684992677) (lf 12684992677)) (lf 15369609413) (lf 15504007331)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (lf 837768498751226002) (lf 5436448837) (lf 16175145129)) (node (node (lf 123708011454621) (lf 3318163) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 50583239688212) (lf 9298240007368015970476)) (node (node (lf 1384489) (lf 2080894) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 53332690001999) (lf 141303419347121)))) (node (node (node (node (lf 17716936713) (lf 16712130775) (lf 17716936713) (lf 17716936713)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 14967038111)) (node (node (lf 1237015) (lf 141304224555201) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1035945575865442498) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (lf 846777897163571364) (lf 7449731147) (lf 1071986469458690250)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 135804116066455) (lf 110620845065368920025317422))) (node (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 141302345490649)) (node (node (lf 252219172996694036) (lf 3260675) (lf 252219172996694036) (lf 252219172996694036)) (lf 11216124835161333661736) (lf 15637979273) (lf 135805324288167)) (node (node (lf 6375858207) (lf 3350935) (lf 6375858207) (lf 6375858207)) (lf 11511308769138242289688) (lf 62128917192783) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 131952670539816) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 15101272277) (lf 140203773452463))) (node (node (node (lf 12013707411) (lf 8523595838) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 7181492323)) (node (node (lf 101715631349897) (lf 3211535) (lf 101715631349897) (lf 101715631349897)) (lf 1466419) (lf 13758980291) (lf 132506789404841)) (node (node (lf 53328528777241) (lf 3211601) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 5704933395) (lf 139104127639757)) (node (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956079) (lf 14899822746) (lf 141303419363565))) (node (node (node (lf 10182981046451145187346) (lf 1148553160883421374) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1433647) (lf 1630279) (lf 1876069)) (node (node (lf 12550643867) (lf 3178785) (lf 12550643867) (lf 12550643867)) (lf 29140480991253) (lf 7315497029) (lf 61030211084387)) (node (node (lf 1008911880453079196) (lf 3342701) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 855787295844155546) (lf 14497259668) (lf 62129856929895)) (node (node (lf 2066251531580122365960) (lf 123157785346106) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1144019871287591070) (lf 69825498701855) (lf 9445818464107210014928)))) (node (node (node (node (lf 368669) (lf 1144050661371723990) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 125358553464916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 9371954918370892693662)) (node (node (lf 1252017190694215698) (lf 141303419248833) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 8781505959783715651750) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (lf 846777897163456660) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 8338730055520019054755) (lf 138548666662936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714830349899919622172) (lf 1108004270018969750) (lf 132507192090799))) (node (node (node (lf 1204243) (lf 8389361724) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 128657893703776) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 141302345490593)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783081) (lf 1044953874766020804) (lf 9076870068535266394310)) (node (node (lf 14966595743) (lf 3293509) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 14027448525) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 1474612) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 14564368537) (lf 9372026984762365821102))) (node (node (node (lf 801725406134829203) (lf 141304358953183) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3984766962290204688420) (lf 131957099724906) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 1459221259950268482) (lf 7181459491)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840803) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 10625756950164884652056) (lf 3195219) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 279256166205636650) (lf 1744981) (lf 132507057823917)) (node (node (lf 96218610196643) (lf 1753174) (lf 96218610196643) (lf 96218610196643)) (lf 11732417495893935505438) (lf 68725987057741) (lf 132507192074417))) (node (node (node (lf 99516339626131) (lf 141304359002305) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 56630687948871) (lf 59930162274341)) (node (node (lf 12550627475) (lf 3195173) (lf 12550627475) (lf 12550627475)) (lf 270246767524986900) (lf 15906480331) (lf 495455339820105802)) (node (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 1761367) (lf 69826572574823)) (node (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (lf 35738222010417) (lf 12913288357932668928030) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 548899) (lf 6577340466) (lf 548899) (lf 548899)) (node (lf 101716168335497) (lf 117660629778496) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421857) (lf 123710025162959)) (node (node (lf 117110136316053) (lf 141304358904001) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 15503777987) (lf 59380406452260)) (node (node (lf 6241361947) (lf 3211559) (lf 6241361947) (lf 6241361947)) (lf 101716973740181) (lf 1695823) (lf 495454789460115498)) (node (node (lf 6644129827) (lf 1245208) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 47834259308566) (lf 69826438324327))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 53332555735073)) (node (node (lf 118208171532435) (lf 9482770504547611443392) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605737) (lf 14564253833) (lf 60480052543526)) (node (node (lf 4228128799) (lf 3178813) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 14966972619) (lf 62129722712109)) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 119311441764505) (lf 140203907735727))) (node (node (node (lf 1812127763) (lf 17181941948) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 126459138850916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 9445746397715736690848)) (node (node (lf 101715094462601) (lf 3178765) (lf 101715094462601) (lf 101715094462601)) (lf 132504104607917) (lf 1044953874766004360) (lf 9076870067985174806694)) (node (node (lf 14966579351) (lf 3342663) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 15101206733) (lf 132507057873125)) (node (node (lf 810742502202319010) (lf 123157382692916) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808194401632412) (lf 16711884953) (lf 62129856946225))) (node (node (node (lf 46731190509587) (lf 140204310388927) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 138554572243056) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 1270031589472165906) (lf 3211543) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12148170899) (lf 5167996997) (lf 15638241449)) (node (node (lf 123708011454623) (lf 3162463) (lf 123708011454623) (lf 123708011454623)) (lf 103916399648923) (lf 50583239802948) (lf 9298240007368016167116)) (node (node (lf 126455112851618) (lf 1966192) (lf 126455112851618) (lf 126455112851618)) (lf 140200686117039) (lf 12839492374438441746460) (lf 132507057856721)))) (node (node (node (node (lf 1597603) (lf 16510632114) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 128655746220096) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744825) (lf 140202833862815)) (node (node (lf 954862087250813074) (lf 141304224751809) (lf 954862087250813074) (lf 954862087250813074)) (lf 16040468655) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3162411) (lf 4093878293) (lf 4093878293)) (lf 103916265447589) (lf 7449747535) (lf 131407411962059)) (node (node (lf 12013838499) (lf 117657945423896) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 135804250415255) (lf 69826438324271))) (node (node (node (lf 647199) (lf 1153058410315055288) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 53332622835744)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (lf 11215908654132681343016) (lf 14027366537) (lf 128108608643271)) (node (node (lf 6375596059) (lf 3211583) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 16040845519) (lf 68726792478797)) (node (node (lf 10773132750418941878306) (lf 125355600674856) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021037) (lf 16711885015) (lf 140203773485263))) (node (node (node (lf 3025491222364862709779) (lf 69826438225983) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 138553766936676) (lf 7315234859) (lf 7315234859)) (lf 1017924579749298371) (lf 7181475939)) (node (node (lf 101715094446217) (lf 3293453) (lf 101715094446217) (lf 101715094446217)) (lf 1080969475564880044) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 35736342749209) (lf 3293515) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120764056) (lf 1080987069898670284) (lf 139104127639781)) (node (node (lf 1026919682631073957) (lf 131953475846196) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244527) (lf 1818778) (lf 508967238280806448))) (node (node (node (lf 46732801155093) (lf 1153061708850118846) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 139654889193596) (lf 15906218149) (lf 15906218149)) (lf 15369674949) (lf 15772442819)) (node (node (lf 10671595675) (lf 3195163) (lf 10671595675) (lf 10671595675)) (lf 1482805) (lf 6241787981) (lf 16712016041)) (node (node (lf 123708011454617) (lf 3309923) (lf 123708011454617) (lf 123708011454617)) (lf 102816351084699) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 69825498701911) (lf 141303419314385)))) (node (node (node (node (lf 17717067785) (lf 17114783975) (lf 17717067785) (lf 17717067785)) (node (lf 8560118009301034123428) (lf 139650862661696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171361) (lf 17114587343)) (node (node (lf 47830433718291) (lf 141303956250849) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 14027382981) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 3326251) (lf 10537361557) (lf 10537361557)) (lf 846777897163571348) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 1108007568621101254) (lf 132507192090855))) (node (node (node (lf 1695903) (lf 68726792364093) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 123710025179297)) (node (node (lf 252215324504653832) (lf 3285391) (lf 252215324504653832) (lf 252215324504653832)) (lf 97318524526761) (lf 15638143185) (lf 135805726941351)) (node (node (lf 10805829787) (lf 3178821) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 136350717116456) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 136904298930389) (lf 9372026984762366017742))) (node (node (node (lf 10403111059) (lf 69826371108926) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 119309428007049) (lf 3244303) (lf 119309428007049) (lf 119309428007049)) (lf 3959857203) (lf 129206375243971) (lf 16712016103)) (node (node (lf 53330676293661) (lf 3244369) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399019) (lf 5839151171) (lf 139104127639725)) (node (node (lf 56628003266595) (lf 1523770) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956063) (lf 53332555767885) (lf 132507192107217))) (node (node (node (lf 86321931657363) (lf 141304359002361) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 47834057990211) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (lf 31339638464533) (lf 7315628109) (lf 61030211084331)) (node (node (lf 1008911880453079192) (lf 3162479) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 846779546229620890) (lf 118761551593620) (lf 69826572574827)) (node (node (lf 252227970163589156) (lf 125356808634426) (lf 252227970163589156) (lf 252227970163589156)) (lf 1144019321196232862) (lf 69825364418639) (lf 9445818464107210014896)))) (node (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 126458065109076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 1843297)) (node (node (lf 1252047977422446610) (lf 9482770506747171700960) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1450033) (lf 14564335815) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3162419) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 14027448519) (lf 1941613)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 1108007568553853078) (lf 140203907735783))) (node (node (node (lf 1543675923) (lf 68726725247036) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 131956428636256) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 1153045214564909264)) (node (node (lf 84122774184073) (lf 3211529) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849705) (lf 972891882010476680) (lf 9076870068535266394278)) (node (node (lf 10671579287) (lf 3342661) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 136903762026649) (lf 9372026984762097385646))) (node (node (node (lf 1220629) (lf 141304358953151) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 13758931139) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840787) (lf 15772278987) (lf 16175145189)) (node (node (lf 10625756967207516225564) (lf 3178845) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 279256166205636634) (lf 51132995625029) (lf 139104396091597)) (node (node (lf 127004935774371) (lf 1835104) (lf 127004935774371) (lf 127004935774371)) (lf 11732696719070832476190) (lf 68725987057693) (lf 141303419363537))) (node (node (node (lf 117108525670547) (lf 141304358969585) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 1468220762757849154) (lf 59380406698052)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (lf 252230719546621972) (lf 14027432133) (lf 495455339820105770)) (node (node (lf 3422855203) (lf 3187075) (lf 3422855203) (lf 3422855203)) (lf 35738222026797) (lf 52232641470535) (lf 62129856897103)) (node (node (lf 101716168335525) (lf 136351925076026) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666533936) (lf 15101321431) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 141841429446674) (lf 2023651) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521160359) (lf 123158187999296) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 140202833862871)) (node (node (lf 117110136348821) (lf 141304358772929) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 14430101703) (lf 130307766132963)) (node (node (lf 2214830101) (lf 3227943) (lf 2214830101) (lf 2214830101)) (lf 103915996995749) (lf 5436465227) (lf 131407546245323)) (node (node (lf 3615787041520735256611) (lf 102264782405656) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 51682885550102) (lf 61030076833871))) (node (node (node (lf 1679533) (lf 141303956054201) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 53332622934096)) (node (node (lf 86871620378770) (lf 9482761497348356702400) (lf 86871620378770) (lf 86871620378770)) (lf 62125695672361) (lf 15637995657) (lf 56631426072614)) (node (node (lf 6375612447) (lf 3277117) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 16040714443) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 116559507521576) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 15101272279) (lf 140203773485287))) (node (node (node (lf 3422740499) (lf 16980476092) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 1153045214162190496)) (node (node (lf 88520954912905) (lf 3195149) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607913) (lf 1663051) (lf 132506789404901)) (node (node (lf 14966841503) (lf 3162443) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 16174948557) (lf 139104396091627)) (node (node (lf 1026915284316102818) (lf 125356405981236) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298010295745849426076) (lf 9150593986187843240088) (lf 62129722499121))) (node (node (node (lf 46732801122323) (lf 140204310257855) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 139654083887216) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 1270046982769180699) (lf 3227927) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 12550824099) (lf 6241755211) (lf 16712081641)) (node (node (lf 106113677893785) (lf 3211615) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 50583239802900) (lf 9298240007368016167084)) (node (node (lf 126455515512999) (lf 2031736) (lf 126455515512999) (lf 126455515512999)) (lf 140200686117023) (lf 12839492372788570325020) (lf 132507057856689)))) (node (node (node (node (lf 13020446866) (lf 17114800375) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222793) (lf 131954281152576) (lf 101716705222793) (lf 101716705222793)) (lf 106115691323553) (lf 14967038159)) (node (node (lf 954862087519248530) (lf 141304224686305) (lf 954862087519248530) (lf 954862087519248530)) (lf 11745452199) (lf 127008023044291) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3195179) (lf 6241361941) (lf 6241361941)) (lf 103916265447573) (lf 5302214727) (lf 131407411765419)) (node (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 122609976533143) (lf 69826438291535))) (node (node (node (lf 647215) (lf 1121531562716496056) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 53332488618016)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (lf 11216124826914795126824) (lf 15638143173) (lf 135805726957799)) (node (node (lf 4228112407) (lf 3277119) (lf 4228112407) (lf 4228112407)) (lf 66524816023577) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 10773348923201055662114) (lf 126455112319016) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021021) (lf 14564384921) (lf 140203773485231))) (node (node (node (lf 10134659219) (lf 8523726942) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 6778806339)) (node (node (lf 119307280490633) (lf 3326221) (lf 119307280490633) (lf 119307280490633)) (lf 1080969475564880040) (lf 13893214411) (lf 136905372803303)) (node (node (lf 53328528793625) (lf 3342667) (lf 53328528793625) (lf 53328528793625)) (lf 1116994424494424216) (lf 5839167571) (lf 130307900350669)) (node (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 14899822746) (lf 62129789599792))) (node (node (node (lf 46732801187861) (lf 1153061708849987774) (lf 46732801187861) (lf 46732801187861)) (lf 15906349229) (lf 125908377247941) (lf 15772442787)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834789) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 864779649745649816) (lf 3178861) (lf 864779649745649816) (lf 864779649745649816)) (lf 855787295844221098) (lf 14497259716) (lf 9298240007367613317292)) (node (node (lf 26940786663433) (lf 116560715481146) (lf 26940786663433) (lf 26940786663433)) (lf 1144019871287689390) (lf 53332690001951) (lf 141303419314353)))) (node (node (node (node (lf 11342651529) (lf 17114783959) (lf 11342651529) (lf 11342651529)) (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 17114587295)) (node (node (lf 47830836387863) (lf 141303956250817) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 14564253893) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 3178801) (lf 12684861595) (lf 12684861595)) (lf 828761849185206420) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 12013887651) (lf 131951596797976) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 999917878962077846) (lf 140203907735787))) (node (node (node (lf 1695919) (lf 8389492828) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 125359358771296) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 141302345490641)) (node (node (lf 252219172996694024) (lf 3326211) (lf 252219172996694024) (lf 252219172996694024)) (lf 106114751783085) (lf 15638077577) (lf 131407143297191)) (node (node (lf 10805829783) (lf 3195205) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 1513262256791076940) (lf 68727060930637)) (node (node (lf 99517413499043) (lf 138549740404776) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 123709622493337) (lf 9372026984762366017710))) (node (node (node (lf 12013723795) (lf 69826371108926) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187619) (lf 15772262603) (lf 136904835915945)) (node (node (lf 53330676293657) (lf 3342673) (lf 53330676293657) (lf 53330676293657)) (lf 33539064487979) (lf 5839151123) (lf 139104396091621)) (node (node (lf 1324083581899038754) (lf 1572928) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823216705583) (lf 68725987057749) (lf 132507192107185))) (node (node (node (lf 99516071190675) (lf 141304359002353) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 10671579283) (lf 3277089) (lf 10671579283) (lf 10671579283)) (lf 33538661720085) (lf 14027432139) (lf 59930565173291)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 14295793812) (lf 62129856929871)) (node (node (lf 252227970163589128) (lf 126456320278586) (lf 252227970163589128) (lf 252227970163589128)) (lf 1581121) (lf 69825364418591) (lf 8892402629997261095088)))) (node (node (node (node (lf 630829) (lf 141303956300009) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 128657088397396) (lf 1400875) (lf 1400875)) (lf 141300197695649) (lf 53332690051153)) (node (node (lf 87421443301523) (lf 9482770506747171700928) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 15638077639) (lf 1892455)) (node (node (lf 846764701413228692) (lf 3195187) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953542185) (lf 14966989007) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 123709622509781) (lf 132507192058063))) (node (node (node (lf 1812111379) (lf 141304224653501) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 136354475212896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3615931174303144902723) (lf 1013431976446263456)) (node (node (lf 101715094462613) (lf 3227913) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607919) (lf 1044949476048404616) (lf 8781695141208057757862)) (node (node (lf 12819095707) (lf 3162439) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 15101206735) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 16711950553) (lf 9372022478413690945710))) (node (node (node (lf 29138736029715) (lf 141304358887647) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 14295802051) (lf 15504023779)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11289668610479358230546) (lf 15772246211) (lf 132506789388457)) (node (node (lf 106113677910173) (lf 3195229) (lf 106113677910173) (lf 106113677910173)) (lf 270248416591036442) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 127005338443943) (lf 1867876) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 68725718556749) (lf 141303419363505))) (node (node (node (lf 117110136283283) (lf 141304358969569) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 1468229558850871362) (lf 59380406698020)) (node (node (lf 1286173) (lf 3309861) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 15906513101) (lf 4058770143806306730026)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 52232641372183) (lf 62129856897071)) (node (node (lf 92919941079177) (lf 138550948364346) (lf 92919941079177) (lf 92919941079177)) (lf 292768064666533920) (lf 15101321423) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20325c3c811170d32160ee86bc99070b845d84c81902e165263fc2e5101931f632f81c10d9a1a6263dc3d110a131e640b886a98ef1c7c61b48d591aa00c263ac6c70d2931ce40a886a86db137c554836d0ba531c6398867c98df0e1441d4c6d90c61c4a635c731106d31a63de871298cf1dec4274c658ee6194c3514c63879621b2630c3cb0f961dc44364c5f80fe0c621fcc3f90c5131761a5808506a1316e627880c98b306a458a4c578e3a19f2590cb210061315624586d50b5a130a629c5ad105d314603682fc989f00240058670989b112422284be9897055c3144c4985561f2a623c7710fed31162a785649887063c4064c418eea213a61fc33d105530f62a785669877053c31648c5804213244a388c49873153c4024c378c9a19fa61ac4e10b9530ce27085d29667205c5994c3190ee2102617c7850d4530b62f6884e9857153c2eb856698531e143524c278aaa22a2612c5e90b95308e44788409843223c4244c1f8e3a211a60ec5510aa62a8260dc64d0e52115c33e4c198d9e22244154c178e4e20e260ac8891081304e3268c118e3e19f2456c97f11592ace0aa8a9d956600c248ac021153a240a45cc915099222e44a74c0f8e0a1bf427484c8981b1c9c5464c0b80d20bea5adc06d16b5302619182d506f60be2603c6d90d7530164628020980700342704c018a9e2ffa455c2d9115322ac4544bff80da159a5fec38f10752fee03682fa97f31c8441b497980621e4c46c896b12f121561e88854928f25f44a343c3888613e423843c18786008c1e04bdf91222f7a5ccc54917312fde02b80a696730ee459c4bf589fe13f434a4bf383c21b025f8c7a117df078435e4bed8ec221025f5c86b10de0f9c5844bbd89222ef25f4c819001a123c5f3c6bb17cb1b043d081e297c71e843fd4bdd90821d843b18bdc97c3197c34c4bdf90821d7c3ae8bdd80522f6e1dc884497b3166424e859c97af04dc0a1842897ab149c28d87fa97a71e8c2a087fa97a30d040b680dc979f17043224bcd876a0c525e5c4890d752c0e3d08b0297931b4435e4bc7858e10925e2c2bd0ff52f0e3fe828d0fe52f060d98bbf83b608625dec79f0d752eee38e869497731dc44274bb7867e20b25dac79715f11f3638e87cc976700c41ed8ab591ae25dc497495f956a257a5d8c66110192ebe0e086df0cc21d1434b4b818a162e025a0c335168125964be8964975b0b841cf831292d30cd4163842291b700c445c88da916b235c45a89690bf12eae1c2835c9753202c38a4ba7900615a25d2c3ab108d2e8e07d837697431d640144b9f876a21125cec78f109d2e6e236869497331d643fe4b7b8eba2dea5cbc77b172b192c3514b938c961a9a5c8c64b0ef61a925c7c5ed10a52e363d8886a9717122c35d4b89852a00e25c3c6cf10512e1623986a2970717c43168b818a1a213a5bfc33910592df62fe859896f71d7c0144b0f90262c3a303c60710dd2de637388288d571e143554b7788d215ba5bac3f305220dd2475c97d11d52dce3768b3696e3051c1f94b6f90a614644284b6d85c20dc2476c97f11d92dae3988b1496d3137c2e84b678b02145c4274b658f02213a5b1c2c708552d861d5837096bf0c4434d4b5d88de00a25adc54f0ad12d661bf883a96af183c5aac4dd0ba52d4e231856e96a31d8c0144b4f8dae2d361a1882a9697204c2d48b49913220a25a3c5e910a52d1619c882a9687184c2ce4b41858e10b259fc37b06b52cf626f85d296770ebc4234b39876e00a259bc33d105d2cd63bd8850966718442ce4b318c961a02483c97b120d2cbe43d8840965b122c58e48af806222bc4694b2b8d9220a2594c5b910512c9e23d85810a321a8a457c8af11da0392592c339112e20aa591c48b0d812c8646a894392f6250a58fc47b0b012c762d0859a9637221c2d386070c892c6644a8828962f0b541c282f8962b192c33f4b1386322c461d983b100512c3e2d18598961b251c4be893496171a6434b85010eb600a2584c52b15f52c1e11d871a960b193438f86fc96071e7c01c4b01833a0c6257fc81110192bf632687270df52bee14c803895f3203c43e886a95ef19343824af589f6098c0144aed8cc62bb2579c4fb0ba12bc627d884095df0d942e64aed8cca003a575c0f900712ba61f58ae787d200e2572c66b10192b8e332880c95c3263c03689c4950b2a140034adf80ba159a56ec19d0d35186640b83eb0c3221ca56dc37115b3051c2e64ad7801e2b5607d85cc95a70f841b84ad188aa19f2567c371101221b2566c6171597185401c4ac9902a2b1e333880c953f001c0d58a9e958b0ebc54b4ac386ea2b061738abf85d2003a55ec7150e3609bc55dc4fb00512ae626b8028956f03ec0074ab592fe23d2559c8d315630084557c8af118d2ab614b803895571dcc35248a99152001a554c66d09be1c62553c66d154b19bc0074aa380ce01bc550c007153f00844548a9d92fa231254dc80f10ea21aa54cc8d112fa254254bc7550ea600a254ac4dd152718542e54a9185c20e7c1b84a8f8e622a361c788389517122c2ca4a8989022a1e26c844c950b00c4456897f11a52a0e469803095031114221871294ff06cc18b4a7d810a15d253dc1c10d3129ce5398a7094f30c8c4eb4a7394e6070453bc9d714eb0cb44d04a73863a0c4c538c9d7064626ea537c1150051) (q (ReplayFast.packedGroup 6 0x20b2706c80f10dd096e395825a9c1721044228e0987722a5a703c1591c0b22dc47b4e038baa380622b85649bff23cc0ac4dfd8c522e0c2ea8a9c9bf737ec1968323133d37ee4d28327137d37e64d08327137525ee1bd897a9bef08b438b4df58a3e14a42614df3801e11242cd4df184762e824ccca3f14c62664314862702a6053c6f7c5350a662a726f6c4a9095e1fda6f5c08707660c526f4c9a1066226126f3c9e30e4e277a6f2c13b02e1378e3b3802908de1a6a6f0c293052e066a6efc1e10d89377611d8d530e29376e6a987129bb3117c2bb4dd7806e14946eac71b12b608f26e9c6d10d75374629485250899373e0a280a89b9b14a42494c298ca630a26e5c9d51b9333844294dbb9b76371e5308727149d37164f28dc39882278a6e0ca6114ce29646dfc7730df536f60a080fc9b7729846db8a4e9b7332e4393867c9b6f193433e4d9d9b3a296c3938a489b6b14b43de8db38066186a6d8c66f1b5f0b8c4064dad8fb21f8c3894dab8cda20326d4c4690979369e0a280aa9b4b19a435d4da385c620340c783129b430c5418d82e3038d367e4d0832b130936763908731148d366e14780389b33277c6c589ba9b2f0b2c1348d9584ba1c526c9c44308c636326c0c00905ca36026c8cc6f106e1cc44e34d8f8d7a128c3624d8d8e26256c3b7494d831625326c5c1a9162d360603f8be9862e0c5413581c692ff16e44bec6d5105d25ee16a831f03520be24bbc66108ce25b626f844c92d71b84417495b8e26098c38d495982ae0cac201494d84be07124a4c1a7162924ce3348be892570a1c6c0402192660082003c933000d24064998900921724cc48548c39266230a018c96b006124864b5894c918325ac46048cb92ee232a45bc977116d22ce4bb88b2916325ec458491f92f6248247ec97b11f9239e4bd88e691c325ec47048bf92f622fa2acc97f0ab10b7e4bf82de923b25fc4a4490f92fe243a47dc97f11f5237e4bf88de91af25f446b48cf92fa233a486c97d1255240e4be890c91b325f4481465d92da19722acc95b0ab1235e4ac855885bf247c16f48cf923a0b7a018c8d90061232e46b80308043233c01048c99192008245bc8cb0041001e45b8006916722cc00348b19162001a583c66f160d316e02c8c5a9ab319846ac46ab8ca61aaa695c3471a552d363718b4c9a370d1c68d4b6185c22d825f8c66b17e12fce3358bf29b131b846294d2184be34826c3c339175933fe19a8cfe965b20645964cb589f232d26c2c6e3105d360e0d981bd047d360612e82cc9aff055c19083fe9afb009c1e44d7b802e03726bcc4dd0b9535de30785ca9aeb06240f44d7389ba1c4a6b8c52d0a3e1fea6b7c7f50a421ff26b6c3a5108935ae26e86670f521c4a6b4c4dd0a5d359e0ff84be9acb17a431f4d63802e037a5dec81917792e2e40c8b8a9ac31c2c2e84d5f903220326aec1bf0d2d351e0898426969f20445a748d3902a21b2463cd490f1600c4469897f118e351c397872d0041356e235869c9ab31d3c38984f90d29355e0a083709aab017c0594d538e921d2c0144d5184a2093c17c4d4f84660dba6a6c10f1075234646880309a97098c11f4607902e181a6a4c5dd072e20ea6a3c839106e0e5c1ca85db004135162f988529a8701a41cb82fa9a83043c17d48b5916a00c2466c02112d6233269fc7ff0cf934f639088389a771fd427f87fa9a7304ec2154d37902616c44164d358c96286a55acab5006122b64568006927725ac49d4d33855a2abe0108aaf12312ea65d4836e9a63008422c88c9127325ec49c4d2f80ba0bea49bc97f126d34b61d288429a571bb42e288309a531bb44154d278e3e287a691c771109a348a692c051022a023a691c58708e61afa690c18b0395347e00b80d69a3b064c0c8836e9a37005c2e280dc9a3317144174d178f4e21ca68ac5450c7d344e27d876a9a231e144274d0f89ae172a686c53915332a640184d0b84760dba684c4830b35341e170836e98a7204c6294d05902620ba681c4610d2934063908a1e99ff07045d64cfd8906165267dc61110e533be4098cee99f304d4089817099ef1f2c0ce829d042533d6374882a99e71b8c4154cf18e621f2a677c6ed18a533b6376882e99d7226c2a587fa99d311ac34a4ba186ee0dbc08b8abc8ecf1d6c5d047658eca009c3b34ce78062234448b493f92fa24fa672c67f0d0a193c22c4ce390a233861e889d699bf0094011876899bb21141f8c5cd0b9609bc08b8af100510fbe1f8803307dd326e2ee8c9b1075336e2fb885299b30a4c11f4cd78a12160266ac025004e0efa669c317062604740454cd193f20dfc5064ccf8dd230fa666c1b50d2d332e3d283e910d9332615e87a50ff5331e40985ad16f1331636d869c99870b544ea4cc1863e275a65fc5a30ae532f60a1859c9977002c0068c869973192c3268a50996f045c2e848d192fa234265ac44309c132ce08e8b7a996321cc43583e3114d25d64be8974995f00c404d88d712ee23a2656c2d505f132ae407887d105132a63938836994f0aac3e84ca591020fb2651c7a710d53286440882c993f1c442e94c9d8b42322264dc1090c51326603f8314992f0f2c2144c958e220dda649c05901f9324640c800b091e029c2ce4c8f8ee21c52646c3410845322e1e58400991320645454c7390ee1e746394c8785d6) (ReplayFast.packedGroup 6 0x3c6672286a49e2f197c5cd4f159d3e18a46ffc8d1020e37fa094ca1d0ef62882022c129008a0392749ce9313d53c4e0978125016d3bd60958ef49d273a4c4ee4f1185aa0e14637883909ea38e4786810506b93c362f188b712c13ba61c282d518de20e46a08ea189ea178c4b18e5f00413a4e7748e931d423c344d04eb785aa32b41ad885104ae3ada786c9d91e160c7419383251e1a214a787c19b0066079a786c5ed13ce3c14416881313b53c2e6a48f0a9dff352477f4f0b90a63bfe2f885f318de176c71c8ab11506214416a838504fe0d6a750cea1134135561e883d707b20b541c28eff18de352441c8cad05f6176c12b805f1aaa2ac445b8c05119a213c54188f1120625c4463878101ca1cfc1af81a304513bfe1c28c6f1a9220e465685db04ae381a750cee91d263bfc75089d9064a0c7467089850b7a383c69b8831102227842f6884f0ef61b9c4f2403d807a155c2c14e079562381c5414f098cc21a6a750ce931d423bfa783c1a505fd3c162d185bd1319381e2f88e9f1702176c703862c9d8f1bdc1144d5587ae0f6416a85f10bda18844658a8311e223a4558824d06be03947638d549e0711b434e4f0188da15da77fcc6f0bb635241eb83d905aa0e146568e391dea067c55888cd06be2a0c48985f10452231c4274ef187a20f5c1ec8ef09dfb11b42b74efb995a38e40cf8aa09df3155c02285829de338e45588a830be23bc277bc4670add3bd616a8e3905f622dc01f88f101c93bce69785729de323d45418b8102b218b2777c1250c513bb6466891304513bae4688c6f0bbe178471c8c049d9b26ac16a8385147e0c9c7378a3710720d6c428871d0dea087c3b88ecd0e2a28ea774ce931dcf3b7c4ee4b678bea2d9a772c5170b013b8e2fa8b9c9a6f34dc4ed4ee1864e0b541c28c6f1072397c6568e8705f613d40cf80670abe301446488b1100a23ac481865901ca08a41af4edf8bae31ba74fc5f11d3d3a4e74989ba9ccf21044228e6707e13b766f786269db720443624ed98c9a272a76bc9cd0ef6272276ac9cb0eea2732032c8d11506398476485670aca115c22a8c0500ca22b2769c6d1171511464688a831cc21144764856688a301ac0308c0508a222b2768c6510c9e22b2767c5ed1d193b3632f866114721e1451d4e939d2627a2765ce6117fe3b262a8855311593b1e022809c9d8b198434b4ec3832208f2760c8b318113ac671c8e87033e22cc75883d907ae21344764e939d2627aa75fc37b1afd3af62e28e969d77153c51a4ea1864e279a6fec5af0916166a476cea102b237f20f9c2d505fa01b40338e391d0e214442985f30be23ae475788d1150622ec4798917180a23b4730815901ca18bc1b085350302004c15881f29d7309e414181f49d6f09fc54e465d900a15a421b865c9167214c2f885f310a23a1c0cf82d5116606940cf81a905aa17547308c1d119a2a0c402878d0f2209fc32e843706b60bdc2b448b39d5a22cc2a88565086e2012459c8b3116223c446a80e504fe0d8275ac0e106b93ace4688a83180a398422b856a9d633a1c42788510be617c41eb8eaf91a223545418c051cc211444588ead8aa6019c2b344518aa211442b24ea191e623d44688e611d3f2e043134e9393423a8418f89d713423a5474988411d5a3a7a749c1a91d253ab638e8bdb0cfe193454b89e29d433a8474a4eab86ba3a9e07085cc9d4326847508ea710893aa62d68e129d4f0de46564ea183523a847388dc89d4b1dec5054ea39412394c36d877b141d3a864208e9f97b62f745ef8a971d3b29243ba8a469d3728343ba8a0e9d3319345174e978dc220a274ace71109d34de1a28d369d272f744ef4e918b5a1312150c7cb0f920a846f74e8f8cde08c438a4e8d8a9e160a745c37b1d1305441ff4e8785aa0e0c742c06f05f53a0e09d84288ab315644024e818dfa13a43824e7f91da243c114835f1cfb00fc0724e778cbe1d1473b4e7b8cc21d4434d4e798cbe39de36386969ceb1ccc29a87c89ce7193439486fc9c9f06a43258c590f22393a70dc64d0f1a386a738c5e907e1040616a83d106f60402737c1a9195939b622786849cd706a43424e6787722ce457885010ba2399c2bb4103807e040c457c27f115d040617d835d07fa35fc1ff803f02020a7c03988e111a90fc642283f1108139a62928cb499bb2114420826f19ba399408e802915e21744733c0511b7939962dc85729cc71e5435d4e618bb217545584e5f864e38e616a8e389cbb0bf43ff85610d0130760cf81a51839396e2398b969cb315442a988a89caf20b44eb8e55868a2612729ca090d92282a728c3d110a5393e3408a8309e62ac2726c741004225ca725c5a3102620a2724c157016d391e0ac862e9c8b074c0e88a849c870dec17d4e4191a224d271fc14b085138f634c869504da071271dc2ab07f938e61c081a505f107de0fc81f702f2076271bc2ab12b138d615587ce9c67251c6024e3186f22122717ca1f18822882716c2ab063e0ff2715c345106138a6072807311c223ba713c6531009389632f86c910221aea711c72518093886233844c9c3f1c945584e1d85421f3a70dc67f15061ca45584e1987b20f5c54e4e178d9e20aa709c8111c25096e0d3837d054a088412d48e5915a239404d4e0f8b7a383a70ac8e11191384e36a88289c230b544024e0f868a))) (q (q (ReplayFast.packedGroup 6 0x3b1a783cc6f10723ca41ae8737020a3c32031c06313b93bd62e2896a99832334489838505aa3302031c9a11e96018c77a4f058dc21a5a77fc32517f53bd663785d713b13a4e5b28e1899832c5c77a8f5a80c73d2c0318ce119823c2a73fc5550b01018e0318f4b1d2639fc44b8eff1e0a279463785f10be6176c2ee8851070a1e0c54188390e722ac2782c5ed1e0a3c1c6374f55854e1ce43e54f3f8e6e1f22783c5dd0be23c1c7934eff864a3bfc63785f10bb63cfc7934e7f80c63a4c73f8f549ddb1e0c7764f5d919a244a7adc35f033e08a2783c5db0ae601747838ab09eb31b844ef4f57902227827aace55112e2794427877b12fe278273fc0631e963a4c44b884f10a627946208781064a2c5c0cf8e39070a0b5417d83d707b2352473f8f269e9726840318e931e9627a2682c5b11a093d4e1a2897d902225f27a8c4731e9f153c2c04f4d8daa2e2a7a5c88d11123d127a4c94108f925f62e2897c9e8f10f423f4f4593ca275c7a1c3d11c593d062d68a8a92ff20444bf4f3f864a302c71c8ab09c5b0dec7164f3d9b7a174279dc0e11e7317a42e64f0785aa0e047834f358b723bf265fccbf1e6723b42e64ee98a461382766c1f30b95018e03189e69d6f1d1434a4d55915a3c9a031c0631aaa26ac75b8a191d9a0f641eb8ee09d6f156c1938ee89aab355419389a09aab018c6aa885316de17cc6a4838518de20e42ed8eb69e5b17640378c3c9e571b1c32f87570d2d381631486270246056429a8e049e2b0f4475f406380c62772479c66f1019018e4f3806313d119760a0805a8ab323b42e8406380c626820f9c1410ba1018e0f980631d260c9c47985591d26018c32e4ef182b23b7646588f6983f18b4276862891e719741938e5f109e214c3e08c410f021dec4528c0b07ae0f6416a8f271bde2ac431384f109ea1f4473588f30b4215cc77e805d148a0bf459681f1012602d2479cc0b1e4e2ac41eb83d91bde189c27884f51cd6138c16a8b391dba307c02e88f2983f0bf40cf81f1183e02d276eca2f133228aa60fc095115a1554402843d0b0123ce2bb844f07ae0f646f78f270c4e2ac427a846d1cd6277a476c11500a202222acce5f109e1e0442983d107ae0f642ac465d9dba214a2acc65d11963b0447b88ec80c7279c4f48063065217b42f481f305aa0d4c2ac89a90b4223ca2acc06303e63a4c72f8c1f10a20ca460585e905aa1734070836106ba0de41bd8559108d38be078800e8ab309fc2f685f10be6156c71787751506243c1148001000a06142ac4e2f8be217cc7174c1f9cbe3a4c1948c0b0bd20b541a988f3109a0f442f685f10b4228147938891156228c427185351672307c3e44eb193ae22444f248f38ade15cc2e685cb00ba045402880fd088613e417d803506f21384080ca97108d018e0f989e900c63a4c4d083271d82397c2f485cd01c2187c2f885f30ab60b540808eb110a20d741b0837904fe211c54188df121e23cc4f28775045200040cf807305f93ac67588edd93ca22446704ec185aa3b02031ce9313d217a42e685cb01c226841938e5f0be217cc2ad82d50202018c428835d06c20de41c1827f108e232c47b8f2b1c5f2794479c8910eae1d1c5048a0d0352386a031c5f10be60f5c4268f27119623dc4eb890f098e0b5444889e51e560e0c65682fb06be067c02e8063045215dc45684f90cb21bec59c8c1e83e707cc4ee48b38d962e2a457c2d505f60d741ad8067025a22ba32ec85307ae0f644278781119623dc1e882d511da3c541c182fa83e73a4c47981f31342214c1e883d707b2213c45983250cba28945118a031cbe22445108e2f0f02302c5418ab109c613d42788b39133239ac50d49998e9a211a32ec32510a60f441eb83d9109e17642ea865d14d228444488a630f02266232ec06d064a214c1eb83d9109e0b5472f82fd0352067c79988cd173a1e2c60e865c9167214c1e883d707b2213c16a88b3144a288c5018327112228843c088cb11ee397c4768ec187063502476c1591bde18b2459c5d913ce214c1e883d707b2397c47641f39342187c2f885f30bd20b540f98325116628945118e5f0202173450180e1181622445108eb110a20d8459a87710eea1e0c10f8a1d143e2a0c333890f15621c5411484f10e9a067c0c2868114353ac64268f270f92391e27a8ab091670c942f885f3116629a472388511d7e28444488a630f0626664cc8a829c8f0c942f88f27133338e473041f393b2279c2f88e5f1cc23c9c0f948f39d2623cc4f389a113b2266475848f3934223cc4ec89e7116717c42f98f3307ae22ca479c9d913ce3cb447981f3864e3b040f948f3864e17c42f983d707a233844f4889111a23bc44f288f30a6a391a4ccc85307a20f5c1ec8325133228945118a031cbe22445108c0b1db92666192885307a20f5c1ec8f3514d228444488e39015a266279bc19f05f93cd674f8f3298170b541c18c0a916701b419282d511660bf2799c06d064a0b5472f82fd033e1142798c1cf0d513cbe10f87149d63214c1e883d707b2397c79688ec83e70c9c75881f29e5b0c9c7434f2b9bde391a794c387107209341ad4e1d8f063872793c3d907ae2a0a792c73d12913c761e88f1c9d273a4c4dd4f2380fa047a790c85307ae0f6441d88370c4e3a7c1c384ef15393c7e2dd8efc9e3b0dfc78dc15707fd) (ReplayFast.packedGroup 6 0x1eb430a8872824b04940938852a15721cc3ec886ea1530b6440250a782662eca852c1650c7d428614090a0a147060c0bc82f8922b24540eb50a184ea0ff284fc62f0a1614e23e3c7c7080542761d58318a13722545c3509987d20dba84bc38b05f2425612783fca127019c02650918f2e229a847c5d717f9423647e81aea1171454351508984721c6a843c29907e5421611c83e906ed420e1c783fc9d0b0e3474250818eea214283fc8b712c2179283ec6d7105d40ce8198852a0f722b47de5079871e2fea83bc6e9069141d644b86e7106141ce3ba8b04a0e3078c35e506f83c61b12836c78b11a141ae39d8e6b20d313c441b5067872a3dca832c39b124f22dc4934bc791222f1a831c5df106d144e28990618866132282fc40b0c813bbe2f78eeea0bb22dc4938398a0b7185c2e5505987c60e941b75057873e0dba82ac28d05953a2e1e78e8aa0a70f646a2505186522fea827c7810bea215a826c4eb09da3112825d04907fe042c0838c3ca09304440868c3ca08f16bc2cc50458f0217c4427504385760a6a820c16d0b82190281fc60110dd40f64498844a0770e1441c503980ce0bea81bc1ab07160be281ac2390e2940ce5b788b4a05f40bc41b50318f2a3b4a817c8050cea1592816c1a9186d40ae0b6842aa05306a433f5027828e05041b9502590a62dbc457502391322dfa810c64f0ca222a280fc2ab03e940763bd87caa0370f8c440886ea0333ab40d581a3202f01bc80ac45708aa2a82809c7a91ba9404629285d0a01f04fc1f6500d8bda372a805c73d072220f2804c1ab186d401e3a8874f005140160428314a0070094011876ca0030de418c4fff8dce13127fec47908f62a127fdc3bb077a00a27fcccdd108a3fde42083ad075e14040144ff581e617427f9c54b09853fc622084929fdf152c3234fed90120dc41bb826107913fae1b8826106ed3fa609a863e9fcf09ec0c082269fcb2db41ba82911a953f8e0e086969fc319247efcfab0cf93f76173800e9fb713b47864fd9907220dc1c9839109da3e3a7ebc67f1fab200417c4fd3827605ba7e8c4e508b13f3e08e8028953f068c54f4e638cce398a7e6c3950e7a20e27e5c65105ae20127e3c64b0ef61a8c3bd884f0a2a21447e381330c961cc43e488d111b625444a2867d0a2a10c4275847d0bda14da7e4cab11f793f1e1408b909f8b0cdc5d64fc3827a029a7e0c6691f7f19ac0074fbd8a2a3eee0998a829f73017c16c82fa9f6f1b9400b84c09557194c5554fa78d1e1a442814dd590163752770c4691eb53a867d38eeb13ce0f5c1ec8ee118de0e1441c83271d8218747504fb58b8216cc4c54e6f864e39ba7d9c7950d793ec62aa88ac9f5f0afc01c4fa79cae3e9c4f44fad96f621027d5c44f0add3e9e5ef8ce09f4711bc63a4c238eae308a7cfc2c508513d0e16287f89e2317f41f84f07856207d2763c88f1089395e08189a09a6f0d6c37ac17b049208a20bfc17f035d040e0818eeb0dea395c4f28f431d8e0c7c1928f0718de3dd42ef85e1156234dc2fb85f51f3d34de69b89d69e0f18741c282d51e0d3b1e763861d1e213d0e2df8f429f4301b405a4f439cae27947d08f429a6f261444c8d369f430e1441c87310bd20e1441c8fa70e4217d467088991f422264320816513b6277c4f1881316fa19845fb880c9e87395c7d18325130a17a47a14fa393ca0e1430e8c6f10723dd439b8ec11e193d0e7d18ce09caf16fc72b88529d2718747864e5793ca0e1441c87311d263d0c6338f57064a0c7472b882f1132394a749c38510721cdc6378f751d823a4a7d4c03112253bb613382ca8deb040c37a8eea9d8f0e1416a835d1f2a2dbc7634cc18e621f2237ac6f513ce0e1416a832718de20e47ba82f91f2a3b0439b8721033e33041ad8eed10a133067608cc08deb0e1416a861d14c60c9c7378e5f18de20e476084f5119a25c439f8fa906b61bd44284fa998de0e1441c83271d820f641eb8ee11d413e9e6378f750bc2177c70c4103820626827cdc32117f53d162a789a68207040c7758f451f363e9c5328f4314253e9e2df888b0bd20d4c3208841108a046c7d2c26f077d3e6e7cd89e89f4722647d0c16d0c813e7e5418f271f013e6e2df88990bd22104422863d09fe2ce2595c81116553d167a281031dd627a47cd8dc49f3b06a463b4f9b9132382a7ccc71f13c53e5e4278c410ef62942081c10313413e4e4a885369ce318243028038825b01742b44103820604b44f48e711f253e561eb8f8096a31d845a84f939c1637127c8c5fd0c813e3e29b8f8d8042255a7c3c4570e6639aa459c65f116504b67758f8702073e3c6e4810319c23e32081cf8f05aa283c1e8837b05f60d741ad8b6f10a204b40814f8f864e0c7c5084f8d93ae0dec71d4f8b941632745024f898b663bf2545c5a715153e1e44989e89f0b1a8c3ff85809f072044367882e9f031e0c4284f7f9eea3dec6028f7d8bb61cdc41b4f7b8bba3de61c4883a9eef24e44644f75870e3dce39c88389ee30e1c41c4f6f8e5e20e2195c32b1edb055c2004f6b8e6a1f2a7b4c65703a21a92775ceeb13753c5e3658f169ecf22fc4644f658c4e049c3174f638a6a13cc3e44f6182aa043c3144f339e6615da7afc46d1eb716842b74f4b8c962962785c64f12721162775c06313d53b7676e815a9d8f04b47754185830a)) (q (ReplayFast.packedGroup 6 0x48a6437922910d542fe50e89c91472282c85f8992a227273488989c8a487172c920c51b09ee153291fc3c30b9548f60518598a47701b419090c2a47304741e452378f5a21aa91ac7af10d948ce14c87b8a463124c917c4c1098613f4238522d87ca00e2915c28b043548a60a18b08a2db113c2605167802e087283cc017043540264eb9079130924361c7890c9d430bb4750410383d6040a72bc3f7201937ce4258e5680c70bb403144cd8cda13326dcc6f11b711ede39590088d87201c6f946bf8d861afa3dac7b5006e1eda486c39712193a860f58ea08207212c0814e5785da395a031c84b00c51336266916c9b2711146c951638c9a459a83cc32120f13e8e3ac8fa29baf14b46eb4c2f8ca630ba898c7a1226137f640c8dfc9bbf19ac6ef50fd8cde458a85ec80f21793f463d390fc886710cc7e84185849a0612710c6631c413b0e1478ec2a203062c8804fc380aa3f0a913c44f09754896260851d0989488e18f8d8a97972f2c01c52218bae20ea90fca2514da3b3c519521d85ce2032559c1511565486e4468840a4330be418082d900e5485e02f82fca42b32d42e552138e5a2a72908c5ed1881483e0048088a41b002c07e520b8b5e1312904c6db1649481e5588fbaa40b119c2bb52038be22e72900c1c1066a0c4a8ffc815101947f60f191fb832620328fcc18903c547de44b8e2aa3eb203c4408e0e924f062c0e3439d924e0e725c2cb85097911de23b86a2a3e737bc3e851f18b7615ca8f7c23b0e2947b60428318a3d7002404751e9867616ec0428d62a3cf0ffc2018277055d47963cb888507c621b28f1c87b173d478632881790cfd477e38f87ca979320543ce8bc8a3bb0e9442351db8f22214414091c6a3b3193438f91d7833a19fa49dc93b12354756325867ca3a7383c5bf8088a3a3002c0444d3f9a7e15928e7c5ed1e9d473612982590805472e27a84ef0c5d472612882aea38f192c35250bf864242fa8e2c7270c9a305c8e1c67f06f2067418951c18312071a8dfc735180946f63a38846a3771dd462451b9843a086c0c481caa36f1d1c42051b580a620328d9c10b07fd46c6170880c9b27119c6c951af90a646b60978582a3571dc48d4c3cb10a1469e1c991a58bc220ea888c2a32221468e89083fe9ee70e447b951a180da0c028cfc0970bee160a772c5191dc946760dd8318a3370dfc41c519981160c628cbc50b0a321f228cac4df0b95318663083fc97f70aac20147c78f8e18b25d3c32917f601b45d344498892124a8c9c25307f943b64648c051162251c87647c58e3a1f14423837907f9464607d8374a31f1c9c33f518d870a0bea8c5c0d1012135361cb8d4d060146262eb88369f1b3e3429c518786f20c028c2c5d717f1460e2228470a30303ec2e8517f83d2085a79bc2d71e6d45f61a080dca2f7113c34a5179889e2eec41b46c3900e1b0a8bbc0dd01be013c0555175810a15ca8b9c68110020bf28b8c4c31fe213128b7c0311212075a8b6c74f08ca1c4c295844ca2d70dfc4ea5169858e1fd288ec6cd2239341e1d58d06a1a3205486851678e3e1bea8b2c00b0115458e11d8718a2b70c5c189811d22b54586170831322bf0e9c1d48028a2bb0b8c332831706261a5c34c811d0a02456e1378028a2b317b442785810a2e11fa8abc23906de0a6438a5155828e00e27c0c2771f01454e36b8b36a2a320dc41d8737071230128a7c33d067e00628a6c019097d452e19c8e55180226ea8a4c29907ea00d43dd51478cca1a6a8a2c6610cce277c7e389e0a287184c8a0c0f70b9944fe2d1856ea27b1eac3d789e122773f1c4f5513985c2401289bc84510820ebc5bd5135952e0ef442251338a9616cc31e51318da644be0ef86bca25b225c896842702be00a2896c897058a1092486c385072a0f6c4868c04a2570f9c437512990f61ecc1f2886ca24f18841ff512585c6448e172800ea24321445b7812504f22a0a88fc2e50cce2024171800f05c2375427d8443088e1aec36281e318fa4476369876ea237152c44d8646a23312140074973804225cc39f5011a022173287ac5350baa43d288bc1550bb218a288ac11d0111444e3b989caa2230aa454e510f886239fa765c06d02ae436c55a80b91d9622f400a5019a03230f2886c805106e352421a85db0bae34c2885c5bb011144262dd80d8a20f099c1665105865e3c6a881c11701f9440612f823ca1ff04642144fbb8a163eea87ec667102a1b1287dc31506320cf40e350f990321b1287bc5f707aa215a87ac5ed0c4d43ce43c8840a1e30e3c41e4a9f88ae115454f50ef850241ea876cb2708f243ae265843ea1cb192c86f81a121c64392874c54b0da212fa873c5850a2a160a0d0cb1512920682872ce45150607d41298ab0a1c7074c75c86a4a1c3224c70550df834e06860d08aa0a1bb153c2b481a921b6115417e830110020b64824867f1162096446450db83460b5c17e50d98dce433286bc5bf1c2543563748830a1a7199c3d59034a1a31e9c43650cf90ee21b2866c5bf10512ad61c581ab06010f7655a83dca1970e5c0348300a193109c21187ef1139431e3c28850a18b150c3f950c382ae02ca85fc5d7217d43061518deea17f41e44018bfea17b16d443f882ca1770f5454e50b990ee21ba85bc881105542d62eb8c44a167223441550b18b9642be2968712a15b) (ReplayFast.packedGroup 6 0x4ee417393d1031e4f4a9e8d3c705ce4f440ca93d3903620329e8cd9d05ce066c32493b50cfa31149e6c5d7146d4f1618983190676022a9dbc6d9279a06740e68ba527a24edc9e893c71b3a4f143ff854f0cfe28aa9e2c5650bae4f129e8ca5b14924f3e3268680a79b19ac17393cb83364f26359880ca78f286c50f8c1314414f1651b8c1314754ed65158a31182628ba571c2e70c2a4f149da880f15c618549e293b5101e0f8c173901106d60d8c07985cb101a133c293818f10d61bb499b53c5a782133c98653c18b9e0d8c42353b5a76a1a44332861505ce00dc9e08b8d0dca079c0cd836b0b994f0e27c85caa7831994173885d10194ed69da836320214ed630a93b5171a1bbc91f861505ce4044234836b01e6172c0148527036221ac13888070406066a9dfc9bb277236749deca8d106e280c9ddc5d7140d2e3640a8b8ca76b18542e5885d07c6229c173844f09ba0f0c2d9880d276a4ee653293b794be304c52653b59b3a3f844ef4cf18ee633c29d9c4cf05ce17341b5836301e6211c44f881f0dc21bb4406818f266d4ec61d78028a75f20642cd53ad8c2600e26edc02909ae376a9d5c2e10e2a1d246a99299a2be4a629d4c13d00aa02aa9d3c025004e0f1a9d2c6dd17354e8e0e0833506354e860e987890d493c1e0e88f06a73f13f4323539d8e6219fa9cdc2c70da6086a84ec2e121394e668089397996a17429cad12506314e4e6978576a7232114420874d16a2045c08e938fa022174465a8576a71b117425f84f708994ce60148b1126714e2e0d99262979f152c5e7538985ba20129c3d12510194e164058316a7071244247803922863f046d7800ea70316948ba537f837a0c6a9bec0a300714dee32f86cd0d7938ee1968e3aa69b122c9a65379852a078a9bbc3c3097d4c3e32f930ea19f1e948675375870a34f294bc5a1252d4dce0d188a8a6e318cc2b7536f8576084a9b6cebf13254dae26f8712a6d3123c0075367871e0ffa9b2c94311914d8e59c88489d8f21049918ec695f714b40a38afaa6c31eac3d48038a6bf1fec3f9826905914d7647e88c8a6b71e744428870a6b3137c95d5357892200e29aac3b302e14d4e00c84c2859b086c10c826505994d46014846f0add4d3e13282caa69b1b6435f534b8b6e15ca9a4c317062a2fa47d38b10a68f180c9555345857a1fda9a1c193031a085a9a0c28905954cfe38b8713033208f2836c78d20d94cf61f3886ca677153c2c2533981020c521fcc5ed0bae20ec1fc8b8ea66f00dc01484dd22420b3c3b28270a2431fbc3f18270a10717342e580f31571391e1c7908307fe2a345fe82532242042c72353358b8a2eda999c897198d4cc640985a30b29353e1d68d4ea65f261419789d69fa7191c7e9863ca65b16e43738caaa167204436a90b2a65706d434c532994621dec516432b85560caa993c1b306254c96422884126471d747fd5321803212f298fc23700714c760a3860b24594c6e3d9886ca633194c708531796a2211a98ac7ed0c814c4e1d183a100514c4647b815aa61f1b2c5e5530d908e4c2e1d783ad00514c264228841075e2d42983c877226d4c161898c5d06314c0e4479136a60326a41968a04a5ff21445b78978a32709648c9509584aa425297ec22f06dd4bee436886f05264be62968038a5ef0dac95952f58f321e6c01c52f3954e1c4c38c82930f3200e2978c07923e14bbe12c905ca5db06ac58a825905f14bae368879f25d3122435f4dc99b9227aa973c1b3001d463e326918ea5cb09ac0e552e386423ee2970c26d06314b7e30b8038a5bb14042bb52db83823f8c34c850122b54b662c78dcea5af225466348df84de09b418d415981020cdc6d041078a9e159c314803d020e02bc0ac807111be23d296ac5ed0a9e175c6168d490c522ffc74f8853024a0a1477852d38c4e3d847c652d18daa12fc25d85c500314b3e54b8714a59b16542ce85af014d4b2e01492c989a6172a963c5270b954b1602780a69aaf051c6ab52c39012202c3608da525830a5c0f152bf80160024238802703954af62d98572a5771c64389829304793dae1548f6aa56b1c4c95a8716a573201c4328712a56f1e5c6ed871710da4ad633792b3852208f289ad13510814ac64468e0aa55f09b4014507d902241f2650c80f194143561a1889721a9197640581450cb94ab600684db047d4aae26b92a9805203b42e652a790221b5c35e4b238db22c8a952c7b310e54a8e2d38640a48b04f492252a18c821fa431f529f828e4a4a94ec6c70d794a6e36586bca53303cc1ba5297890e165294ac785139541e63759078a52704fc2e65291828e4952947c5330f914a360d681d711b223e2945c6530df54a261c991b310794a1e0b686449ebb3d747f35285897612fc941c0170b8d4a063d1886aa4ff1bac3fe527d8c9a201293dc3e7245949e6052800ea4ef1fec2988626a4eb083c00c5273868e358a938c09f001d49be77589bca4db3f1c4e6526b84ba0b22934c63902d6354c3fc52678a9e18444e1526598f626f2931c1dd043149862d48594a4bf175c654525d807622a292dc5291711410e0c4904303994966135836ea4af30144818226a4ab17fc01c52538a9616fc31e52518bae31aa927c9f50352268a6cccd991341493618f89a0a497050c1f65249888e124a923c9fb0e6227d2922c05501f9)))) (q (q (q (ReplayFast.packedGroup 6 0x4a7c01c83e9289f32d4a2085ca9e7b1acc94f8f3d007150864eb89e328422682a26c2ab1411512e0b58028a88b3674a228a4ca88720e44fa8385138d3cf679e94258cde50d279ec0331e7a0024a1293989e7b1acc79e94430cca1a44574944b007203e40a385cf196a08ec38a86cb0dba1ef2a25c2e7052a512611a819aa88f0fac01c54439e7a1acc1e194430b95511652f871f14c9510e0a3803907d251062f4943f879650daa19d3e3285b1a044ef4f3d801a0024a16868908e20f0c0128f3d0b9550b635984b3095e113ca1986910d961b94370942d196a50d401c8147286a50f69498038a877214c42893e90ef64faaa1cc9fd13de41444c3543585320a4438a542d879650b42e585e9028e2bec01c8b890e260a440cd82d305c6174407081170226211ca1a943790a627aaa1ac14707960f943008611069645dc4f489bb15c22eaca035433801a11c41e18025285933c64dc8a6d149e29645308a1514ce0aac678543191361fe29ffd3e30d024ffc527542da85a50be0a3813f0b9d50b600480fd0ba13db603189ff134627d47b689f8a857509c7758a0113ea27dc7e389faa853045407e54279dd627fa571c1b303351ace57186b3006a0024808942581fa0454a08c4af0ae5502e16a8baaa3f720548fd86c495c71acc01b8035089e2b8c33286912816148c26e85270a36149425784b30d961b941fa8c81282218f444383eca84726bc4fb8a0b1c5a2722a10c2ab0ee6507e39087caa823504459783eca83b036c06e8119011d506e32986a4a83327ec50789cd147a3afc4cb541180120fb405581e713d25044169880905c617344358d25081a036c570941793b250562a789daa81f28842a78a3095c32014a09940f15c215a2a09ca1f0ca62872a08c0090336090401180fd0b99503e2eb8564a81b28844e68b5b132d502e3598037006a2a4c1fa54099672211aa03c9f10a9e27baa02c4af09321652a01c24127952b8e3598037006a003400484710786009407e8ae307e9500633e8837279b4f3450d53f9908e101c4204ae38c2a173a359c03705ce1acc808836b15c6199434886df0d8e4f2a571c6b30dce2b8a621c6811b72272c0d489b095c72b8c8088363108e310c29290fd089e1acc9fc94010bd24cde1e588528813103420487f8a52f0cdc8024c438d662b8c8088363108e4fe4079836b0796113c2e584cf0a461374293851b005212bc36886eb188618f444d9337033a06dc9f193ff1b8d3db63939028988700a442382e7089e4a5c42382e7079615cc7b682c51036310c1384f6d91421fe414e826528023db4a018dfb280a297c8638a56a80b21449fe8db9141a391c4e54f6d810a458418e8f6ca80729748638a549edb3db486393eb10a53db65068a3b1eda2652a00cdbb14d94a5e9f18037006a00241e592970b2e15cc40380a703ce02140cd8dc7033a4ffe9f188510d024ff6523878514894fe680880f3006a185454984cf0a46146c25784b30dd632049fc93fb910618f29fcc02907c605cc2b98c5d22ee23b40db916095c71acc37386b30dba1acc00684710786009436886eb15c54fce9f989d2a7ef00dc9e54dc79b8e29b2571d0fd0ba2172c1b185e90c1e185457153f58d0229329f9c9b9149e06a43404ae385ce00241e5884727e6206c6218ae2a7e74f8c4f488531b8d4fb616488a10ff14b561fc92d49b8f26e45278dc72052274a571c037006a0c640458fc507e51ace17380370d6640441b593dd15c6199434890418dc64f2a571c2e70d664f7457190410bd2149487e93f0a7cb0cf499353d5867a0c4a820c2e70d664f549ee901106c6211c079836b15c600dc01a80090b96133c29184dd00524cc425784b30dda15cc9f2818f036e2034044881f07e641049f693f193ca3e5c4f553eda7d24fb49f7ca6d146617b452053ed93d64fac7e393d1a7a228aa9f5ca390bda28b29f4ca67146217b451e53e5806e00d413882cf0812103c6c3917701114f763358afea7ab1acc37086b315c6003422784710786009c27e84990daa1bb49ee93d4a7c732e4523865314894f762ff860f0bd243f41e585d106d60d8c9ee81cd174a4f8c4f453dd8bd200dc9ee8649108e4f94608ca6514be304452653e587964f8e42993b2a7c319f44ef53dd85ce4f2e0f3819aa7674f8451a46b3a7661a443328ae305ce4f2c307852527a61994173880d0ba21acc1b5819aa7974ecc3328ae327961b2c9ee53e1948642d451353dd85ce4f4a9ead0fd0f6a14ba9e5c6910cca0b9c01b880d0b9a20641b593b783361b940f353b395c640449f085c90a3612bc9db863d0c7e10449d953b795c64edc808836b06c64f842e484cf01e600a425793e509ba211c17383cb089e4f2c37781b104e2080c0cd93b927aa36749f18dbb1fc24f449da53d594ce28c451e85ed27b94f2e36c93cb27aa299452f8a4d13a23e744db53d59b3a19ac1e593df27d2066c0ce93d527694fa633593c8a7cf296c4d98a49205a27329f2c037006a327437783f303620b0413853e1a0220d8c4238ae3089e43f42e593e127714f8e7cb8dbaa7c317a41e593df90a636ea9e5c66b036e4f2a9eec85314cd4ede571800d089e11c41e18027276d4f6e4238841074a22929ecc5d713b94f5e52f8c7714994f566dd868527a317b451b53b7a1fa172c2e8860f0bfe0dac1b193b7108e) (ReplayFast.packedGroup 6 0x27d44e382d5296e0d7aa84d5051b72541e50d8a2b279a3112a82ccd1143e488451d5503a96220ec6548cd0aa0354043bd877514a15406529878514b553fe33e8a47149236fc52254ed85c253b2a7dc291051609c297cd40d14612a0622284430e3250d4540836b0ba6051c97c53c7a9f64f1aa7ecc13143d53ee62293b4a9f320642ca54f787d22b2a638ca4f14ce31c453654f5945e17b451d54f3903253c6560880c9d333a6451554ef9f86165aa76c2e7039153ae30a87ad1ad132063088c80a7e70b849f954e9a86a08cc38a871909ba1ef2a73d0fd001d53960a18038a9c7278ca70c78513c1537e41b94dd93c61c844f254db97f2283aa6cc7731891535e117800ea913522451a54d5903652eaa69c88d17b93bfe4dc89d31dfe2672a67cb5914095206a679481106d534630894c7224a533ca5054c9943e532451354cf98de53364e68bf91395532e19b8312a993431c50e54a7806a529a9d1cb112745531e4f794070ac953160cd800ea98727bc5138df31381530643d8bdca50f221c9434d018012066c05582d305c60364570940f282a3402a5fd4670d0152f677589d498ff31fc00754bb98fe52e66d8800ea96f0e141bf89bea96b016c00754b38c9631c26cfcdfb1b3e2842a58c9f516b22822a57cb11062952b632486c527c552ae65a85d2a94f00dc1fa54a1944a460e6228a32a28b2b5c359d471001d0d8e1b191450d1250d48c186b32956051ca38947ca7e7457c18c5145a94e4a7c8c194ab228a51c4359946ca28b52ac2f494a7253e460c1b186b30796113c01b829907be0fa41489435294252943248807101603ec26b8375095e126425592f122be15cc962807d163a00a430d83ad1fa64fcc37389e913d645144f253f3913e1bac42993f2a9571acc1b1918329532b54a1f54a7a3060d8c1e185cb15f6529638b836b0ba1528614c8a81001d460e1b191830d1250d435994a1028e375c01c54a186c6460c3449435292b4a4ca47cd79007150fe8ca800ea307460c94f83f506c64a7c8c192b5952a00e28eed1dd0b99460e359836323064a7c2278299286a101c540864909ae003c25785731b8e17342f492b5287d516e44c945aa91b27f45358e5114214fe642993c19402274c16a82faa56b0a2c14883e510c22104a12948ea3070f0ca1784070072172c6eb852d2306009c95a4407853237dc95a43638d66101c348947b27f252341b18841108e0eb41d783a5005213e49e0886107e50d8e359840727f20d8c23393df956e4e621b1c6b3080e1a449fc948d28f60f2c9ef94a1294617a4a38946b001e00e423285d10bfe0dac1b180f3005209c416288532929528e56a946b0b9552869ef949fa8f60fcaa46c03705220a2c65a91810ba2003c1b180f308ca5232a38c0390a4a46029ffd3b314d94f7e1f48acd07d251ec56a946b27bd4fe6a3893f927fd317e1728c5ea93b525c4f55487a81e153ca43549b93ba27a4a4cc83b0bae287c69e8a20a92f26ec6f989d4a89f16742ca85b11f854ffe9ff947b07ea00dca27549594da29845138a67230a290a76aced513a5417e206905ea92727dc3bd89faa92327f45358df3139d4ffea3884070d6611b41f2947b0d221a241e5844f27fe202440b886710ba172c2e68cb509f2146c0708dc7095e18f44f48b1313ba276c85a89ef1382330c5d553ffa8f62b2c9ff5471a8e20fbaa47c07f00fa0f04a46c2710051522e4ff8a6d1be62742a44c9f11be6270aa43c721145d521675f899aa90701ec02d548193f21c844fd547f94c21c845335471a8e2219c20386890c2a32d4359880d0ba20164a3ec461001d51ee01a8cb5285d51e616a837b06b951de7758a00a8eb0dec8285473941a431c50554718b9a172c09f8cb528df00dc1f653ff901a17342e5805928d5101e20393ff0d664e6407d946d88be003aa35c443001d51a60638572a8cf493c4de5295a52a2722a32c07f001d518e9cc8dc70ae5518652f878514ad517e19d8314a7ff101c9cc813f23bb371ca0844098fde1bac44281c9078209c2203c3c3285e101c9ff84092782210443091dd111a0fca8eec407078610249ff945f23ba4f044208861285e4954452545f880e0f0c20493c1108221849ff942f11220fcaa16ca4f14c219349f9506f8dae20448374409a7fe517c1e183cb089e10242e553ff880e0f0c35983cb07d20a4414585d10b9603ec1b180f327fe003a53cca7913cd4ffe227845d005209c40ce93ff0bd250b29ffc6d127fd517640f880c880f101ca2e545f878650bc9ef545d878650bc1fa83c327bf2a4c01c44098bd24f7a203c40727f21022a2dc4050c8d10261e185cb080e10241f75459a206211aa16c8531ed94efe08b92449edb293c5308c1314cd10264308840880f0f0c35985d10b96101c20494409b8f0144a144409852a0a641f2860110ce113c20493e32801102624c844f0d8a1b6440586692306003c0138f3d00a2071c18c93be880f00cc25984af05160a6401b84ab09321fe443086d10dd64f8ca2c943108121044203861b28ae166c404942d1b8e3bac7b689bca8af0154a2b8fc2a8b321841f75457a852037aa00cc111b3a5002a2acd9d1071514e2cd861aa85b4f8c22784ab08120c4ca12c19d28593cf6012802707891ace359929f0072509479e53dfa7be214c5365451836e09c279ecf3d0d66)) (q (ReplayFast.packedGroup 6 0x17a4452901110be55444f3800f25e2559aac6c44f08e20f0c01285cb0ba254b492285e92ae2211c597837902e603644f39567a65e27944ee89e113be275c4c291d52acb055c3e34d9bab120d8c6b5956523ba12bc24c95671b36186aac5c35117d153f6a7e8a1aab131024ac3c44f13be278c60989e4ab07180cab1550b8bae28e2638c335062d080e1018c710c06173425784ab1fd131c620482031e96542cac185e9089e31c2a18ca1b28622892ac2c71305261c62ac1d5270406542c2ff9565095e11a4aa0c0390cce1eacaa88715045a55042b9550b8b9647741e14fe1865226127a5c6010b96173425784ab078618fc09a91dc84071024227950b0db2080c2f48fe118e33d2c638958193c255fe3bd89e49e97213c638ca4f1e9631c2abec22d2af6003aab8c4710786009401385d11d9a49146de80092576201c2cd8db50c3653ae38b803704794afeab680389fc31024a93950b095e126425594eb1902080c30b836309664afc23485732ae23f84014557b83b6066a7f0c0392ada27944ef89e90e623f82ab8c07d00721ebc9fad551001d4afe30b844f08e20f0c01280270ba254b40708dbd192600e400487af25761c5c3248807043e3b0c97d8287114e4fd495f953304260d04ab89579946628944e88b5b133555c6ab893cd0cfa491c41a835ea7eb0cd418a831706f2067434093f5279a20ea101c4092a4e542c36c8203247e11a42579572aaef06c40cd5109a212036c1a08172aaeb00cc3de9544aae7172c26e857323ba54d401987bcaae355bc6c88c6b13e955be4fd8c6f139955b63d7822d0e2955ae01c80f7001d55a65258a6914aa52cc531517d8e6240ea101d5270b9a172ca8586d9081212bc91f846909660d8c2b991dd2a6a29bc02887710e1e1c3400781b122fa20240cd81cf040609c41bc9569149a471c52b55699072277c8e3873114a545f609e8135297621bc476917d114d366e6cd8d17902a345aa85d52708121bbc25784992aca11a41b1844f2ad6366cab486670ae652ec03f80870d5e542a6cdc6671ad6434430b885f1fa2366c38a556baa4e173420486ef095e5594234844f0ae654d4028800f0d5e1e9c6d89569a9163bac92389f528ce1a12ab3c6671ad62064a7c861300724d8438a86c5045a3b0aab2c6671ad611c41e180270e323b3498f92baaac7173c31f813501f955864fc903b1395510ea2293b90cfa510aaafc7b303be1b12aaec8730fde172aaadc1bd062555662fe8594aaab277caa3cfc713c954f67e38a0eaa730aec2125511a0762712a29c5fd103550c65108fc714394cfea9795108fdf149c65a44098dd61fbc24c84af081230c48db88470fb2223c99f84691ff652f299fc4710786009401385cb0ba23b34389933f1b7a0154403803728a51f6e4ed85ed13b91026a9c84090fde113ca188ecd09ae0f0c37584af0da254f43ed870f2aae551caaa8572aaaf059488d5555810e01fc588802928a2003aa9ec7ef28623b3436884af09ae1bac1e184092a79550e1c289baa8970e141af54318fde4bd43f784ab093212bca9c8409286211a48ee85732a5a1374aa895430e2a201caa9861b1136446c7a1944aaaa7166c027c04f001d550e2b9952d09ba550caa8c66f263e1c52a18c4710786009401385cb0ba21c4c38b8dbd00aa201c337823d0b3600dc15f94310c3554e63759538aa8b03b407b950aaa7310243f786d1093212cc25795392a8a1dc476683c30e1a15cc62e95510bd2180c30994d52a9555462e6811500a2491409a859701ba206ca5d8088aa8b54e43f786d1095612bc204954508d254f6a9e8572aa8b00cc23883c3004e172c30193ecaa731fbc97a87ef0da2102425783632aa211a42b9952d09ba551433787112a7200e40f2802905720a6aaa8c3c30b96553e2f4954d9b9627aaaa5ceeb109e2802aa4ca05185a281aa9ec44f2a6a180ca9e95479dd627d4a338b3113ed551638a931f2a8755041168038aa8354dc014553d810e01fca85d50b005154b62e5952d0ba110263f7879706c62a542558409110a21c43fc86171f5d102637584ab095e1fbc3cb8409100e1c4c38a84d7078615cca9a885b0ff20a1c93555358b9a29bc028950b9d1e003a204c4af06c61fbc3cb886d0812202c6d687150786065ca5fc57300a6003a204c3630fde42ac30b879710da1bac25789e9101a192433795392a7a52fc23485730052371c20487110ba152fe22783c30e2e174410f80e12a66542ca9a94beaa7b54f4a9fd4650ae554f623883c3004e3cf42e881c72a77371c18c5539804a11c42b9953780fa003aa9ac35f296e27a2a99ccc3137554c65178a3b2a2a2e3aa89c33701b94fee0d489a08fdf549ca8984af2a5e11c401383c30ba200946de800904861b44627805927f61bac1b181e527a60504307803910821f643f7552fa73215cca96c1411b8d54ae23c8580aa5329e44dd5527889e548aa92c4af095618f2a91c9e92a43277c4f18de71b6d547e0f28243053554764fa89f928ce4f3aa8dc9f507a22822a8cc9ff07a2284aa8bc78518f554564fc83d11419518e0d489d0a7f730c425784ab27f612646409463110a544c56687a52a130afc3fc53fb8c024feaa31c6d12a26185ca3189e9089e5422a89d23f2a23172c8ee950f806a32d2a86c671033200e40ca87a510da1fbe3f7829aaa17) (ReplayFast.packedGroup 6 0x56bc879959f29aa1a4434495b30bd256d4a3b8eeb2926552aadad12506260c641a8808100ee00a401c822d2b1d56ce235959f093212bc34886890b9a50142cb880900aa5642ad8d31f2b1d56be120889f2a9e5492857c4dd215d56b64f995ab8bda27c2752cea5141d535610186cb29a956a613383c6ab3b213c4f554d5a9aa0904101844f095e1264255846d0dca11acace8b11214a54cca6195a12912206c2a78c390ad2568cacc95a50b9a17a4a1b8e8d007a1604097803904e6569c4f086a1109d569e52c86571ff9569608b8c92ab471a2440655a18bfa4efaa6ac2030d960f0479e8241113e080c3488689089e12bc24c846d13d25354879959f277e449430785e906f22034ac88591007256142e4805b023a0f14ad08261191d56864ec884f2442290a9dfc5cd277e165aacfc0352aea184c2e654d584060f0412086892a4a17f4a6a559d86f211b4372846b1622530c775948b244227caacdd5990c0655d42e6559989ba564e2ff85caab23563c98f800eab1f1c5455694c4a14b180c85250f3a7fe50ec87983d113fe27cc4f783f913e143ce5018a13140e42d4502424184061a2412094c11082211c87995932b1e565408b8c93101a205c42d85cb09f23fec25784b308da5642acac5cd0ba2185465a559186f226eca9981171b8e4ea40b99590ab27080c120884706f221043448a952b2a185c42d885f101a5544389871505a613e41308ffb0052003c08e811b00ae564aacbc35b02560392ac9c4af096611b4ac95595952a080c120884706f2210434485cd0b96045c27c924500523fecab6826100724b3c09a8859101a0b4c25784b308da3494ac9c9bb2b2303644ec89e720a22612ac4c9f31472271498c8a3aaaf31f3c12987c89c6f262c4d38e37140550e650c8a29138a2d6c4c7540d86be0d7413e8228a7f327c4a0a8c6e84830d8c12086170406563c68b80330d221a2482d85cd09f203dcaa2800f0e1e4fe440493b6a7f3090430b85cd01ee003c0bb80ed20b6080ca68958f027a04d43788689101a52ec169846d09f200a412385cd01c2113ca1c808f095e12cc25580d90c7e55e49fc9589070a27cc4f790b513e14fe69fc835f06ba20e441d827d0452505427a8913120650344668f7f0bc22862ac7c617006a4852a68c617006a416c2e684f9196a1e5caa24241840611b412054cf807203c4ab68028a91b0e3c4f654878c02220ca9a944d8f2e21c285fc86f299e21b26a3c1171a8d385607e8113095e12ac31f42418482180410186910d12113ca1c85cb0b9a13e46e384af096612ac37286dd2a4a18fc443811302de00a407e9245192602b406d82470076203485f89e906960bb418c83791072276441d85df0bc2521c2b48e1500e10906101868906c6113ca1c8241152a11aca68880918da42fc2f4885b10c61724aa88715001e00e4ab682870052523487f805b01265134ac6ca251d1a28ca87fc11d21fd51362f480931b9e059c2148379289a2762aa0c07b162542fe3448a9508d6173485f88592a0b554471792bf00515346101868904822a5423584b3095e1b74a1c844f101a0b4ca6888a72a0a217caa887130e2a003c2e4821f0076014c01c82e500ae55b401495672a8255e2ab3c16701b1550607f9567023e059c4ea9541070a56264e189c1216a2712ab3c0ff06f2046c06c89d52a830d7c1ad8839107604ac07284f5282a23c4a068f75116d541654a83631a0221caa68c36310da42fca67c7af159952364f489d913ba175c85a94cf298d513674692211451505651485d7142d42fe54a836310e234063d7803898db31b42e54ae1ab0a00e2120c2030d9650e4348868906c6113ca2682411012557430a8cb50ba254b46498059022612bc259912529a2003c0c9819713d2277468085d72a0909061b18203289a42fc22794390d961a44344880d095e12cc372846b13d22774a4c8379291a32d4a9a80370c2a079c2e68dc727522c4ca998241005203f4004824504e2108406c8ae1280e50541c289c0848332d401b802301e209040cd946aa91b0de42e585d12a5a17a442d93a9162652340a586290bae20d4a82c9ef20762702a46c42701b20d3a85fc44f28721b2c3488689114e54d42e585d12a5a185485f8809192601644368113155a1ee40078293095e12cc17189e9137634049de50bfa8721a44a4684af09661b944f490bf2a0954d665a87ef0c2a21c285fc5d12a5a4ea418c834b01b642faa46c3792935513636e8202a17f54cc85f94171c4d50e6308881728094fe6a1c89bca7831a0433e87351fd34d740d64f4b8ad2043c2b24d9ba89a26b2204c0391bbe003a101c2030812366c01a8ecd196a135c4238b39095e12ac4208f4b114a180c7f485cc9e97080c6cd8ecd078612bc2b9805d108200d465a84d7108e0de42598ffb0c2e1734a9a8135027a23b4386885913760374406831d05a60bea6cdc203081256246cd8f4b2ace211c42091dd21c20de431985e90bfe15cc02e952d023a135c0148ffb0966099c13595410dde563caa8948d001e4bc4997958d27f24f046709492ab1f1dc45568213063a563642793c0aa83080cab395891b36477442086330ae654b426b85ff2a81559eac48d9b1e96080c1e185cb0bd24384aa64d9bab12080c204844f1b3612bc25984992b1a211c2348573108247741bc94091b8e))) (q (q (ReplayFast.packedGroup 6 0x574c42088250dda5174a9695352709207e10186d5103d527677595bb2b7a27d44d18f9d1379207e10186e7103d36ce01b8db2a857172c2e88ecd1b6a36f430d800929d6316a8c1d52d0ae5207e10186ed16fe207caf0918328554d2640488232bda09ac18a5183895e460c2b995e9230611a410184af0ae6021c014807f0932207c5bf95732692204c6d89552a693003c6da8e8e903f080c373820316fe1bb4a4e918308d2080c2da857306c6021c014881f06722c4444c9023084a20241328312903f080c8c185b50ae601fc043917509563f4c40f94b92bd1460e8c182030dda1b9caf551838406578436a86ed0dce12bc238802509320f0c5bf93492306201c2e585d12ae2316c6de5183889e00941e191830672574caf2837918d2558ea229433907227a28c1c027004a3cf48c1819d038e062c38c9432a693080caf086d50dda1b9c2578471004e00941e184ab16fe0d8c9a48f3d2ac6460c0c781c6a6931bb425783391132408ca9288092a5a17449a480091b79558e1e18471004e009479e82d12306071c0c5818900121c64ac195630f6a17fc14d8038abe32794af7c9a11c5a275aaf6c80910460c5aaf5cb7f293957a6a969399196a00d46e355e793aa37cc4f55223935e31245054c69ab0a35dc6345183aba654b418c4b7f8406460c36a8b7ea307080c43a884096ff0d8c101880f16fe12bc911888123054cfe4ea8d91149226cc6c589cca44757841018b7f267e1bb491195e913fd488e101836316fe578491154b3948a26bc505897b1391488e37695e7267e113c91189f528ce27dc5b589faa44752cc52289af1416488c4e454b3a96629244d98a0f12f62732a59d4b313bd579e407887d215621b430b86150f4a00e2af2d52d062954d60c78be8a67f12bc407933f284315cc9d3cdb128c9460e436886f0c2a185c2b9952d1a0254d282ad42113c12dfe1b18203207e203c22795e108e20f0c24c8025004e12bc37386ed1902460c4408b7f10de21b49d3861720aa1094214834502e1460eaf395e52306286c5128a1d296628828c1d5cb2305579e81f95b32bca579c50d8a25143a28844d389c10e623162af3d5e70bae57a652689b7142625ec4e855e7948228dc4d589c52446281aaf2cf3d004a574c01395e32a5a0c640c790faabc7203c40655e18dc2080aaefd5d310195776a858a1ca82b505451955db93d257669ec89d8abaf29942eb8a3caa17542c52b55d586320c4c19f808aaba717447668c92a07f203c43f903eaba31dec63d55cf9406311450255cd82c20d3aae5c83b296e26f45fe89ecab9352dca4689bcab4320ec41b8cd10e4227ec5ac8a0ea9231dd4120495f8dbe52f22c8d5bd13aa37cc4df899f07a238ea120cce313a9080e10182410b2221044af8846a8473944752884e9acb3914353495f86f220cc22784af093212ac23686cb0dca11ac36e8ffb16722294ad094910c3a530c6b295bd12be1decad7942292bf56f46fd95c9134627c4a0389bd13da31145ad8f4b055643dc71a8403209a056c4af85e4ab9337ccae3cc7b137d35966fd94c31402299c52c89b9146a3aec4e98a151c5a15a465682ab079e0f34033819f08063ff40a58d650b01164610186dd0b21545e51c89f32a2e281aae2c12f1505570e2db9174ab6f042c201556794be28bc51d90b5143d43ce42995150f0a56ba2c8d5670b2209048798202a99717f42e54413862e104c18c53bf93da2a344de50f38d961b944f5950121e6532cadb95c3277e52f2ae1c5e9109d56de2558499095e17f431f859702d6544e92285cca99743cc372889f299652f487986cb2b6e4efe24c84af0d22501440485cd277e54eaa65c5fd2a4943ce37289eb13ce11ac34890f3292e2c44a8980ab0152015ca65551388d61b2c37289eb292e2c44a8086912a26569e4ee95a7109d544e4f59497096612bcae1816d2a25570e4f594972a0212ac2578de9109e17a4a92863f0296107c4f289e113c6276c4c2831b18ca15fc02e80b2a1e71b2c236844f113e43ccadb9524ab8317a46e555b78bd256dcadfd501109d56f64fd8df3139956ee4fc8df3139556e602a800eab6f28045368a1528fe466aadad4e3109d56ce4ff89f30bae27baad7c9f707a2282aab3c5912acd56460a29590ab4f17b44ed5591827a173aabac5e91b893aee75d8a26aacf00d465a8eccaa9703c42e6459184061b7410186cb0b2153563d58038a86f047c01450c99be626ea858c0830ae542960148e1581064d2a2c8c2030d1216446bbc4dd216116461b182030d121a4412094d50dca35dc70a889d08d6429424c84af286e17a430d85911012166c5fb80a1001e0b8caa88bb928ed164630d880d0b22564401c95850b92016caa580292a8201d408c834f2191552e11682b7856e09c2a1bc2030dca12cc25782410d120d8c2e695b32752371c40d880d00b2324c6a3956729720d3a852c035006655d43de8d97085204ec2e64e159aee080c23686e5095612bc1208689089e4294acc8e150bd217f440d880d05a6552c17280392986522413994372b3f5604427554b85a617a489294c329120bacaa880390ee209cc42794378a9e30e4a1b85691d1a160401e812f2b4d3856acc820304821a242e695b31c2a206c02c880c9aef080c2368241089e56bc879954b09ba35daaa5c241040611ac227846d0dca) (ReplayFast.packedGroup 6 0x110c2228203089e1184a9142039d9a35dc57041998422080c359819906f20d8c2e585cd294658445778cb506ce4f741d6826b0dce00dcab1868920810d8e0cc86b30422080c2f48e69230217441b28363108221d4444800f27ba4fc21b1c20303321acc73485d106ca3b341088363101e185401c95a3103e2a961bc9562903f203c43e8cca86c7080c10881990d6639a42e883652c1e4f741b385e9089e0d8c40f95bf27bd207e34486910d92066c0e7958286c71b9c10841998d660844101881f06c6211c0cc94a32c220b9c97e41999cd217440798ecd089e1b9cb0782e71a3a0dbc1178235033200a401c85290a5a17fc76d86e1288a4f8c3768469182220dc62193cc8d67080c3598aa515aa172c2e6908315de03e413584dd001e19bcad84aa58d66080c1b195e5154a0ebc1d6957300512a96359836304065794b048aa506c6080caf2881f09f2172464a83c3262612bc2b98abf023a3fb44064aa58dc20842359c20306c6342c56b83630406342ca849608842308441018363154a5794af5958f0d6557ae1b1820304222a94af2960904220d8c1018aa52a12579687e85c92871563eb048c959016172464a557389f25822685c2e71a1554262e48abf06e150b6a6885c928722afc1bb8233047200a408e800f285a51c2a7ec7bd0b922b041b852f3a3023b3497946b3a9a213e42e4943929a2172455f83770d6608cc0a2800f0052047402d46b3a9a217241bb82390d6553462e883670e3150e617395f2a85b051402d53f78c2e0ba407d908528e12a96108820306c6172c2e6908309ba08cc6f0823301f22b54577826b154a563a6f0cac106dd084610886eb1bc14f260aa91e6a5f3076c14d4de1a5f24f246f093f7103e17a4227942d27c6213caf592950d0206a44d7878513614f7e5278a611b7229b297cd3c904064f7c17393f706c6113cb08822f06de0eb44ef89e920b336e44f14211a7ee080c9ef836329a239a42e88ecd01e64164423820306c6207c9e493f727be3784a688e690ba203cc7669059075a00a423483a506ce0de425984af0f6a1bbc22793db0012023c2ff85fd0072076c9d4829b042250740b792f8a0b30b9c22793b928aa0de41b7822f046a00a401c84690c1e17fca004de1a0b21bac82c820327be4f2440f836309563784618959501e60b9c56687a5046a0dbc92c83c905720a6c3fc81952bc949663d288852a11378610182e706c65574b088807045e49646f050598406565407980f927be0b9c00493f7103e0d8c22784af0966126464094d10c2a180401c823506de0de4a1c83ad20b200a40b98469011e4be69d489bb01b2279c97c94fd174e26546098990a8730b9caca80f929a2185401c823506de0de42279438a9a30b9c2279611045e0dbc1bc83ad287351549dc53f78dba50e26f0c20305ce2034a6893f70c2a216c2558de0a7ef0b9c2e59611196a08bc9fb543984061a249ef82e7101a4f241b194392ae64f6c42383ad28a65842ab9c6e52ae558462e585cd09f203cc01455738d120b9c348846b2c2217a473485d101e600a4117836f074256fcab9561185ce172c2e68cb501e600dc01481e72bfd50e6101868927be0b9c40686912792207c1b1844f2b2a205c07c80f32c22172c30a860110b6512401c88411a3a076c1bc84af096611b42358d2513d200a41d081730696037ca4c9438ac235654079868905ce1a4427c8cb5005200dc11793b6a7bf4f7c101560f9cd25822aa9d60100514f261018363279235ac869955305ce08ecb06c03901f20ddaaa9d3c92aa6080c3338363095e2b5cb0688090d5e582438a84f90786172411980290ae604741b8560d801e581e174880caaa74f24333820306c6581c17395531be1582e3018038ac0f4f2410190d31ad60d8cb03960909f21724b05880906e20ddc1308029023a00e40a294b4ac172afc5d85609a302003ab03cad704054f2636893c89f632a0c2ab8fb0abfb4f3c6db872728c54f2610183632bfa4e6407d93c9001d5816294852d0d894f2633582e7273203cc2348029045e0dbc13593c92bfd57f63658203103e113c23883c30932009c36c91811d9a172c0e695fd001e5814b01c2e72c05581630785ff27b65002b01c66b2892078401c55fd902a1854b01880b2bf9580e007866b28921ac42045601875a211aaffc22f033557f67ee91feabf72794afccf9d1341518ea3189b6a05b29344db89d1205a297aa00d4012a0d57deaeb8a20abeb0e3c69e4bfb94b628345fd89b0abe708ec1bb55ed9f86166a40fc4af103d535e6f38838903f0d8c101881f0ae601fc04382e108d2457c01494d706dd549e4ee85d7143d5006a00864d2acd2dfe6b590d30071207e5bf820306c6207ca9355eba7fa213aa93d181001e2e9487e95269bc300e4a248de105121fe2af2c85b1019541ea838a4cabc7476c54e55e181f2180c2e755bb85c2578aac1c9e313c22aac4f2557394da296453389b9142a2984a3f94d8aae31dd44f255538d5e2ec2a24d449007154d68c094e6a98b073ca62519985c20e7c7e29198a9d71e5c6ed4b7f84060d8c40f918116fd1ef638995850f792dfe34882e108d6457c9f9836f16da535c537481f85c213e41e1915f0d220dbc5b693f301f629bc117946a8407080c5bf881f1082222ca7586ed297953ae40f95e10406211c1de8ffb09f2)) (q (ReplayFast.packedGroup 6 0x1bf428a88b9044d5a262cf856ead0f120c007566794a630a452d4e8193ee1e144fc4dc180fe15da2c8c59113d5257eb4389988b233a044af8dc12cce164452a8a630ef61b944fe968921c25a2c775568993fa31ec50845918dca1a3474096670e9a198434d895f1b821644b44968b876a2662b44d0e1297916463a6884706f21644b43c26b0e9a19840dd8ffb2d0b135c95d568193de59f663d8a02ab8f571c4de5667acce257c6e08e812cfa1c74b405683863a59dc6f45681aa0237142f489e113c6194cb24567faa020902b3ed501108e0ed4120567b93ca268471d89d6accf257c6e086e52a02599c4ea56798c0617326e0ce811b822d44079895f0e9a308e79c95be92bf3a0434687571b82257c61186610d36070c0dd92bb1332135c7fd561f982231eca8b85ed1409308e74087571b822f7c4ea89e119c2587a4afce8118461d5c6e0895e9d033a044f556738bc2177c602528b8bfa169c2cb4a7d8b7629f2740d67325161b7434686e51d022752b3bc08106353a0674089e92b02214442789a113ca27841eb8f551ed259dc41c88370f92465c1c484ed1c3159de4f089e50cc21c7439b949b0d36070c0dd92bb001e135c01d802901fe23247e488b12ceb19543514e8193d22754a8095bf2caa278c4f289e129ba194c69e91971d0159ce94586dd0dca525a58bc59d0946166256ed03b162e1c7456e5671810e15dab37c5e92cdb38bc2e64c8f86b6214410f8c8eacd7017c7225669870a0b541ad566790a2268475089ba9d030e1c1c483551d023862b32ca6f0b99598648e8f268d1b1a340cc528b9b824a2c3a886dd2cc12b0e98985d10e16137c5614fdda2aa3f72b31c70b06e959864f5959f2cbf17a484156598ef62782945d28b0dba3704b2c876b2cbb13ec4f5965baaea172ab2cc2e1074e098c1b783cb2caf27acb2ad50110a1594e1d0963f84c60dbab1ec76b09f6172a945cdc10dba1c741a9928b0bd23714536963f13a54a2e4f485cb098e58f4a8089e325162782b28d011007158a6212842902ce0d3aa9ac08106a153f607985cca8e313848c0545381e60f22940d47115a946a63d282bf05352a4eb148a929f4f18549404dc1833237047d386610d362e9442091a92936514c4cc83af0052135ca9a545384d626628d4c6610dbe1f644a687149f4f27aca7e8dc103321a6c36e91a9036a06fc42093db108e0ebc0148fa7001e0ba456a945310193e9eb2384d30c6e3e9a8d4cdc103321a6c5d286dd2a021ed44a696510372062442093db108e224c1d782d10052151428184cf23524642b28c69b174a07141358846ac9f0f841ef8038a9fb592ca16c5e92b694646173837705362baa8aac2e923213c268af83709b83370433086dd1e1242bca16943522a950b685787bd09be135ca1694fc9e13066436e8dc11e12198456a964f0372420ab27c199001e526e26f844d0e2614ac3de4dc18dba526c536964f0cc619940078a5914c2194ca3f8dc1098e4602b27c3532c7e274c0cc869b038226e45308a5914ce1dcc329947f17f234f46e086fd1eaa1a947aec11109ce3d72b1fca6114b2299c3b9865328fe2fe469e90671b821bf408884e7119a244c7f38aaaac7b2964530865328fe59046e0549b8dba58fc36e963d2936066434d81bb15aa070c964564d89061132a4dc6e52935592e56a8aecac93590437d56478b9a172c07984d30051591656a92c98b9a03cc01492c9001d590e39087012c83131c2e5549b8dba526cb1fcaed2c7a2b52a4dc6dd293658f62f495beac6f0a743e789e4a9371b74b1b8199293603e434d894d2be60b9c1bb5637aa0246a2a4dd63b03321b74b1e81c505ce00244a6836f06ee045cb09802922160de40e28189129a1ed4b1b80390536106c20c96352935442e2bb910b0add58de0cc9636ac7b2534a8087b504ca09ac0dc91a906de0ba40f2829b00722a26544800eac77066434d563987423474aff56378a76133c28156358c8612d432055f3929a57cc0e25339866e4ce2b19d62d007140d63cd9034ac6300e4b17c0f90b9958b626e87990e2543ce1ef90f29edf0e547b7562b872a20ea550c72f154158962399624ac531364007562789b200e2b12cc2f13c53ea67d48226ac3737ecb0d562396da0dd4148823eac433d0c014561985c25862b0fd0c713c558760dd800eac3751cc42892952c36431c7238a56ac37391c52f561995da2032b0bc4d3001d58562ca85ab014d584e13583c8ac1f0f5445a55f384d60dcaaf5c33917d1579601c80f90ba5573e4099404ab6328441c789ceab4733844f54f9f9f3e00a2a63d4a1298e2d64ae7558fa2be0b84aea558390264982ab9c4df001d558e4e58bfd1419557e133829aaaa7076cabb550986fe2802a76d31306e55276a4e9476a8b316f48ba5055a0aa27929d6c60f27594fc629687baa7bf17fcb05531b85c20e7c19c91d2a40f481c6db89caa62b57d450452fd93be551c4f452079b6e39ac4d851d386de0a1c21250f3857e10a26a3cd471b79410687f91d29db73e04128920695c3440ca9d4211a62a18fa0ccc1990886002c57082110ba23b34a2c4d77902a4c6a665c5d716b13046879884e95c3066422e8ae095df27040d489a695c3066422185d101e6554c10846b3902a557a1b1c36322411a261b2880c86c753b41b742b7874208ac15b42118332) (ReplayFast.packedGroup 6 0x152cb4d8041177217f430185ff1d8e5a7c4ec56219aa65882b52cb1105c25a94548569fad76192c4278b9d10a61dc41e596a9140a00e444d82bf24d210a451990a91622270a763c7c113b2094e1fb864b0de2214c1298f251d8d2ee62c882df0a965a6c020969f2d9e280c5dc96c4ad9f5aec325854b2d36213c5ce88530ee25b1450996cf2d522812b67c85307962e742a5969b0af642a46e589bf2d97457c17096c186e25a961b780f32d815a7e4ec83f70c96152cb4d86f10f825a7c7928ec72d495a7e2a5969b0f82094e1fb96bb0c961bc45ce885304a63b1ea50968b13a1094e83490ba80830b7c4b7804113c22684129832d17be275a129c25313b118860ab91cb0c5e13ac8ea4253ad76192cb5c87470f823b1c00d801f1292069c1298b3103f21154b4f96cd0be217cc87288d10aa622ec00980610ace1884402804701655a7e4a4864b10661bc4b4591932d3e5b2c4e24ec7ad723b1ab66cbdf140d5b2e1e88ba513e5010602089e09d733ae44288277050207d2b4dc74903325a6a020c04113415b2639e96b5872220e2020c0412d6a25bab63c5390c5d5ad63e089e91e4a41a4b5d96b514325af62f885f31506234455889510bba14e441d81090c5d5ad67928ec79d8e27724b6c66d12d93b1eb5d864b0bda17c42f98ec72d6a23528c3c5f10be62a0c55885dd072620ea020c96f0c960b7c62b918705da01044f456bb83a61e448e354a187965464170915f06de342c1b88233038e29bc18c4f37944a115ca50883589ea19f2020c54b2d36276483491db1e4a18742f496bd10a22dbc3b88f372d760494b628041065a275a020c5e92d8a010441a8a04ad8b152c44d96c30e963d0ab61c02902d658d2b60c233005120d6b4989d680833c9432591a708020ffc5588c0506fe250470d8e59100a233c020800308fa1a9c0f6867f106a159ab5fc2331d1e2aa4007569b8e925ada8d9c393236620ea834c73b20d247528c3c64b0de21f04b5f89d1144a518c19391872d1640a487186810f1e284c27984552d265a6c2fb8a32ad7f276430e8f252d7a2dbc3258d2d23b63cdc85489c32d2637ecb5f50a98c9634b479281a9234a1a045588c05119211544a08e1b1cb242a445856bfad26275c72389baad7b192c69691db109a04cc35185152d773cdc45a56b9911e46dab5bc4d70a0546961cb91a4ad6b250c70d56b380422ac44ab8a830a72049431656b18b6615ba62bc44f18ae0662b57cab10a7217740aa862aad5b2ac41ce8e8915055aae12f8926ad533a3461c854f025e011c2c080311ffa24c416d83daad4f46242eb8c9b1e424bbc41d50bba34e42ea16fc2df13c55a968c98948ad3f0cb42f985f1109a0f4c7b48ec711aa25240d3825304b222fc4acc1f912b2004a79bc5f7150639cc5584ec78be60192739c5e1209220ea70dc00503a211f43534d2d88ae1cec33e42df85be2782610c88f1d8d1d06288906085bf1d042c8896f05be26825e7c785238e30bc863851507a604cc01888d51212250c0eb843b0306201216fcd1105da4f8c6148c2f218e04cc28a81d103a61e147de88d5179e243c4a18c7b08760b7c4024bcf826614540e9803111aa24c44a183db08762f3c40242df85be007c1138e72887714542be843b08f92f3e16e83591c8a10e457b42df923a243c16f496f8b22277a45cc89b115705b45e747418b224f8c3e088b9106630845238a51139626c481481a9064e1c740cc86811c3613cc50f84552d16283444887411cbe34b44fc4741864e1d044b78971119a01bc79b88ab05f95a2e0d483270d02115481484f321c6461c3c7969b07aa5a2ab4dc32711a225bc3a0801b25da0b64872568ba3261d044b7897111a22334092838d07fd461e0d483270d0211548718f690d461a9442788510a2a04cc7de8e451d9242a2610c59111724f8cb4589af1392291481481a9064e1c7439587290332386c50e8bdf139226bc1938a45035252cc61089f69c3715dc423805d230d3086505969f0f16308442983d51c3601bc1c6830098431e2c3c6884d1842386c825969a984304942f983ff14720de4610569f9416213c428813307a65a7c98193eaad4704d4b50c11302dd5a7e2f4857b2d3617c451c888f2d3b152c2d3863cad3722d454e806505ae3a12b45c8b917be5a2ab4ccc2f0a2a30a43db8c1b218e04cc1408fc900623a1c49883daad171e1445c8591109e17a4b4583f10b9a1f8c0cc96958ade5a3e2bb85bb11d95a2e61490c705021e144278c2f0a2a37ec9f189df2d16267c4df89c11f7a3da41e88c1b121e2474764880505bf0b7c00184c90df61c143958fe6ad170a0409985150f6e5a2c4d388d10062306c602890900de436c0eb568b8f6e0a0428a8ea1205206a4b4548b98b2222e41fb968f14ae293452f89b728c2274442791c703a65a54617568f8b225a3c4f14937909e1a8c4288fbd086224dc22c56978e4e1edc621918f1952305c278811105de44347865695a18e14540998ea117655a4e44d854b0b4e17f431e4e4f8f1e393ab47d68f135e272452296918352463ab47c785109e17a4b46d61b13bd5a2e7de86810e52243c48e84311fce132457b561bac822bf245cc591117130364e48a0b181a291245cd61b27c6277cada8ce113c627844f48c4323b6463c4268727185230bc6548c17086213c412a817915fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4172b57c1c7031e062cb57571388aa157440282dd05b622a2872d0e510895c466028ab111a2254c0a896c6a1cb1f8c4234e1b85b222c2315c64b180a2ac4872893f1152254c31585ef1c3557fe17395fe808301044f552578f1205ec92b570f9aa65b4ab86c2e706e93a0e0a38e82ae17593c1b8570985220dc2934c2bf0f3649a2b83c22b06dd4e3e42291b710822dec6598117271d5c160d483271cb94c8631a816d26415c0e2a596350c7a04d42e0816eae034c4c1ef84289cbb397440256ff8012022ab7ec335037a084ab7dcc4f2c0d5be64818fe6adef19b400756f585e615a2b79d19515aa5bc66f8800ea8f30384a3c56ef86f60c8c1fe56edaa8a00e2b75c88f07e1042e08591e6a8a337c4a28800f1aa6137c7fa56e9937a39444df56e79b56003ab72d3132d815a6e2a4969aadc7176c39d8836ad171d2cb4548e791ce174a020c6eb00815b861d381bd05c20c4ab6fc73d1ee15b766148c2f218e0a0428a96db826622d2b6cc64302261732b6bcfcd18095b4e337962d2da54d66006866d26b15b5600796d380721e6caa856d191362d02b67d1150aed5b364f98c6f13895afe0d8823104e15af633684df12b55ae64fb8b5914152ee61728bb8a1fb135c87e56a7ad522b542e685cb001e03e426e96a6ad670f2c1bb56afa532135c38c56a98cda137cb1690352bc94a66170929900515a9e337969fa06a00e2b45c3a7058608cc0de8270ac9b189c558850912a618aaa50c56325a524c61198e8f155224c2a28cdf1001e4dae336936aa85303ec1748ad516ae0ddca13c61327db08e401c4df18cde0b9c6f853b1a1fa342c26b9312a37b391c85dc3d321752b0e0108ab112ae2b0a61dc78f08f61a8a561ca830a7230ea4c0d10f08b1010602089e68c572a0c29c81510c5524c68aa800e91cf43f455b4041808225ba16fc23128a1084633684df2c99010616f804104a608443a391b70332211c1988577111e047401483ad2979084616f804104a61f0410889310e3a1f8c3f28d5313022cec77588e714ae27244fb8a8d1586282a473c59116763bac38e864b1c9e2b0c62b88e69c9f26f481489a2958703cc5614b3bace2021ca0849818b66191c08c8572926327842c887c105be01041298211033224c44738981136e26ac7278eeb1346213c429877107962cea727cc9b20d2476c5ce96b3048e59c401449818f820104108893113012cee12993132d82342c40582e92ae61c4a4c0d6bb13d227747929069173a326cb5948e791ce26dc4d589a51676260453e8dfb109e267c3c787911c8e41a41ea96c91a922a72473c8e71bf6213c3c787911c9e281c4df8a131a9241ac7e696b29c9f214c1ea8a8311a225444f490691e4a2ac4b578393138a20ec0d4810f0601239e53e8b9d10a60f2ca5096cb20d23c947278a0711ce27b2727ce5113e6261c59dcc4b109e17742ed878f0f225b24b59493183325ac2108c2df0082094c10889e084a71d2426b854708d2140a108c2df008217a4108874b0b9a29bc3258c570aed08460cc82df008217a41088253135617b47ad89a884a7066432582df008217a410896bb04a60fdc8de8b3b109a3da435189e91e4a41a428a813300622354498894307b610ec4738805116a0b747fe4b3b90a22cec7759427137a27cc7928d490be6393a59dc8510ee22cea8dec5e926261f643b8885107965b041b68ac084a75aec16f80410bd208443e082531426281c79290692d79094e0cc82df008217a41088253237a0f444ea51bd865a21443b88b3b1dd6509c72389bc967717a449bc5cd232a37042bb95452851094eb5d864b05be01042f482110ab6094c1e5884d02661a8c28a88d5128610ec40282d32d82457c4f48f2520d224dc8c38b3103522712129c2df0bd221443b882528fb317a4129cad52d7e420a108c5b30b9a44cc1089599232a1f8c3ec889b022604d40cc816f2aa215c403cc079001d01064f080410b220b7c1298b3b13bd42a698591bc96771d1c0cc93ed0f825ae485489a71356192c4278b9d0f224ec42ea85d906625acc775824713462cec01450a9ad721d1c0cc90a89c9b13cc72653638a121a8a854c9d927da42a4427879126c54fb63a387f8a6c72e7432587470f825b349d885d50bb20cc4b598949034e0964598856327da22449b153ed9bf60c044df53b18c52189c09288d112a214e422b84ef0cf942a6325874710661bc43e0968b0ff23ed619889ba9ef35b046a793b086633fec42342538b22277c4d0833100821f041298a25143241a464d8f252d762e74b5948e79ef63862129c64b18ae0b7c47382529773014418c425380820cc41298bb90c96213c3c8878f10a65aa416f89e910a60f2c8348f2521525a9c4e296a513e63864763c5e11ef12ee6325884f0f221e3c42996a91426281c83490a92d4d094e19880410b220b7c3e096bb04a6289450c96c920d22e7442983d5150623444a896ae91cf1d243fcc4d70a8e140a129c3f711421f0442782530ee2009c3a484d70a8e4fb43fc82870e2d0cc6325804105be152cb4d8bb9063a0cb41988fb51d8e17f430185ff11cd3ed6501898b1f6a05b488d48e791ce226c2a5884f10a61dc41e5962102d63ebc21548e7940a00e42a78b6704e63a344028853025e239a763c54b2d36213c3b896c513ad239e46a804711ce026a5dcc2df0b22) (ReplayFast.packedGroup 6 0x1044b183b7251653d64528840a5170664108973b0bfa169cacd85cd2d4218fc24f928aa3474144b3e5025a482153429087129f33003c75ac23322a90ede1db89e099ef458c6208c8f898e30925c2c21f16090ede1db90250b2201043778b850682005c5c881cf1f32323a1dbd0250b2201043778963170a0d0400b83b7096a12bc5c881cf191e1c7442396b71671323e3bd8cf716290ede2c880410dde258c5c28c8f1d6a0e9459c83b70772382426b81990a06127c29d87bd100e50ac2e892450b353ad6812859100821bbc00b8eb50e3a467a812c04113c93e461088f798142003a647c341002e224c0b685c12c6a3e443019176970b279c4f08041170a22947bc83790b221bbc0f58b01191e4f8c5e79501002e258c8d1871d04de337c1df802915e214048c09025162a442c0d181ab29ea281c506919f0b5e587aa7ac323233e471c3e485af21422e5cb9f8a2f0a1228ec50f90f700c9468e0208b8529e940964e5871f2b553f162dd856e970b01042c886ef03d6323c9f18bcf2a0218745c28a510e3e40925c2c591008217047bc86ef03d6323c9f18bcf2a02005c4b191a30e3e28345c28c7b0a8a4c2c4fc4f798082258c7e28f78ac3f484450255ab938a272c8cf85af2422270aa8bc8030acd3f1602085910dde07ac64793e3179e540430e8eb50e3a3f14528902598261f2442784eb0a1614dc37d8951128e41827e2c71d0b22010437781eb191e4f8c8d18bce991f323c4f34eb5908e258a647cb0112c63ad41bc8c8f204a2a5c562811d23e23f12812c041204a53d6452884112c5475e1358267042540966478eb506f22c044b185c123ae1c7454b8ac52162468c81251d7991e3ad41bc8b0112c60664b9d930b2d623f167e290259416272450e95af13ee0c8c16a82fb00de409463d4fc58ef60902647ceb51602258c0208a53139a192c62b8fc5114a210454b8ac5023a15dc6474fc58b823cec41f8a97158a05a44fd86410bd2508a79dca0f06f25cec98589fb07a23cea75ac96300823ad47bcc8a51089323e50789cd191e0dec4fd4eb59602258c2c880410dde3de40808169108e1c747e291a314162724ad789f706460dec16a82fb00ba3ad408f51a38b2201042e086ef002e467e3bd87c90a622e127e2c0230b82005c84188450c6e27845c2c64b0ef6315c5c24f799066294c50789cd0c960404423871d0cfe47540d58f7913f60f441bd8f3b85aa508c79d835c9ef305a401180ff0c3a03cc841811f0bfa01740418a311442115c83f8c3c9cdb282c19189c8991f294c50789cd144227ec325832307a20b5472e880503463b248d196ee96430f441bd82d5191d2c064b1859100821bbc58083b5066a40f459093e32a0239b4423871d19be3de4ad58bad0626574c26386fb29ea37127bcc3351ef22eb4189831b05ca574c171808b28d63d6a7bcc71d27c6475a736d3e3076a40f419a8017108e337cad58fc506260c6c17295d305c602140079241078613ec2238769097a0b04b7e80cb03d20a542114b2192c62c041da903d0b22010437783351ef2211c38e8e6d16420674ba04b218cfe2c543ff864f14a628e49f58a2d132641144279159233e1e0c5904e6d876a211c38e83352e8206740d9961f2a2e19245e6880918fe39b41085741876a0c4c18d82e32a2d587e1da88472b571c748eb5517876a211c3a98a970eaa358403d95732a5935860798d6125313de619a83b5002e211c54b808102ce047c06f8d1f0b5e4ea2580c96300822c047bc88a5226a540489a8845075654c4608961f2b56545a7bcc9630b223de42d985732d62021cba093e318ad3de64b1859100821bbc7bc95012e8e0eac1205747aa024f8c423871d19be19fc0ce824105c24f1400480fb1fc93de62c880410dde258cba0802506621c747bc9747033a06cc58a95af10a617a48ca966cae8f55342f49195224a46540128331077a0c4c18c820700f6045400785cf0cde1c2c0cd4f79804a008c1708f792532420c14893deae8b133c2698492ae832a5c0cc9741108d5d0e2e0833b010205a46b15741a26a3fec41f973b8a8a5ada74ac84728be020454b4b0192c6164402086ef1602258c02088a51d294b9e1d588449d2b44d4a808e94979f54045298a0f14b62f3c4274b01a99617f42e6973b07862c0497393e2ae77570cb58849925173f0c9454b018b4e17f4b9285cd299607ac1e18b012e764b9e2d385fd2e4a1734a65821109ae3fec1988755152e29bc07892e706312c065298a0f1602296cb9fcbcf1a212c0626b8ffb06621c743aa867f14de2c02b9ec1bd00515ceea8084c722c6278ab9ccb572c9d5cde4ad9082a21b084400742ef90720bbc8865735907220dc12a811109e25c4c78657339072469c4028391119205f4b98c8fd0359258e4b189eaae2720e441b82550bc24174b898c04ae5b342c007496f9f8e28f24b1c96f12c62782255c63f09565ac29b7c1db26dd258eb9689e88bcb258c2f2572f90a22014140818322dd5cb60209546ae5708ec0cd57298bb620dab93c11902360c52b92c80919fa4492ae8c987131257444cb57238a8a18f2b90ca211f8e2892b8fca311f8e28cab8ec04300e55c6e2a980709a63353469857199896055c2ed85dd0c5a2ac44a985390a1a4d8a8bac5bb22e95c5e60293899cb24e2445450fd8e9243f2b8ac2550bc2)) (q (ReplayFast.packedGroup 6 0x3c17292b68343041c01180410f2e4bdc9ac80251a7e4a2c0d096d30c2e55142e641a1810238bc00785cd05ca17a4308805b012627a40d093d9a82a28145ac89f0a0234bdc083802326b2201c405866f0dd6404400792b780f6562a808c023038e01040408d550632003c08b85cd00b617a404989db03433a344ec4107a5ee0664020810729d600a440384d72d6e1fb495b41078082041c80886eb034140463cb8e8f2949068600c80410f2e3a3c123928b1a7e4bdc0cc87c10c92201c405866d078a0f2c007803b1bd20d445f480510b9a18444ed81a113b10f1602090ab10da33ec6e687ed2021041e97b80412516041c9ec94eb00520f1440584d72a5a517a9ecc7971d1e06f4a63962d0e2a1c4cab6826127b1531e19d866d1e764e12083c9d900821e5c0cc87f900523a3c12392f7020e5296b1687150e2655b4130825f27b3137c0078bb997724b4e01c86170b990dae433836a820f010469f928b05da1f043248807101619b46aa800f007601dc5f4831d13b6153c0d089e907964f648558c3d2d7252c47b28eef0bd22c9c6968e8d25a6041a0d0c9e927b2531cb5c94b1294a275c69684550cf62d6482581a1134552962a796b929623d944eb8b271a5a2d64825971121c6268a97bc0410f2e0b8497b8025004603ccb659299210a0faca52823b250255caa15c1990f2e53ac014880709ae5adca5287ed10d94bde0cc80410f2e1fe40148931a2be24c295cc88516820c6c21381c707ce5b4a945c8772269468e7d39446a33f3e9c01c50ef86a20c6a83dc80709ae4ada808c5c709793d965038b5913e53cee03b800e9e233c9459392d29c63218497b85d29aab184400780a1162d34fe02087970c02220cb4d8d552d8a34fa6aac7e52db2354a69fc8830f2e180467bc86b100e21c495c94350e2a137c1b5c5cd2a8a0dac1f64c0b86f20e9417d82d514012f3e04191f096031dfc8e382750f952b163bf87c31eca2a0a46cc8d91269258e0338a9e9253131c8b14041808227aa48ac84510820eac7fd850109f61646a9685768083164402089de88a3248448d43b790063a1213dc64b04f50e0e562884484f72c5454f867c808301044f340698a9e3842020c9e10b2201043778b01076e114438e81eb0706540479d891512c609ec2ad8068873715cc2f2856e80d30e6c4948cf7003a26548ea8b970652054c03484310172116400a88c3127909eea80864b03d60e6c49487c904f6176430f8d11143d258ea808f3b0c9641ec8d19399095e23b42b94915808216444b18b01076e1bbc22883832a023cec38e81eb0c3a2454494cc0b003a2c543e587c9172e2e440d182750a1214dc4a888d991b2075a48ac64b179e41ec44985b30ae65ac46b695e88bcb23b49cc43838b22010437789631602114438e81eb152e03fc69f838307371dec6058b1523aa1f2c7b18b91034606ac13a89148707179402085910dde07ac4b18b01076e114438e8a9701fe34fc325867f0346315c8ea83830aee3d6c476811d27d228c42e690110ba2443c61d861b0e16409c4fd8e112876155c6aa43838e3a265c33f81ab06522a5c07f883314420e0c22b8a9f06a62b144668fb9108a24a445283f70735179602085910dde07ac4b18b0108a21c7454b80ff1a7e18742f28c0b8ef62c548ea87c9172e06ac2758c0a8bcb1874325883318ae2c548ea96b10356288422b8a9f004217947564d3f8c96273476b8d3f138a19fc3e58e751722093c8f08fe89a7f187469f89c10b665ac4259919e9a7f192c33f91d50f961f245cb8457049e302e2848f8e84f754040f58c0b20f609ec4ec4c0baa0227344e289cb138234fc60d91630f962e5cadf90c7208a41847c0891d1f7911461db8b0112c6164402086ef03d6066460593e32a0211445298cf714a11146a8090ef1e76468c228857711da17342f48f9688a338c4a8084510e3e458c3e484c70a62140ca044451972254044ca8a3b143e0ca413d806d21b654047cb9655208a187c2f982812af21142718c8a51c623c428d1d50120f63d6c9f4884ea1df5404b588f3b108e0de4788889310813c4683d8b9717223c4419490a31f72468c5d384551f2e43bcb2a507baa022f3c51083f725153cee4e68cf7139509ee5cb8b911e76265438f8c13160a34448638ead23c2115413d907aa517265c52d83292d32213a8d1ca032e7e287a79dc32900da2ffc86d8ec91f2e250421d4f1193125cfc4ca4c0b83320edc58089630b22010479d89c913260ca46058a2d1e224a2c012802709ae468a945d40925153c46b9d96b1143a2d6c2a7930d13ee0b54708867918a1302e0208963076e3cec58089c913260ca452981991eb6287403690db1e2228e460593db13ed302e19482d520a63e54605904520a2314412a8eaea51728e450588a51e2a212498589f69e233c449454f3b8332258c2c880412b363cec012802709ae5cec8d1d6b70a761ef440393db28553cee2c880410dde07ac4b18b01076e0664acd94091e765ceca7a4f3ba9ea192cb58884706f24c2cae88f3b0ef62e44ae391a313da27c4a0390f718765cba8d1c2d523453cee79d89ccab3706641db89630082566ca0484d72d6e31a42e8849f096a201caf64383939a265c51e8a2113f60ca403682d5100a397417d85510aa6068c0d5838311622a7c46485d50ad53c464498f10ab37) (ReplayFast.packedGroup 6 0x4ade12d83f123514a2e01a80370f460fb443851e5ac4e13828d4c25b008246a48eec6012c6a17340899702a353041c8d191a913d13ec616a832306f63a2c40290a31f6146a6375928b0bd2010412d90ab0ab6041c9f187c12a0646a48ba91e518ae47742bb84c72a594ace504919b13e94a2e020825b020e4f8c4ef85cb098e173462b85771b8e04fc438877115fa278a855c611102e4bdc7d390ab0f4a1f9e01c81c98c22050c0e4425b820e4f8c020887711061f9c2f48611251644840d08a57149a284c4ff8a4114be28942a78f37222e20142c086eb05b60b7423c89b71162096c464528b808221dc4f4855b00821f9c30885e9020e1f8c0cc888327c61f04a8191a90aee1bac53e952d098e47748f2ca45141227d451b8a471322466c3979718a3bb47948ee87271b72463c60b8afd23361c0c27882550712282c503898904461e1c56151dd94a2283451d89b123ba26528f2c9f713da27cc4d1898723bb3c94b8c51a9aa064f8c3758dfb235226b450489f5146e28ac4e38e5f06f630246a485db05aa0bec0cf8c05100a00f461351a9988646a41e294b70e4e19ec65689caa35326f4b4b89f88fcf041c020887711061f9c8d1c9e92243540cad993cd2a4e1c9c8cd8a0324be281a3f3c7e7008221dc3f18199020e59c42e68dc10aee03f4042813f21561bac40490ef86a227a44f191c513bd1f9e02088770fc6066444181070fce43bc5268a1313fe27444bd86eb136d43bea8195b3279a0f1439389cb14763b7c50f47e78fce334e50989ff13a231b61bd832305aa4e4a3f3cde70ff1072640b8b16820f01043cb810703921f8c3f387471aa6334c6364f4382d6190a669c04117721c74669861500720f947a1901186f250ca7a1c425085258a408982070ba21c2c14d4e4fa1fe50442bb4cf7868210aa669cbb910e20f9495a4c6d8392354c63680f300821e5c3a59083152a174430b93f709be00e464fc3e92de131b60e487470e3a041c3758b3b92620f144f4493193ea27dc3258e4e8ff34efc1e2d4b7107108f68ee836a839301043cb81c9110a2ee411e8199152a00e492c84b50add0dae49885cc839308f459d938f078a0104083823d16761fe430b86010c2a066437580392da607241e08203001e0dac64f8cd286d70f043cb836b29f621b23fcc04116761fe43cb8cf69677010443b8107078a0f04441823d03321bac59d86150c2e5b4c0e482030072094c0078c6d0052327e078807d0ae2047c2dd817498db08b48904b3b847a094c1e2819900821e5c8ca85cd2a8a24c66e38576847b1bac11e47f9804a009c66942038cda137c10143c580821e5c1e287f910da21c440386150c2e5a7a3fcc3e907d6468c4039632878b1e5c1e287f9285603cc8d48239159a420a3fcc3e907d62184b6996a922891fc607d8c9f22a908f608380410fe21fe45ef8797110a2ee44989011110a334c9ac879717725b4c97b880710121c54959823d1c5e21c492c82bf001e17a4300853121fe016c049958d2bb2189cb6649318f2e22145dc8f430a824adc40392be8ff301043cb83e323ca24c440388090e2653ac26b83a32d811fc60208c31020e1fc459d819900821fe40148c6d0c02220c2a596d898db27a4aec95cb13d12cee08387f100821e5ca1580f321de2cec30a8c6d00822cec30b86150f2e21849f691a98e2a202c1bb50ef900e58b481a92d298db2ba44364b3b808242ac5aa8ae88fe30104618804112621e5c74781c907822cec1b58fa710d621b430b94fb00710dae3cb8027100e31b4b1687152ada137c1b587f100712cee020893107821e5c74781c9004e44841168b3b159a52548554b3b8f2e201c42d962d232a5bb42e6493180820f163cb82330e2a1c5c26e8ae9100e32548554107820e0f1459d8d52878b041c12983c5124f2cec01443c58082041c0cc82530f2e24c412987970aee2a546e089372a5a185c26f96d4820f01043cb81070fc61f9c6a9874b0e920f145dc83b3124e0cd45a0842502320f948cf8d3f90120c52493c797177234fc8e081c7031e249c38d84dd00720f948d44d3f977234fc808c86d1f4e48b269fc8091626045487f88670b990f1637583c48fcb5bdc38d43c580824a2c69f8797020e1f8c97b87490e96354c3f2871d078a43bc006847113d220e41bc90110032171c9ec501185c6020418c819d13d24044ad993cd23362c5450550efa5ee071c95c80190b8e529426f952d0ba2045c87754a588e24f6625e8a9509254ae604092b90cda137c38d85d12566045c436880906314bde3088c78a573020400782e501e2016c2e68093014217a40d089e90b063a34a03907ba336280a808c83713d10f163a4874b1aa60b841d49299124e456ca9a8318820f01043cb8107110a2ee4b6986eb0789334ea75907b00512ee61f387f18c2e21c21e2c0411a7e041c0cc87f916221fc45dc801919a6008c9ac8797038e404438a92b3078a003c4049540a02322144038fa725ed2ee601183370102059c95c47f1820e06643fc8b11008222143cb96210fe2150480892f700522c443cb880710121c54ab6825f1772022c58952f7910a4cf495bd22d10d9404619b842d084a05849164cd387c64794b52880709ae31b2083c6eb020d06869ec8a32820f01043cb90110e2a4bdc083802326b2249c0d092b700120b8c1a88cd2a56f))) (q (q (ReplayFast.packedGroup 6 0x54ee19a81b306352b8e1718ae2895712ac4f454af866a52ba255c107114e081ca1586ef095620242e685cb09ae4e746c88d252a6b29bc19a83b12ab54e765298a452bba31aa6c8c929273a192c52493cd107636441bc833506294e7649489e513be4e746358731033a547681d8b1321c924a64fa89fb13e649444f744ab808254744394207820e081c3b281992d62041c10384ab14ca295c5268a5f0ee624a42e544ab820e081ca1584ab20b71ee4019823c8957041c45382070eca06643778041047a0f9c439880928aa0de42e685770ade04d42dd88ed066a108c1058312840f081c2e685b3047a04d4255420793d2010408386ef2856229ca8e820714a629144fb8731107240ec2e685cb06f2272426b833522ea249c67c84b98582108a103c2070ee21ebc01c91950b9a416c07b80ed09ae1c1c387800f005206640d882c104e2105c25c81cf23af471c4ef44b9a3ae12e42b7420790e6201c404823d232a1734766813501ee03b426b800f005255141189577058209bc1038422aa3b49ec453550d87ce00e2a4ac13d0b991f9e1f287e6a85727a4083942b292a0104443944527c6172c26394c71072282c1bf89f6a98f20e466886fb0ee627ec8cd8a0ea92b5254083942b288a52964f494a1abb220da9ebd3d714c95256083942b0eca0664a28c03506d550ce2e685b31b8e15c2944d56f1b22491ca5889bd13de27b4944827aa8572a54020541190ee4e3a9f6c7a507ca21c2083c6dd020d4f66a7e8766a77f1984b1652d3943a542cb5c52bfa72626ea95bc429084a0cdc67c85cca4af0de401c84292b9a10928eec4cf005143be1968c091cbe3a2c743819f1d5d1a2e345953b0b9943964e085d7138942ae753940a9e6f17342bb8f2f827e371a727c661286a36e638a91010d3534c656687a507d24fdca284c5789ba5cda577c747186124c66a9962c8fdb205c67d425b86fe466c1ad871d1e5d041e4f389df0082096c08389310c022f7c3f683e318ae278a3f6c04104b624c43f6810727c6278c37588850c0242ac62b89e90c02463c60b819d06f258d42e5840b098e2bf44ed877110d62024189953318722bba498c25b17be096c020893107c61fb408393e313c61bac4f48513231e36e465482d305c22bbc2ae880498af221487289e89263096c5ef87ed0082096c44290ab020e4f8c6988a1f145e297c51d91a92ace27e4696854f106e11547bd902f0e7a0b6cb8b47ed93be010412d88851262096c0208f370fda22149c7810727c6315c4f4804107c6221460b83791c9e4396b0d877110e13cde020825b110a4e3c4f4804104b6221408393e318ae1fb460b8f3706f2393e30a86170072010444283e5057e393c21284291bca03242bb4f37ac361dc4788cbb906d50d8e1938d8a84b7010412d836323b918ae278825502224174786855d2e65096e3f6862b0082096c98389df1a634b4c4f449318c0244ca315c7ed06c64e3c12d862b05c2041c9f186eb13be315c53e8351238a27a23f6c10713c518ae020836323ba096c1b186eb1e221fb402090ab020e4f8c3e08d31126218ac5264f11a60e0102315cdfb126257f452b8a13144a29044e88a33136e3cdc22a854f0f6e4e8486e8b2700ce158c037862a9a634c1c9df4c438222303612a8f0c8fdb01043f6860100821fb42f486eb06c642ac9c7855b020e30348728a4c981b041c0208363271e1bac855855b0fda17a469893e30f8230346218a09146e271c546871d0e5e0664b8c8fc51321310e6218ca88fdb1bac1b1938f04b6041c92b436384b60d4c08393e30f82010443b888321de17a43088861256e0bb417083630dd61fb47888a57149a284c5128a4114663cdc4db91170a9e3a3419693a1164e4afc55895c52d594afe39589489e23144c52289ad1436282451b950714564f349d0854f234e189c41d8837164e13ac12c97108a2732a46dc8c170e4e463c2788379022209541b78c05043e251c37e85130e051fb69f18a4714a2297c5068a3b143e26c451791a91a5a153c7888c3c86c70b84020885b10c2185c30a87e303321fb4406950d089600e428186eb124e457c1158362a56f010487786110bd221dc441810727c61f0495f86eb1bf64efc4988a57149a284c5128a4113a228cc79b89b72bfa153c86e87b7164e5282498d2b7279a24c29dfca5f139628348d48bfca57f010487786110bd221dc083855b0dd6277c872cd3121ca27a4621d3e31886305c2788111182e463c12a8c432d2e23244e18939130134c66fd93e3148e294452f89cb141a26c45178c431e4a2a340d4910f0e7634c2877c04104b6041c95f90ef13c6277c020887713d2010444192d3abb232a2877c2e10dd61f8c0cc887714fa43ba95fc041020e096c43b86eb24ad4ade393918f277a2bbc92f89c4a4af278c1a989df21ca27a42e584c727c6310c6068c170e4e463cb0d84f102221c0c12a9256a1cb439449851a9aa4e297a872cca913d124c65268a0917fa271a12dc04104b646a4498860107e124c6020825b2352041c37592b70bd218449c793e30f82439495f8dfb27c627d44fb89f913da27cc4f889ef280e24c44d189bd2a3a445c60d8b270e564e8486e85632e214afe4dd82d5257e286c61c8a2aa57f0b549698c39257d4b4e16a8a172e0a26a295fc9a712f6280a95ccc3913b14396618932321c9) (ReplayFast.packedGroup 6 0x443608b85cc8957081c02084ab1c1721e41f844ab808212ac10383f10b9a172c42c870d09ae1c1c4068199108e0cc41698059220655bcb4a922c814b2c5c88680a5007112ae103804109562b8e43d8e0a906b0cc426b87128fcf13c441a44ab8082081c5718041040e12aca9995290fce48b64ec89e113be276c3258c388fcf54cc3f389d495c717348ca8a950b96135c1988a970e121c2c07680f1001e00e40ed8ae2a2574a7c1f64d55981226ea3f3c817280a084458b8cfb0392492c1e5803713c227744ef89d91376275c75f8e8506f6261417d8d5500ce554438e827a8957173411e91950b9603b426b8a972a89081e4f48041020e081c25587e71b72221c4ea90e70ee227942e585cd2c6a131c293811301fa002c01d84e109c6537c4f18f751a7a1c84b2181110df608946028659115142ae96392329b7327544f289e30e422b768cd89d6840f0104083820709561f9c56e8db92156221c438886b17721734b1a8dc7080a102c69f50ab820e1f9c4f285cb098e27844f186530e42531a6dcc9d50d1a42ac4038df91b7142ae4358873110e0f2ca5b90ab139634f44e650e7806a00cc3dc50e59f861732727c03528dd35a6443912a8fcf01043f387af0956081c3308d790d1a00e46b48f2f0d36097c0dc8aa91b211f9e25582070fce393c4f447e78d1a00cc3f387511e5d393e02084ab040e35e4727880921ca1c7434790070b9a371c08981172c6a0c6444387f8a1cb198438984d709be41eea8285cc9c9f010425582070cc2041c56e868d10d621cc44383cb1c9e1c7483d9195101a173402c94b8a0f70f144fd89a3137a27b41c78e3aa0b71eb46b94f2fa68e172a56ec6e5040d12ae56e8107095625de4bb89e89b7f01542e644ab8956041c56e8f2f0f7200cc6df4f2fa58e12aa6dfc2070d1a0daa56ec9e91e5e081c37284ab00821ebc3d686610d1a041c82d885910ca00e46b4869b22024d3c5548add0376364256ecdf915ba36fa82dc207095601043d787ad0cc21a3401c8d690d364404554905a95bb56cc56e90e4a0b720340c68d909e5f0104103868d0cc212ac3d687af007235a434d91010e32135c79781c3124d3cbe77e968f0b9936feae59257107536e656e89ba9b2345040074d69a00e1c1c07685ce896b06fc73d44ab93d2041c25a84ab12ef5764a6f44b58082081c08384ab0dca12d44bb86610d1a35a493d887310123644ad985cb0b9a465426b8db90066371ca82871d0d1e54726dcc7e7200e03b401c4d918cc220dc41d871d06f21c4c38a87e70d36135c26f822d046e00cc4a695050052003c03d831500b60cdc0544d698956041c10380410d1a229c438886b1c9e202438e868f10724ef41bc89bb0b9a3cbc18c49778cc21374389871d294112d625a8487248635a23f3c6611b711c3e8c489dc896b010463c87e7114d12ae0208107040e1a3425588a71e6e21c2255c70f040e0104083868d24f621cc403836b0dca1a3409084b513ba3bf42e685cb0aee16ec07680f711da12ac01484fb09a6587434d44ab848e12ac0e185dd0d361c744f0892913c9256e3298dbe925326844f18773054112d677e85cd096a128c076900712ee5adcaa247e7902e1f9c67d470f840e1a34a2844ab906e1c7434d81c32901088626e895a840f27a40208107040e0884377870f258e1dc425581eb125236443d7803902ca58d26c8d3e3288a59244f149298c3a491ca83470f8082041c10382210956187437781eb10e21c3c6c889292a0d36469238929977248b2387c041040e21ac43892f7020e088401a803707da2a54a2289e327c612aca2a83792c6a17342e5840b1b8e131c69f86fb2a66444c402903b280d12ae2e695252c6a04d4a19422193d2081c08386ef03d6010411088071012205c82d84ab273a36443b888650f5a1ebc83d89290072439cafb93cd232a17342e58b6b238e03dc387819d2989439e41d883718de0de4aa08a2b1436271c61e92b700ba082c209507ba73a277c92394b12bee56cc2eb873120f53646083905b0082081c9ce82210956202440386ef10e20f2c8ca8a950b9a172c09f8dc709ae00e46c894350e3a1dbc136826f107255f418c803b296e54a4ad99288a0b7041c873943d20b60104110880721ce50f43d7803910121dc408386ef13be46542e685cb01ee03b426b870f001e00a4abb81cf2b1b471c4f0543d8082081c43892930479439e01a823c84430104103886f10d60a64963943c840f27a40208221110e081c08386ef21ce541e5298a45141627dc398919aa1cf18740f592468bf7439c2fd524793be192c21b924713ca1cc45b591d5233640ec27897131405491e21b89fb13da2a3c32589fb248e2dac41c862b23a952c621b94b0a857173431f924502d23f0a21bc8371076491c398837f141d088610381070dde07ac45383f7086e4f8ca22942b14ca295c52689ff14be28943b98b012772306c37d86fd0f921f2c28390610442114622882aca857041c21b8207095751144f1939d106e57dc9e687732c3510de4f481072856081c02084ab0f5e21643b888a707ee4e7401c81212a0e55bc21b95f7279a3dd4325873116d620e481d91d516021f24b9a81111bdd10de21b883aaadf173409e8b16aa0f56cc9238836886f0e241c388372a822924a838737119224e422d843708621a8aaa0c73113c9)) (q (ReplayFast.packedGroup 6 0x2ed44ec85d7086d3cf62eb95ca976b2eac407887d1c1a3e9c93d89e917562ed4890496f948228dc51c896f14852eae4f089e91756573a670d72114352eae4ee89e92d4a3cf4b3e96a91756175c6704bab9756289ab54c813067e17342d68fc30b315a96b3e900da01a2772b4bc3211c8d3cf679e89dc975727bc50189c105aa0f442e680e117554b4e9698a569e7b5a94b4b44b5ad3e0c5418b8f3d09695a960528c52ad2f4034b3ec0a5112e5a6cb4b8343068a2774b3e88132d1f16b4414567dacfa27a42eb968ead2f2774b4b80a5112e204c4155697814a225c418969b0b9a172cb4b94150b8a33e4b5289e8ad2f225c41896970b8a0b1c67c8bd5085a10ac08b813f078e2e241358214ad4b175c513967d058e10acb50c3cb171d5a6e44b80a5164a0ce441885cd0b965a94b50969aad4b5a7c69f96a19622135c27d8547099e1fcc3fe828d0f7d5a7e028811501155a6e69f80cb1b8e04fc2135699868e20ba670cce12b9627fa670ceeb068e3382a42ca6d14265464a424ce193d63384ae5899b14263afc4e8500d93d640344ed569790621714b47d67d1dd6501c4de8bff130d59f677589ee9047349406b41c9892612fa052c82303920294b21c87507e158d64f88a29140a3afc4c6563394123e744d25621938e1c7c4e54207840e267a052c1c90dc202925f6c84517da3fea052c1c910460294b10888b108a21041379629077e046cb1a5629908a2ce457885caac43072437680a52979587e50489f5138e293c51b8f151321587677589f6abd737cc52740a583921bb405289e0962f5adc19840a58392208cae880a513ca57b4afe95eb10262c5c2d685cb0b2a111c291951389c20094a8955fd911616fc42297231ff557b64468b9ea57309b446f92b9062502960e488232ba2029489a92b111162794af5c9d513ba275c4f589db0ef617b442a55d191124c92991d32310894ae6029808a904727840e486e113d2277c95c882303921bb44f28731137631644d055cfaa3e277aae6d5bd14cd571e14a81e8ab8b29943bd8a6cab5729243bd8a4eab37192c4ef557d93fe29b4520899b14262744a8c8ebea04727a47e389de9047408c4114daf8cca36ba619c3391941208e61981c9257216e4411956f8eca55ae0cc856eaa8f54043b98a6090474ae40e49547033211a422f876f04de09b462f800f05c636c4411915aaa8f0724a92c5b90add54762da856ea69325b4a5d50abae4e109a619cc3320471b840e440a58392204c2d685950906121cb928b172b9e36c440685cb014a0794027870d0e2257ac1f7829b05a233c61328267063130ce4f4951d257254946788c3313bd33c60e4880f207e21fc855886a9867072437692b92a4a54740e48c332a8e33c2619c5bf11320ce4811972310125b0c588802326920c4c1328425085a529c0b681650116371c0058c32aa4b277ca8e81c90b7e5494407903f10fe408c43587af07da04e4b1a5525a572547eaa389eaaa3b27a495c951d288a5282a8ec9d513be4ae4a8e81c913d6547c4f2873115b9547e40788811c1a492c435551da5725552a83ca49148e28dc9088a2aaa0b06240074f459e8a26a2a27c813289e1732a6fc1570171531694a89d2a8df287c3c28a26a8a3133c2e552b98dce0722925c7ad24f536468738bb899f746546c8490180de258a345c901035912ae40b8e4f19f507260e489e6840f31244df41c9840e010408384ab2496530434681c90ee2439c1b594df07e217342e58859098e149c95c94510d16211c38e89e30df6194c911d22313c91a2e2e584c72b4a203432489d50d1627644f1870513b60d6461c54518b9651442e652b9820e12ac0e490e70082492c346836b2572300aa01ca53281e296c98c89cca573172c29385cd21ce5142601d53313b6278c95c885d8ca6278237cc9cb18122832343c9af1362194c4d389a900d2267a121c52709c107261038041020e12ac92594c10d1a07241f885cd0b96537c34386f9100e202442e8c03107e045c1dd8ffb0d360b4496584cf03760794121829b2ad5300e4238b510d1e53125afc5772ce22d445af88468df3172c26385cd01c25304346887307964a7c79b868b05a65694423871d13b627544f1836113ca27644ad8c39135e282c37c8c488d17203434583792cf51a1e2e585cd07e2530434696950d0e201c404885d18060094011811701da03c416888470d1e51bc270803728062a4aa37c00d2a3e589a601cb51108e1a6c13583be8d0f173407085cb298221cc1e5929f1c9e1a1c406805919260bac0128c029c77009427046878c921a1c42383792a0a51bc1ae82d5133e38ec4df550593f6268c71d89eca9bf1b9492554c5822a0c62a5cc00d0cc6321a0e4c0412982205c67d81c90b9a172c7279450a96321ec1f85451902e51427d8d0a11f6151bea078e111399514658b924500aa0094966848309c150f65078c77141150ce4fa8c7713f5492e08384ab0b96131c4f189e513c2492c4ef5405945628c495b9162a5ef256c4f052b7945a1dcc518528999be211a0e4c817039233ea92bd01918ed477e4e3911323be2732925c77322c5491e17c89ba9aab26642e684b584d6045c01444ab840e041c25586ef00825304330874d0d1a1a6c0ce895f13aa35544eb44ab840e0104255868d0e9a198425a94c10d3607044cc922d877e) (ReplayFast.packedGroup 6 0x5c0c4c24c6398c627526bfc6610e8a50d2631d0ed0bd2318caa64caba90a2902631d0ed2e8e2764655887d0c2e18544078c6313ae203c1bd8069145200e44c690cf079635fa631ca411426266c01c837b1afe1e946314cab8dce171465557479dce2752b9fcead04f53b9e77389d8ae7713fc2a65737858206fc7b1573588d600a2b99c74511061e5c2a587f2ae5f01bc2ec8566ae43380cb898ab11cc201bc2b357138e6a06ac58a48c78f1a231a8a8cf7522a1442600b9108a877212ca1d57118e3e46ea82dc0f720b5410e82181caaa571874031415987660562849c2d92125533e3e0952a9d970c8476548af8a3222ba689c6631a254e0e40c93829ac3358401451098b76442282dd05b299d5a0e8ba89baa08734848214ea190963a82990c6392641474e1ef91d2ac470b84b11563985ce58e2a2bc13d28ad54bea97856ea3f719ac8fd5253912e494a0acc02302b13f961708fe482070bb4081477f8cae1dfa934c63b24d14c6e1ef931aab4b5a0c6fc544985ce51229d0c65327414b0e00692c2aa8f18442e550938aa6424a72bc3531cad327e3d78c9e9ad318346b4552b8d3e551a9fbd3f715a9512e16a944aa9ef051ca7b53e585c64f92545c81915154a6e32f929aa54b20549524b2390322c8a208c411173d2f764498bdc9bbb19bc6ee53ed910a4fb23a0c6011c1513962728740a55b00dc956506189ca4182894c81522513e8e32f8fa286cb0d94ad2551f95623014541877f11513d8e1a09166958b301475788a90bde54aa311cf6308b5019639a8001007a158c2f78ac500ca0f3415187cf0c461002744c3cf1d1111de604819d06463a2c16a837b05f601bc03390a108ee28ac7628a2f1c22319455585510abe428c4568941150610ec299862688ef4bb413d81a30e663abc602877d08ee22a2762c74d1d893ec6191837b143a287ca098c65155611ec7d853c98bde0544314477f8efe075435250a18efe428435250ed80ae279a4b1c0670a9e380c97681a312c643b29dfc3d30f22215a82ac5ed1a2139be2ab8c0906f60b541918e6f25da068c61388dd122e4f240394b4b8e8a4efa205c03f2819015e052840b20aa547cb888b4b00ae5a6c40985ad105e172c8a792410786131202bd0550816547c05297111696204cb8885ad0b3220bc2e5924100ae0f0c74880c521c9015e40986610e9a3c144068057031a0baab88c88b07e15a3e3bd8ce2a6db19843a68695089e4ac4b8897132d1e3a9476b877b07a24db451c571393de27c44c38b5b13795a3e9588ce296975a3c5a5840b2a3e4ac482a9712ae3331ec0348a04ae272754ad1943aae2350644fd569b8cc21d344af8696ad1f2d2c4f54d558d2a1a5c2358d54acff4f8c402551fa0aa102c5a5951f111a58d6b3f89eaac53256c4f155fd89f61da2a0cca0f07a25062ac0c99d13a65c0c50a522dabfa2114420826f2c5248b2a8fc3f1081550ae44491b6a4c3222421b5055881622241f84c03ac6a270a5a5d643081510de3ab88408817029421b840b1026300c2d48b4b105220bc44a9261067a415433097251019415682a89e8a4c3102c4098c030b52166421b80a5105222545a5951f24c25604330880d00ae0bac0c68699092a50aaac0c9e92cfe274c500947f2075300e60196fd081656041a183392979560640980a511025a3aabfd6ed13a9344e34a8d1308994cfe8ae81c1043a086415d81e89807102c6c4843688170294abf840b0672300c44c933ea6a75a7c2e64c0393b6300c9399352984f155c613515d837645729a9c0a52afe102c19c8bb513d5018603088a8a497070496d92338d3242de230912498070294abf840b06725a6c5dac80f216d2d367138994881755fc21b8b4d13aa102c5da89eb014a22648648beb86864cfa205cbb5014a2264407903f10d620ac205924b246614843214bb5814a300c71586610e8a4efc34a85bf0a963fc48fb9352969b27a45da8b4d17d627cc4f88e5514012fae4ed8bb5169a2fac939c9dd1cab56046164beb9486289c76f89d297ab17149394b4d976a55fc21b80a5101e2204706886b10562d345f583e524960d1400c87b91376148425f844f13b627645ad8e54976b55fc21b80a5176a501c5ea89e0a80f19843a28695297a47de44b90d5058e12a43fe4bd5aa662f54a038e2713f12f5605284372afe2ed45ea85c523ed2f567758897169a0b1c1a188070b9617345ea8cf9196a10b434a81170ecd2ed644b880f176a3832b82c5c32e0955fe4ea89d72dfa5c44b3e89eb13c255fc63d5711814a21fc40790ccae0b0d1c418570386f60b547cd56fdadee27a238cd58522021c62b7bc9d52de32764b76c9dd0bae2d644eb56d9adaa5b6479e8a07138a2eac52156d9931e332c4c456d59432280c51389c11e2a262ab66c33f1de95b16076811ead872794b5cc9e3230a2772b5bce4f10e55aa608f813902e95a9694983ec886f10dc4f4567d8b7e5a5aa8fc8130b521664930887f245138ae44c85c31c5510de4ef843713c144eea078fc71d7510de21b85bf2cfa44ec43f951ea27759f4052882913ca203c89d43c5aa820f12b3ec4372cfa5a5e44a854b0c7959f62df8436a67f16fc4184bb59f4e49ea5d5c3d12d2d12d625a85cc886f27a421b8bb517560c7419c83432bb24cfa5d5cbab101e10dc44080a5105510de4f489df13ba)))) (q (q (q (ReplayFast.packedGroup 6 0x58ba9aac81d15be4b7c990c889226d3bbe2eb93211dde2e3a991c2e91aae3fac91c805aa643423c7718b8f185a0a145d952df937627a44ec9209a4122772939c853109e0f2c3b88df0a413423c4eb4d198dce34628bcc80f103e21f47d392df10fa207ca238e0ca04716fc37088309d6f015c300902313c257b475b5123ae3e28aa670cce1144d408e02b85ff2045215642a89d4a0471b9c88048559376215489180570bd2508c811512380ae17fc36d9101912a16fc2a58831229e45c2811c0570c0227aa5e1c5bf12d521564f089bb00ae18042f48bc32ba2222c89a89eb2a0221544eb4bc380ae18045e18eb69eb354f45044eb793ca408c4f54bc380ae17fc30189d7007227a48cd871d1785375e2eb9179216935c62309122986707048ae8bb498631d344af963b2d352ed610e8219051207a25a6c877264630c256fcadf13cd2bee3308eb695bf278457d8b4d18665d2c4f48b4d15f630cc6b88adf176a015c6da974b1b66194c32495cf1bae505451788370e3a1c548808f049baf375c4ee4e558626070c99c4dd780ae36d46d983390dc2457472a8a612496365c6eb8d590c362c440a3813b08452b7e5a68afb186635c47ac864b0ffe277c19c920913ba175c910837915be34fa896cf2113d53d665da864b0672192402b941314361d145a586db0d2a186c2358147162244b25dac64b06723d645da4d719866015c4e489bd138627149908653139635c44e98ed7185935c640786150c2e22049ba4c33a80e276c6198d71215749cc4f54d71abda27a437389d92856015c6198db307ea186c296851f0a52225c19c8b251a7235c43f98809058a41d48a693550a020de48558028a857276444b95ed0672015c0a3813b084e0de44f49355a4422772619c0570c2a185c4408c33101e0ce401c83e510da0a3421584250b8a4d52a03c9c313824fe62a793bbaa662012990d71928552bee4f08afb13a92fb6acf89ea95f72d344ec8afb17da2794b4789ea97db2bec407932110ea26ec89a8bed1a52275c4f289e313be268438f94d89a530cf46945321adda27a257dc0570bd22bec99095d12dd2274a990d6f113d12bee57d95d113752bee02b86e713d2185430b887d101e2bec716803895f72bec1f6828b21da1c743fa50eda3364eec41b4d47a2c6306c2644b4d93ce10568768b4d082a351c4ea51b78e9a21026a3c6010bfe351c4f588990b7e4fe46f9913b86861bb44184d478c0217a41768d4711162114420826f077e046c8db913b2846296289dc64b0ca644ea8dbd261236e4f8a89dd13b11162fac990874d13c54c86ad58855141144ee527874d14c1351e30085e91a8e2964ad788529a8f17a430085ff0c06351ca1189ea9dff03c408f4d478ca6566c5ed871d0e8a297c8cd8a0c97b72f0c01c4415882a2874516806913ed10568768b4d0c0217fc30185e9082a280401c8bdb27f2351a5edca0105da2f6c4458841108a09bc1df811b111628045f58d4697b72f6c6a3cc6713f52f6e4f689ff17861c745464415a1da2d3430085e917b6222c420884504de3bfca6992b117be2ce4afe850109fe17fc2df864728b6105441886ed26421744249800b1a8d3bfe77f89d91c223aec2a7940f140a1dec42a4fef869220c277fc88b108a0bb4420826f077e046c5f5c5bf1fdd2f6e8768b4d13d217fc30085e917b6276444c940722762fac77f8d2b0dc257aa77fc6ed1dfd2fae44c8e2b17d63bfe1c282d505da37cc77f513b85aa44ec402540797b64fe683a86e718c716fc2a590d5003245c25edcbdb00d228d47288a0497872254373854b17852f6e5018e51144d2d368768bdb13c217a4176864b0ca6318c5a6974b27f228044fa89f9109e1dec4fd86db280d4fe6ac093f9146556066318b4d2b0227642f4961f24e6290ab0fcedf14da5714427558185da50ae3738eeb1a73225c1a182c71ae2186c0a38d38969b2d344ea536d8e9a3b14655d1010e292d3663182ed28563bac3ff96d50ca6192c4008cab290a0bb477595812c3e1b8c9b68a0d2e062d32a15cc6319564984a1593e299570bb4775948505da5b6465556d593de3baca4296d498c7194c40786150c2e318c44097492e8e5d2ea6992b127c55d269ba89f8ae8f203c440865300720f9443687af14be46a46375375a46a00e2631c6170c2a318c43a880f0ca6192401c959b13c61d343d7943510d9318e4ec89e913ba0bb479e4bdb93c243b42f48c632e922f6c9ba8a3518ce28c29bac9d500d227625edc6170c2a5d249ba974713e200e4ba68881130e5d3cba58bdb02e15d3ead98c00ae8f5d2430a861726ea5d34ba3523587ca48d2ba3c8810c2e1854ba38bdb1bca00e4ba5d21b2562534c440880f07ca21b41468429167213ec2e88c5b22054dd6440880f13de00e41f2886d051a1ebc9ba94d324362f6c50d871d2e9605c4ba6c3450b8a3282ba5c42b068631644d35375943e28849ba8a24ae935d244ea5075868a171483a574997be2764ba3c9dd1dbe27a2b8cc6150c2e506601c880f07ca38b643e87a510d9318e4ea90ed18c627641768e2d1dd65064a42c5c5002e1bb46fa861b028a04ec68d541985da5604a0c877b2e3138b68768c632e8e185430b948513ae38b440789e910ea3af2716c80f13d221d44f28d2b0072277c4d08e2d18b20f2c38f886d0f5e278aa42c9d913ae) (ReplayFast.packedGroup 6 0x353c85782e1067a5a2c49892812d5e4f548b0874909ae5342b57c0fb05c24cd4b5783111aae420ab57c0fb00b6373c56a533580ee027c02d4931903a2b7c3e68d4f215e24c400750af8f3608e49d5493189be1f346a7881d15be3b3401c83f312620094b654d4f9a9e2074ad78ade9a9f2a0440e8adf0f9a0b846a788070cda19bc6b0896f1146003c67080fb1a524cd44f48f990bae42bc9f287f116da36cc6ab83f2a7cb03ec170915f061e135c02d8dcf0ba542be9c2805d18793e66b5581c704d645526b0c3ab1f3235826a7ca81103a2b7c3e682e11a9e08ec857819b27ca079c14a829717414f9640e8adf05c24f541d383a9157a36d48414ce199c22872857c81d15be1f345408d4f215e08ec0d981b72d5e4a6438e84fb160e36d42e780f9210e404468550af8476002417083ab1a0e4f941ba80f3152e5754a7496ae9a9f207456f87cd05c2353cba390af06260c6419f969f06ea2db411c929f07e542be8af83a709ae5ba400780fb15e6174c85787bcae8f207456f82e12e8e071cb55826d04d653a41b75747903a2b7c17081bd2dd2003c07d8af3210642bc30d87bd1aae5c7e26b915e95e72bcc3b756e989be5a6c3b78501232a3b34b6ccdd10c355a6e26f8c689a9f0b841d591351a9e0c4c410880c9a9f0b84b4d81c704da53a46a7569b837a35865d287531ac156ee30b8ad699e71d646744a819502207456f8e312b765a6c37086650cc6207456f87cd15da33ccb6c833f2cea009c8c08ad50a4a1382b6cc663103a2b7c9c2916100ee2b542358dcd0d3a13fc8a64cf381f6203c170833d19e62b5430a861710c200e41bb8287051e0852b4dd5bb0cca207456f87cd150238c457681c3101e207456f82e101f62b54b1186170622016cb6680a8ab77207456f87cd2b762a02a17c02500461daa718c80f1c612a0640e8adf0f9a0b84540969b0db65ba4b6c942f0cca2bb407d96751fd61d6c0e183a7253e53ec940567585c22b5407d8dcf2c460c3c02d542fae3259d400681bb161600941d480f325322db411a83f3006a1384a175675ae3259d4b7857198046070c58556f1a2be00a40799622adb35ba43e68a812d361b6c40e8adf22ba5bc4b3a86632db211ac2a381c1229a373456b56f185c2457c8b0831503865a7cb1156758eb259d2b74d69b103a2b7c3e6963b0eb21b6c19f915d2cea201cb6656758d2a13e4b3a56d9a2c25b563ac846b19895a6e540969993d62774b47c5ed1b8942aea6e91889503207456f87cd05c2198485586db26aa1d1481a869703765a3cb65915f15020fcc6ab8ad6ad1f135cb3ac4652c1158ee19f94da91cf19843a784d718d1133626688e6aa7b1b8c19e92daa9b70b848af9161062a070c040802897f72fec75190aca93f527c34e50ad87562e945a887610ec603cc94c8b611fca08d456c83f29d471d345d2483d8d36066434b47cd93b620f44f0462587fa10041bc86250f9a211a41ec9dd103a2b7c41e90ad29b62764a9e8a131d46203c8bc8e31141e1dcc5064ea38ce628543c28ea3141a19846eb553d93b254f4b0fd08f137554f640e8adf107a42b44f494dba4c22feca6d8a672c3e5402a6dcbfb2c3e533a856c9d9107a207456f953d140e58ec50985d7185a28544078e31141a45e4a6d4e318cc2300457486150f5a088426e886b160e38c438d4c01993e42b4600563b940e2fec6168a14ac3f1d3433086e12bdb1a54235930caa7b54f44ee55e59fd608fa3e3c71d0c4a211c1bc87c6aa7b26ec41e89d9103a2b7c9268bfb211e27a245dc4792ce9004e45d8c05002606940fc54cd8bda27aa9aac6db15f5493661689ea9ddf03cc1bb4d9da6ea00e2630c0390c2e0fac4374c01a85600e25fdc875261120f64ef883d13ad054e2ec81530c5120f64ed883d13c122f60a8862c907b27744ec88bd107a27ac494c5ed0ef6445c77748bda6aa279241ec9bb107a207456f887510820e0c38e935513ae27744ed89d927c60d4c4f289e110ea22f44948c610a6614d42a786250c3e1764422837917f61dcc3e58581055257925fdc9b1063e2fea494c80f27924934600838b071a24a2630cca70f921dcc4d84c0198c20aa415182ab1b3a26c245ec875180217542ec884506f207ac40786ed1a5620ac18e8c61055226140368157156222f400a80b8980334ac9e48c009b3b1dcca9e87c8980330044ca87730f961f2415482a32a7920f69aa881d15be20f44e489c1138a271c4e889cd1f8e274cad785d7299920f69aa881d15be0d4c6ce883d2bd7295c97e8a6c9b3b4d5440e8adf06a636745198a4114ae28945098a4d14ca153c32595af14be51143b98e750f961f2415482a30a6654f42f791170b025796466802108f2244c4a784c90dfe573e7f386a4aa7b153cb978deea1e30faca154d9da6aa207456f953d14124f34ad78d9d21e156be54a958195d250ac842c039193f327c17480fb210954f69aa89e50e624ef2a2dc0330c2e501c56b54478b8a50c63769698a85700cc30b80f915aa50e4007940789be579264fc7af0472327c33693bf89be1c6a87ad439001d236632586a511b23dae32586a31cea11e422c4eef8a9e160423d90f5277e43dc4688f6b180920f64b7883d2862175c7778bfd14113bbe2eb8eef17fa282a777ceef2e3d20f64b78a27142a293c53385d7071e1cc441e53758c2e)) (q (ReplayFast.packedGroup 6 0x30d61a1889719e92d5e0f4821a812302449ce430d8dd23412048c0910dce0db42d68813264220bc5ab82e1229e0cfc406830d088a121c2418c3521fa5bec4f486710c2600e40c78cc506f25aba662c2e12baa03cc93b4c3585c22034479800f01f64cd430992d90072016c1879276861b0cfc17085ad102636bc33190fd001e183c30980fb007249dc8af830d2da92d5e048836d0b5a204c373882f16ae0d247c88cc513d650b42d688130dce20bc91f85990b2a031424384831d22151c61a4cc5a6421b9c2d688132112183c3098cc526aa003c33184611c794d56332921c998b0ba407d80a10072016c03a876724ee584c8c08cb5198949deb848374a11316642ca80a109062bb493b4f9186da16b440980910dce20bc5ab834926aa23cc7c885e92112003cba389eaa11319b426f93ad0f3642227c8d23f1f2216626a7d71f0e2d2d5e4f58b572d360db440980910dd216b459b8d05198e222487e89dd0bd2353c4ec85d72c3e28246548a0c96af0db440980910dd216b468288f316ae17a43098d092e8f4cdca144d09801e029c6844b5796ae2b5ab57c83b107246a439393ccad430af410d554f8bae553c4eb48f385ce23cab4dc9eb06da02443748d05102616b49aa942d21f902e603680b888b7008449e845aa6ab204c9aa8bb108c22b02aa7cbfd1375509e26184c109fa1532048c091273b553c02b4f9b93e62864503898f138a0dec7cd4d05868e341274bd39d14ad2c5e3258b150d021c742278b1681230db42d680910fe24eac04888a306da204c74b409186da16b43f8836d10260244aaa90fc9d973b2c4cb50fda1ca1662222c4c1088a48ba048c7f101220db4a1388132d4257ac17083ab2d3643f418955ebabd6277ab50c9df067e57aab4dc3ab1b4557ae4dd95fb13c5509e1b68cfd868e1bb46824bfbac4227322d8c9df13c61c7c4f24091a84e33f4332866310162fec3f8836d0b62003c07d8ad52302183c2c584e100b6009404855ab823a0242a13c36d10261fc467e86630cca003ca1395558bd256d44f554d39376275c4ee923b1309509e6df859899fb0db42d6836d1026203417482e70fe233f4718c5e91b8a27aa67ec81319fa003a6c1c4470b952d5e2ca8599088e3f0c2e947f193b21fc4336866f001e27ac56a85e92b3d1fc66c187f110660db44098b571c6249de90e800e839b09ac0e64e319b061fc4419896f2d361c748c44b57a85203ec5ab8e3115a9452e13783c89c63184c01c8239286a45541378af28fe30db44f48e3110162a9c07d914b16ae0dd4a1387f0a2f31bb44144383870621028a5d6af261538c6409880d1bb70b9c174800f09be080c7fa8a969b070db44098bb105d20b9c00784df0cc231a454085d088cb119434a436d86da276a3e6cd832d550db61b6881d15be45e44f087cd1c6227723e6c9d913ba0db43e68bdf103a2b7c4f494cd112e1b9c6ed914b1055376e40488070bae27ac616877124ee0b146ed80252d425b928fbcce12bba30f2650ca4f2b5630b21b6c7cd103a2b7c8fb836d101e22041f1886f1b2221b430a87b9051a30ac4ec89dd194227a48a5c5d72295328644083e31942109421583a30b8a05c2615c8811ad90db61b691f729a651144b78ce1231230aaa69c7cd103a2b7c9d8c88d1ad947de40e8adf2b5e0db43e692b118563bd64f5955513c130aeaf5836d93b21f34a69881d15be0db419c82e1073e0c544f4805d185627725a5c3e107be00e426e85d086db207456f836d22f21f341b6881d15be2d2c4ee89e11c63278c82a89ea96971b6c3308b4b26aa1d1481a86971c62253467984612626455401c800f07c24ec2718c6db23ed0db64ec89dd0f9a534c1b690ab13d1215ea808c2c86db207456f8e3113b227ac4ee87cd103a2b7ca1d83cb06da4ec4540943886db1f34330885728760f2c40e8adf11ce4c4cb6082e923121c741b6800e950303cc8034931868a3bd242bc7cd29a627a21b6c4df06da36d438947cd93b6276454087cd10ae574449896e993d25b9e4ee96d993be462439389e2963f13242728b1e9a9f5184427485793b22794498881d15be1f3442b8d4f29a327744f490af17f2278aa42ca45141226b4a6c8a46a7cb28dc6158a4c9a9f0eac43a884490af24c454093ab13d62a046a787cd103a2b7c1d589dd126200241708ba519be57540c58d070796215a6a7c9311502353c9d5d44512de33848c489e8a15f175c4f44d4f92622a0440e8adf0f9a0b841d58d4f189e4eac85748578bda215a9eaca37147a28ecb8889aaa75724c45408d4f0ce2207456f87cd07560b8419e93d5062a06f4b119647290a5a7a6a7c81d15be1f341d5893105c2353c07d9155101a588c7f2825f108620841894d4f903a2b7c3e683ab12622a041708d4f215f42bc07995d521fb071c1368ba490af540442b50af85c2588c1ba802700465aacac74d4f903a2b7c1d582e127aa06f4b789623174a140427d80f90b965b640074931903a2b7c3e68d4f192a45e44984c9585c219bc11d90af27561e6401c80f906ea43f48af49318f9a207456f82e11262201cb7393351b66207456f87cd05c224c440396e725024cd40a38c9523014cd607d87f12e3e174a498c7cd1a9e2a0440e8adf05c242bca68893101f64a047cc93352dd24f9494f8b6cadd34584b57c4d72301534640e8adf0f9a) (ReplayFast.packedGroup 6 0x465400794d51be1361e5d080569a9f12149614d1d8eea287a631c6bd03c20644b064bdb905e129410d4ba195aa3f02583ca1b1456293c9e88f4e93371b0455686ba91cf0b8457f4855888e003a3cdc5270a461aea30cc6bd0a561b021b6c5cd01e62d44af6420f88d64c2a02bc20f06da180402b903f10fe16fc3cd8ae88b5322543749704841f0db406992d7041d1056173919106de0ddc1339452841f0db406985fd00ae186467e85fd0b52204c84490fc81a70db440e80d3082a21544dd88990672408c75b40d386da034c10790750dce318c2ff9252841f0db406988990b7e44ec10782e11b0e0e7c19c931b269e408c21683152d5605b4b4f8374841f0db406988990b7e083c1f083df007217fc3cdc53f0c79083e06993b1041e33f21b3d42d1335083e1b680d3113216fc89d86e11c5620a400c8809041e17fc30191710a8a18e4989842906de0a1c01c420f8b7e226437088291012201c89d9723262617341b780f3129a00a4b298f0481a70db42df8367112a1b9c2a5820f01a644042ff9696841f1f9430181390c89034e3cd836d0b7e0d9c37388951052202441893030a96239cb3e85ff0c0645c406986e7041e00e43fd87fd0526400c8a5836e91cf2254b3e85ff0c062f6c3b380f317d6046c1b8479b86da0d9c37388950a961e6cb3e86030fcb421cb8483f28f370db42df83670dce2254418854b174259f42ff91710f36034e7f780d317d51e6e373820f00721e6c3fd436786da0d9c3f28cfd11164b9a3f2c3671bc21f941b6946f11ce50bc583915f0ed650ac1319154960f0db41b38de10fca5974473c6e105c253a4403866515da5b345e180fb2cea0e9c0e19277293d1f961b6948511ce34743f2915f0ede008c75a958e8fcb135caf09181210e0fcc58382910fc934761708d1d0cde19b400780fb266a17fc3018039210e0a446a7927691cf19844738d1d0ea24a6411c870b2bc20fca6f0cde106ce3bbcaea83ab19f93bbe6f0836706da16fc370946f1dde3f7440394e92a7a151423584c50032539c4f5553d85c2457cb1f876aa9d31a5c34a81bb038611acb7854e79fba201c370963b004a11ac55d965aa83b194c37e4fdd85c20db4b668bc32c32002407d8feb2ce93bbe47396ca9bc30d9c170836d0b7e1bb45b9833d100e20c4a9e888b19f93476a1a94e907e6180c841436786ce0f2cb2b836d29ce0d9c1e5836d13d6595433083cb2e8e50d43a8965f10a52fb67ee927686cf0db41b38bed06ce33f41b3836d11160e0c69595ea97db33f42df888b108a0ebc98585451fa50d9e1b685bf0dc251bc1b38bed00323fbc68e803722e218dc56a8eee9a3b2fb41b6946f0dc234740f390f5007217fc56a8de09a3b50741b64bed86ce1b8468e803301522fb417480fb00b656ac93b4bed95da00cc01b8bed001e076c0da944897db118491196470bd22fb2affc3911e1951f65d1800e9a3b0db4a3786e1283a43d401c85ff15aa2bb4a3e9753036a50bcb0986991a3a11acaff8028aea73334a3e5613a85e452aa3ed47d151150765d08039150317fc5404ba18c0632021b3c36d28de1b84a0e90f52c2600dc5d08eef00160ba407d92771fd60ddc1e4802509c20d9a777caed2ea60b9c11a836f06ee3bbc079914b0d2d2e8601b866104722e8414b97552ea62e8e1748ba2aeab5d546855753a8fa38f25d0c2390cc22e841749752aeab0b9c7779448aea708e43308df10e3651ac71e56138dc251bc87a81e72c255d2eacc8038ac2700e42ff8ad51bc22a0626e8a809bc32bb4b098de12e96118423586932ea6003aba5c6991c7a2534ba54de18d2a1a5c230894d1bc1584ebaa86990d2a50bcb09575588c211ac560800f1dde1a5cba9d5ff0ed53bbe4a68eef2c255076370836d0b7e005cb8283472ea600cc8bb863b15aa02aca0e5753859a07a40da8d1d220f441c10e57518a8617fc3fd840f0c855d3e10f829a86cf0d9c2e8574d990200e2ba5c2e706dd57561708b6d06de03cc07d96ab2ba95d26404880704722e82ac7c26d2b1d5d1e87a83f2ae3f09b40e5570985161feab6ad6a30b995a6e56a823504564b22b3cc9f513ee28044fd8fc713fd54e61a19538ac3f137ca7854e799fa52164458382a8df222c9844abba4462aec34a5123a24628b2a16c993132e3f1c4c84a81a32a2b54a738a810b9d50ae0e1958ea7571d448414f599eb2282a914c12507fd488e34c826d0d2943d607c967899fb27ac97e89e09903320407c8ad521e932060198035280d18664458845108235b41d7930b09fe2bc4321863d2bc2170c0b7436d86da204c0ca861100ae406c2d68c810b3211cc2438483245221d443e861900720fa464f87ed15aa1dc40079355288a029c67e939d172a488a9ced445290a292296cd69f0631186601a861907d650ac873419586da065402b85e901224ccc5f6526d94ce1cc4527518b9392274c4e8926d138d33d603682fe92630094011876e8fe30a5c38d419586da0654309860f0fe233d40489333275616b44098d8926aa24c43708d0910520ba407d80390f6b105c93b419586da16b43f88091102643f42ca8599068a41d40518487090636fc01c87b5001e0f7c11a82e706de204c416880d083606548c84f91a8de2872748c2e901f600e402d9277023a462a3f8c09106da4ccc3f84cf5a7620242662cb6b149d))) (q (q (ReplayFast.packedGroup 6 0x203c01c83e520e221bc43680190c220a3422485b9284e41048cf4c2b910230ac7334aa7954e406a85ec5b50c0240fc82f90bca0373834440880f203600e4897c615258e21aa80dc80f1102383480d912f101a0b9c66e82e300123e9c8fa83e510da0a349169237a1fe0222897d2350072185491b501b901e2204706901b101a016489782e919ba014c7d3922d9652467e2bb868d0eca0662897d23500722d5630a8b54a0e30d0c440880f07ca54e415d886f0856046c6f2501b801e117ca924fa79c1a22044078fa728313836440861707ce38327a0c2e515fd38de3d5912e97b720447a04acb911620a240fc88b245918d63cd84471335162e3d5871a8b1314a49ba852900ae20442c4887d103e467a2c4c5890a52015c408888107c6406c6bb8aca8b13015c36a85290b161854308858900ae20446318e3700160ba407d803924ee1ecc1f48c9f1aee0de45d18875050e0a3ca4287b50d7e197c5ed914520e218d28a2c33f12f941c607d82e90152016c02e92d720e2305c4f45071945e46a461e4bdb867a2f6a631c66b05ce00e457487b318c53a460ef8e3c9c6f14a42c5861500ae204401c87e58f66003c2428da48b1714a402b863915aa162c3f2866b05ce00e4a2e8b8c90ab5c9c0b947e580ae1b2456a8fc115aa015c29486390072015c007923f150d18e61f492a48b174b0c2c54635943238dc510458b8a52015c4088fc1001e162c58492a50071162e3d8848d0d751626294903f00ae180443f8b8d15d114a602b88550c6a19a433586670a5203e40a394e68a53015c29486cf0c6a19ac42a88110c72162444b8c35164a20ac4148fc10fca183c2c58e908fcb186c6d981e325d5162631c85292642015c36786350cce19ac334880b10aa20447e080fb243a00dc3d08db324ee1ed42c486bf171247f22c4c58f0b12016c187882e8f6b35f4a3840c58cbe204424585ad088a166c41780c5003118e602b85290d9e215444a87b50c724f7a3dac0571022215429486cf0c6222542ff87e50f6a00e45d1828717c51ed602b8fc10c6914a602b86d50a52015c31a86670cd619a44058855102245143079071001e16249ab80fb10521ed44175145a7e2015c31a866b0cd221546d99144a7e3015c36a863510aa17fc29488990bfa015c3358669102238ac4158829168a02a4748800e8a53015c36a85289a732bc48c0452980ae215469c93f10a52122c30d53f180ae18d4333866b0cd2202c42a9071006e003c07d921d87e653a2838d07117124cd435f5071a0e200e435f800f23fb0a3c5d15071a7e20a4ca3e4d3980ae204442a86350c6217fc333866b0cd2202c2df8829105e222c007803901f6460493b8e6909c213148a78d7c8c6b215431a860300ae47f436783650c2634e40a380f90066204490e8795287241c290ec05706ca47f431a803310aa180c30980f9028e1b3c69c946f10224874a73c0332a7951be3678811001a078c24286c0a8532fc401c46398f420afc5f18d3b0c725c028fec8550c6a0d940a380f923fa50e4a14800f05d25b9426b8ecca85347f426f8ecd0c6947f642a8635028e015c8fe8033006a1eec40882e70daa318a8fec0570daa550231ac0570daa18d2344c5c909a653b231ac0571bc2015c408885520de2c2401c94851746527c4cd8365001e51bc22388990d1210a431a88288d13015c40886890ba10d9642a85e900ae20441b286cf20de47f41738bf10072051ca148c62a647276ca0b8580a3fb015c1b288e7264221548fe80f92646003ca73805710aa0d9440886cf0bd21aeca14c7712b3947f640886cf20de2c248fe800f007252145d151fd90221b3c837800b007251bc3d0949f112a18c43fd506f8a5214b435d436580ae378402b88112852581c8fe8365006603e40078b690f765754a73906eabab50a48fe836500ae2044b03800f29ce3ad2ad5ca31281e16021b2c05710aa2044b03880d06ca563e36a805686cb2044007946f1336222c223884506ca1742a14c0571bc2015c36a9428a8df186c9b4899aa85351bc8fe885500ae2044aa0958f0c36266c584942926d1563eaa0805711ce215407c9323001e55ce26f8ecca64705140a39322aa8351bc8fe885500ae204475a9541006636cca428b0917464da2aa0d1fd10aa00e407c814729ce54f656094e9abca0ddaa73c4471d9951be02b91fd10aa20443018b092c1651bc3d582390e362e8cab9549f851a0a2435e46318c6218dc4145485851e0a4c35e546f9c6221528fec85500ae204401b96050a5214b435d86d723f9347668e8a20a8a7420ca16c2330e961c5274ece9d149d50aeaa089dea7cb1cc44ef4d878d6e1fda23ac475115135f60128d7c97432bfc02b4b0993362e2458486bc90ab361c42a8ba100ad4cd614c87baa6371dd48b14c818c9a1bea5d0c811101a0da42e6485597422b5402b86cf10223f0442a879f0d761234640800ea5af4f94515485580ae1b3c408885517e258c242acad500ae1b3c40885cb0b9a03e442a899aa5a312249684a87891a2a1a961c2e725334f7402b5253911a2d3a7eeca5f235220da782cad5232a420c1d0972c9bc30b9c9ee4c8185ce2bfa5d0c057174232046f08eef806e00d4b1385ca9903015c56a8fc100ae204464086d51d6a3ade24294f09d6b1b0435d82970f75378602b881129e1320656a80571902) (ReplayFast.packedGroup 6 0x297c5328a4114662a942ab85350869410eb938a569973121422642eb85de0bac821844f2732016465c514d8c9247fc9f14cb993be16c433e864923fe32e2821c03b001618542bb952d00a6138427184fb190e45349f19042a29b205440686492087156ca998435a88a510c402843508b224d449c904329025154a8885dd11920e1c1ca89bca0874f5c526937313a1321e733844b99aa211a175c2ef0c2e0bac227845f2bd24e6400785731b7a440c24b8cdf23f6211c9f1944285d71854495854d05de11242b78577221616eca96811d19be112c26384e1088e211c0069445190e4f8c37782eb101a216c4339043057648da821c9e1298e334a377c6ef2299321e40a8c8692570094234910a85df185c30a80390c2e18541f482ef05c224ac8af960d06de08acb78492b85c224ac1f484691b823e9e2b888d2954b299452b8a4d0ee65492469d3e313d21a264ef851313c515c67e091fe85df24ac1f485710d12234c42d8aa526260bbc07d8ace954b0094234910b01f62a9456748d38d1215c446996fb05df185430b93132c1a003c22f93e3125651141f485772216017408c80f3265a1744a7682d3098e087c1438423063a1c0c5288a3b148e297c8ea89cb27260bf412a82ee91a715c44694b2f9396273469e89d091a711a401296fb22151a262248571125651141f488a710da202434488d31f4e3fb2469c0fb01e600a4115836f04ce0a6c0e7910b089e57b2344c02508d23fb407d910a8ae324ac1f486170c2a112440a88d3114e1a242b884e1262658622b8c8a7288a009c23490432c06003c17480fb174649dc147828706f2105cbab85711396271c32695e48ae351142b886492bc915c66fc828f288a363c2b8805d05f62004af2468988be121433486c5089a0a3c344492baea60fa42248b2f10822e94423885b26160eb41d7846922160024b7d92f11746072c495828f069a278c4ef97572bf626eababc6d904295d4e1f484490ab61c743b28cdf2ea645d417091e31a0e0eac5b08915045608d407d885b0052003c40684e3085e192496e805d13c6277c33f88c3033a07ac98248c3a65e36dc22c893d11865d5600a94df93ba2614a6f89d6aea7185c30a97532d2a13849859619a3025862b4ac46909f65a542e857538016117c885574787ca1ebc438572da00e55b2b93ca53139227dc8be8a44ae4746542e585cd09ae03b46a9954499571d146558696ae13070c73d57058fda31e41f388a6ae0303dc2e956e5a0761c7438991950b9a135caa256cfad4a21c2b00c7552c013dfe4688f7ead9b2784b65d1d513bd5ade64f8accad2f21c43d19630acfb0fb4aae565f8892279ab2ec2c3037a0872623c531188d596e5288ca91489595e33281b90d2d58fe5a88029108e09ac34b563b95da2aea7d3d32d1f4d5866b06800ea65b03cc08e932cac270b0c10e826d0fed58361738039046a2ba41b7560786764b6ab02c9c9070a295aad4c4272b5210aa7d2ccdf1f494a2662d9103251236f2733c87b1ccd57b69f1867d148a29245558a46abcb20e44db55e18c22205482c49b7949a274481489b6abab197c3cd8cb50d2a50bc55d55bb8582108c0fe8270ab3b172c01b8033196a0daaab7c8150f664a94aa0c86b07ca229a959d4452a7a51546688afd256554f65328a5f22c62932a9cc88518555446a8889f2aa4b1c7c3e44a878cd22a1c01c55139f7e47faa7bc3971e1952fe2e58ad528e32054a38547d8cbe4d54911880d2c8e2afaa38c79b0cd62a4a646c161191951be1c782faa8db077c9bd47ada6260dba224c80f0b72112436a87ad0cce1e9c56486bb0d7a12140c994be8f5b1eb46f0c5b92a4a57a42b94d999b3227523d6c5b9089237843d68ad528da15baa2ec48509751eb63d684491bc2203c2dc86d50c2a185c01c87e501f6516e9cc856ea80f544c2e547ad88922b2440788f3193e0ba43d6800f159a501aa15c05305d550660ef86bea7e305541ff535780fe3f02996d27715994c8617093f3074e097c1ba52d789f654b2915c4471b4941663d896b69c2f203c43e8e169c9f05546f74c57801e19a44064b558ab215da57cc79d15f12a9e7f8942688932a9c43a89e91e6a11244078b550b7215bc227905913bd1eb630a87ad09ba315c2e9866d156d2d564798e4f193e2d5401c866d0c2a1eb462b4e4f806a516a5aacc9f2b76003c01c80fb16a9364e0d18c2699bb393c1f68b8924551126553887d089221d479a89d713d250ac600d19b13a92ca62dc8b72954f203c5948aa718023374a7b886a99bb1eb45744aa7901e11246c9932d19ba27a455389e513be1cc43fc50bf8b7a0d226c9cb29101e42fc594880f1b62337499685b910520294434856f0ae6364ca3252c392da48b66e0800e9c770cf4b704b29a65a2ca2225c5772a5a02242258e3aa3eb15cc8cfd5e90add45e63b989e09653203c59485bd22f23fe67fc856ea2f316f44148ebd2add44be346856e9653203c59490710b722a9cab78828a17b44541b95071922a21147fc96ce9653203c594880d00a601647d350418b7245e27d3d5950aed2ca64078b28889322042248fa7203718545c64fa7910211246158c4f9c1a00e2615c3e51aed1126440880f225e112480d8e0d1102203c01c92351653313c553c6e116511126440880f225e2a9c80d8c2b217a3e9c70691f51102)) (q (ReplayFast.packedGroup 6 0x57a42e685cb2a1e0bba13fcc87039a012413f83052ce21e1c05288f9100e2aec2e548f98b9a2a241b54787902a2c3432f8daf197231fa182c305089209fca2281cd190e29f402485cb0b9a37041b58f371eb615dc2639241006a2a2487388711012229c3c3945506f223e492486ee91f30cd4a9a83130366585a3c3ca5f14ca256c52b4305902a09fca2281cd190e29f402484490b9617346e08f370aee131c67c8fc110de21cc40688a70ee20c141848423053a54f43e58a5b2c36292213fcc8705da073402484490b9a52c41b585cb1b82567409084c71a262a24403880916be45344ef89e30b62320433f8703033a087c13f81eb27964c14b0b8ffa84ff1c0c13f817b049227840d6878711a223e2689c5cb098e15dc79b8dc1102a3f044398b5f101a1dc418488470e3a32064ef8c8113c5321e643846d2b0d32c6365865f2445321e02482ce9513439c09f88728d070d046bd42cf9f8a3cca0e6c049059e0734236868315aa0b842e585cd0aee03e46438027074e2fcc54491e4990f29bc27d9645118306ec8a342cfacbe073402488c1190e1d94234915f08be0b8422485cb2946584464984e10a4e08bc0db8cb106de09c48b0880707c6344c1674c87839a2304234845f089e01245d285cb29461c7427085270a4647ecb664bf387d25c1a460c8c10eca112402481cd17e629f417085cb0b9a370492080f9190e009c1d38c932c4e003c12184e1045e06dc658852322c209c440386ef1a270804abb4c93ad364262643c5cd01f2172c92085771eb6370453e82e1089229bc26797450dde4b2457480392c1a076c0d9969b073e066c453880710dd23062248049039a29f4170914d05da1734a5883ab174a15dc2e580f9265e1c74afe826304da0174123836f260a0fa40f5962713be48b433f8177035a23fc460975497e70b848ff866b0cd248b211ac7b10071073602481cd08da08d2544c03708da2bb45449223037208bc17393b68d0711b440a86cb28f908d62e68ad501e6442a0e6c0490b9a03cc2e58ad50892442c22794a32c2232d43f7822f05ce00dc29191fb046a32c4a228807039a55dc0e795ec839b5114173914d279606740e6868306de0f8c9ce423595aa1734079910b29460b9c8a6844f12564c2c423871d27c10126b2f804908da15dc11a843517e654b42638b0d13c627a44f2872125ed2fce024823505c22b3c21a846d1b8259c42bb86170c2a00e41f48aed17e617241b8837706222bd434d4bf393c627a44f28d3d06f258340078e2108e62cbe63289e0959f197c8ff443588da37045768b5e846b012423685771dfa16ec47685d1098e10d45868235159e272c52f89f9132a0b541c2832927252b3e5978acf17e629944e6838513f52fce4ad872113d12b3eb0289f6846b012423685771dfa16ec47685d1159a184421a8b0d1b9a11241f48acf046a0ba493b8379165f278c4f28d3d13d108d62368863050e08d411585771dfa16ec8859115001e04642118d130dca0d3a567c449114e11b42bb8efd0b7623b41f48863052621b4567811d1fd92c3640a86cb2ba910d6024846d0aee3bf42dd88ed0ba218549c8885b086a2c34270800b29712c363b08c86886b27944f18049272221842368863043e15dc77e85bb11da174430b885f10b64d5421a84c7161a0ba4406864922f21c12586c0491dfa16ec236857711da174426386172722217c42d9355086a2184431821f222a211c38e91790e01245653886e5043621a600894de90c72e8c5f944358d96197c94d8e91261d0bbe1988cdf0ed2324c1774049acbe185c30a80490071063e2198b0d20c1012602488630c2e18543d9843510d2117c2348e690ba2316c00782e3101a063c57088d3a2be5832434c4350c221124024885f122a1ecc30b967114fa05c414688690ee215dc469952d098e49046e692b30dde0cd421548d385c2234a21ac04905261ecc42f891510d21dc4308855b165e2e8c21a4b2f80921ecc9f1885f122a1dc430b86150c22156c6c9844f08be11a400784352c1a0de498994450cfa4ee45978a47262a29226c9c0490f66217c48a87710c22156c6c98435a7c610d4a2184f120861a8c2188459126a251c733850f8a1e4182733d4450df65584a9e4d9380920a4c4348bf38ade15dc2dd88ed2179245648a8841108a5a54137876897df20547e08bee924f20545524435a88a20dc4ff89d105aa10d2461cfc11971012630b8615009200e2175c64d1b263842024c2eb00920b946e0807f229a113c234939901e200a4177944527c10bbe1988ffb25c101261778049288a0bac30b88c308be57a49cc800f22060b8c18c914d033a235e33f89de91870124a22876505d60bbc2b785772a5a131c46189e52c522782461c8151f8220346c782e306120c2c144828f001e1f9413884d3124d012617582ef0c2e2454a97885b0092117c9cc84af092e003c5f9928880931124175891510b60bbc73386110aee54b48ba932f2482131c02e85e90ab6277c4f189d50c9a012446b94050b62230c0f586ef1b9b111c6e648c393c2193433e895b221e28f427588c291af19347e0880d0612211c38e867d0e0608942ad880d05a60b8c0078805085e27742758459126a309c46b44eb89e213ac313404985ba20142ab8049145226348618a04954b1b640ef87e50cd61af221ad3e3100a) (ReplayFast.packedGroup 6 0x12b404486011c16012454a90f10b66173409a8641110e0f0431f853108923e2409e8f2f0b964af447680dd0696410c74887710e0e58dcb5f423dad6202220b7c0330f5e23e4007866f05dd0226024823d15e602248a0948e811305bc236846901122bcc024823d10ce2c3422487af1a02201c49b4b0d93061dba433c00919f6219a579c16f08da08f4643808908d2117c0248af30ee2317400792a90cde0b8c11881b70336073c5864c5d82de022411e8c5d291e0122579c16f011208f462e804908be11a45798d79190e112401c90f1001e4aa4b8280a50cde0b8c0118231036e2af4189831903364f2c2b68205154d3176024845f08d22bcc6bc846d0066327c3d7800f2aa20b8c3b7826d15c21732579c44929620cc47fd9175152e003c04382e306320c540d98350847b02240b784690092184430a8617047a0b9403f80390f5e4bc46e7805b0b9203c40148df7130709bc1368c5e90cf01fc57183311ff64bc40ba8eff152d08f6566804902de117c2348089047a185c30a846d08921ebc00795510cde36c4171876f04d209bc13682ef10b6219c8ad917515e60c640b8842918b908f689a800f10b636c2044c23d13060124a4789832282022211ec44902de113c236823d1306321c02480892b5e11a43d78937100e410c680871d2d95340682d85cc990f012440a8d170cce1e9c54a929f190d08f64c18089001205bc236844f009211242e694b119f64fdc978823d00b20144564857309623402643cb8916121264362498382de113c23680490112260c64389e52d9a277c39889e8990f185430b80390f5e321a4c1c0490c2a022430b80390f5e327c2f4800902de112457192f1190e279ca99846d089e29c4b66871d108e06641bc8d01130612c47794983939a27144c19565137d34061a689e714e25b3438e884706f24b945da8e7a990f20543338ac900a615cc24b84af0d7502260248d011af211240b7846d1a0235ec234845f089e01246cf8e6721e2003c95480232ad2321c0448d98990f01240b78e671b3e43c46808d7b089216ec6438f329b3311a495480a508da113c8218e910ee2475c0e789e91b323f1425885729b3337a46cc4fc58362085c10c82c106993cce052846d089e16ec553801713ce410c799805d23e13cce4ef8df92a66192c4dd868105f6519c1c294629d2319bc747871d23aa271c4fa96e51499399e0b7846d1a0235ec22f844f0092003c3378039263e1ebc6c987149c430d3c2114d9f889205bc2368d011af611a422f804907e21734a588e2101f203b400780a500522a5c33788472a8a54cc1bc826704d6216440681931cce0d3410a8d9f1cf726ec4ea8cad27f6277a733d1f12d06017453c82fa9c4334042e6816f1af611a4236844f0092388408b8e7a9c4300a4b0080fc9af7117c02488151a2e199c3d38a95253e2c2424c84089a0301240b7844f08da117c5f78d012d6e185c30a8acd0f5e003caa8871d2d96410a680c449009205bc22f8bef0c2e185457196b71af63884680844f08da3a442b9845f1cce2a5c9fa4e91a22a39ee4ef89e1108e1c748ea4e6788be11b4227856d09620d344f3803914e254cc0ba800f046e19bcaa8871b0e3a172408f83791cce06745df89d513be4754a594e678d0a0be44e34e2182de0124236845f17de113c0cc8d938e3a5b326c7d1d513c135ee024845f0c2e18545e78a971082217c9fa4bef8c2e185440a87a708122b34007849917dd344e5268b9514ad321e40b923c926f550443946ef869a08520b7c16f00922a548ca85cb0b9a135c92086ef2ce237047ad802911f22bac79b800f1a2e19bc17181b7046202942498e7b2796066c25f81cf040a456c49b8771161b56344ef48f98066327c07e46ef859e05be47c861100922c340b791752ce237042bb952d09be135c9208dcd00525c2402484490dde2b34579c00f045a19bc171955285df00940118d8d0ede137c9fa416f959a23e42bb952d0092135c26f82ef0c2e185422487af02de201c42d886715e6321c03e972d0051321e2bb805d0ade16ec8859115001e0464aa8871d19020d3c21389e72a6637e466989bb207651bc4f64c818dca4caa579c16f10ce216c40380490f5e184458688f90aee54b46e6924109ae137c2b785bb05de185c30a84490dde2bcc13f807d05763794014842904de55b20b7c0490f5e23e42bb952d09be0bbc30b861502de19844068053001e554438e82b5937627a481d89d482df01243d78611161a23e42bb952d1b9a490426b84df0ade16ec22482ef0c2e18543778af300fa014c6f28029101a08b438489e7056a54cc0b783e5053656ec1bc92bf18db3f844dd4af38ade16ec2bb88ed22162bcc0074b0d91f22c325afd53314e226ec4ea918d13d12bce0118af32aa12c3602487a70cce20542b78577159254b402984df001e064c6c748f98c2e1854842804885df012422485772d6e54b426b82ef2ce22a5c19842ef95c609fe4f3816f93aa26ec63689d68093012430085b30b9a3e2470585cb0eca09fc65a8199006a14fc291863d0c7e130c443811328d205ba13fd6b10091073653495b11071012613f846d0092073464388f908d20bbc22793e3288a172c26394fe91f31124236846905de55bc3b281992bd21e1e40a85cb2aba1fbc65a947b07da21aca388b11081a0c16172831485df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20543d986170c2a4f1c11e8c630fca2e8c8c0821f290a0a3c26386490d7e11cc13f82e70c4e07247a78a2e85df270c5158a9f18ed0b9e51d8a371452495c4e2427f9432287c0e48626847b20543d983e910da229c3088049278e113c09a85e90db203f431389e307d215c48a681cd9746460410f84c703931c0c3e18704826b202c17482e7001e121446186c50b92134c147930b06e503f651d8a37138a3e744d54089908a3e94420407d8e02143c6db4049809201f43008883226501f603e8a9501fa022402487972e4600e207ec0fd0892012404485cd00fa46543cb834b02ea327c236844f0066371c1298573026a03c400789df2da61c746c74175806600dc40a8d170cce2c2207ec07d193e00cc1b58089889201241a5807d01122b34024888504a61e5c15f83e503921fec87f8577095215ca044cacd00fa022422480490696094c3cb941122ea03f40e48023010e59c42b9846d09521fcc664871d06a240446d0416f86f220e207ec08922ea1124308807d00920d2c129879710b636c407e845f001e0b9403f8573026a03c417741359aa600a415c8dec81fb36c464f86110aee3704961952d0fca3732044cacd009211241a5807d04a61e5c09a81c9179e012403e879704a611241a581350392504404483c101fa117c236861702ea0d340b78bef001e5b4c38e89df13c2192c0e68cc9057a076c256821a8393354c01482b90fe905c63f582870e2904d6b2f8617009201f407e845f039205d4a088089078205c4430846d08920d2c3cb823d02de2fbc007866f026908f6024807d01fa504404483c108da113c1298d53005208b4ab682710c9250920e4d2f1179e5c3c007417184a61fac15c96d30052003c5e7817502dd04d61a683c116be017408f85c90e365614147871d026a2cea0b7c0f11e4503f6044844904fd02260248d3100fb0124a088449069601f407e808908da11a40b7408980fa012407e8885011229f40b8967108920d2c2e585cd19f207243938f370f3a08f45888f9e847b151c27d97450ffa12fc1638018839329f4024888527da0f8c1cf80f912d24d6c43884292c4e00643d187e1039103f6044807d089201241a585cb0b9a45d411e8cb5006a00dc3fc95e90ae612c43c3967d2bd232d401a846908da0124224880901fa0d4469f8d81220503f665a8037006a03f4078946b03662b8207ec02901fa06f4161800922fd1e1eaf485cb196a00dc23487868ff31124044807d0b9608f465a80490a82504423687ef08d2131c176834b06a60b84a51961122be52fc8a68177036e091c98281eb0586218c3fb423d811201f42e685cb089201241a594111b8259c43fc87a50f462bacb1d823c8ff30224b38807d0b961124024834b28221fe479b8873100e2aec11e47f9811259c46e0807d0b961124024834b2c7601f404482e106a659c46e091750b96131c176844900920d2ca08914d0ff2150477784cf297e148c00784bf0052457c0bb81b7045e006412382c304e207ac431c71d13d2278c4ef89e12c361c0c3c48227231e5cc448847f98b9a03e457385cd01f20b847ad8dc122ea172c0248873102a00e464987f922be00642a39745097d1fe6170969b19260af497c961722bd05be2e588850fde32d42a08bd30fe60b143b6408982de0222393c049110a3c420b8c8170b4243f2044c2cf00fb012430a8617011200e43d2807d1cd205c423493992302460c07880290572260c6f6459183be0c3e00b821682e301f473484690092185430b808900721e94224834b273205c4078802905720c3c44287fb0952460a1a5c6d1020d0c3e02486150c2e022401c807d08d24e640788029057201640b8941108da39a43d29183229a12a42578ded0ff61c74131886110b60a6c62d81df039b1fe44db407d8112370404481cd0c2a185c01c80490dba1e94005800902e215dc03e952d0ece138434e80270a8e4d140e241cd811237040e642ef9b9e016a0e6c0490c2a185c04480390f4a002c2248171039a54e444282bf020e34ec2708590839b18540448617007205c40249411047905c60058049282203ec8c082e907d20dc4270854709f649646be40898c2e185401c81710112185430b846908be003c46995e905c639a42368049282211249cc91751b7a440c8c18ae120060c5425481b324b20d420b8c6170c2a00e40449671009205c45768767274905c604496710c2e29f40b880490aee073444282bf07ca10ac1878428839b02240249411039a08f64ef89e313d227543938adc839b0fa41708fa6811302240b7c04908da113ca08952281132b3430a804901121b745768efd17361a6467992230b761c742bb88ed222a1744270800d038a0af40b7888507ca48da0b7c57708920124a08816f039a1fe4669416f80920af4476805d089250441f48373069a0a3c48a81cc826b0854690829a8113012430a84490ade442c49585770b76445408a85d109c2111c044827f110a0afc1f290fe8113174426380490f4a50441f4927710c6202410f828f295a277c4f489e30e4e1c0a024c0890c0217342d9804900a215ca024c049011218042e584d71f12382c2e69195152a16cc11e96b1089e05bc007929f026a36c468b864110b2364caa2416f82de00e211ec049011218042e68f891c162a548ca816f0b6608f42278039001e4a7c09a8d170c7e) (q (ReplayFast.packedGroup 6 0x2c1f480fb05d2433c3da92768657280c4f78a1b138225ec4d34013802611d419589e488eb012402b87b3101e1b2432f84750d7a077c0f08e3d101a1f9402c95948657278c009804900ae18442c4836b08ee451425889d713ba26844c2832b1aee21d48d1432b87960caa258c0130092015c36a87b3101e2dcc19e8c3f154a077c0e684a5043221d4172819d288a453446b447793aa12c423b45719f3a282223bc4770ac3277c4dd897b134112c63d981df254e1924a9984b118722812258d533101e511c4ee89bb09624024287c87513d112c66958d77130a0f2c75f4477ac6626fa23ac04900ae203c30b86150269004e308801313b501a6a0a8bf91465004e4f189e500d22174034836b0a9e17a42c18f4f08ea19cc00982ed04e627744f089d7222e01c44ea83e908ee216c98484ada30a27a2038c4790ee6153c40282dd05b622a47fe88dd126a025c03886230ad111de30b82e1101a2bb407d8ba316c2229c97d44758c2201a402485e908ea28b450b8a29145e28c495b8a0514564ed488b8c652a4a39d438f84550a661f2c23e82a926c911d64f189e513be01a402485e900260bb423a8f4f08e6153c9f18c1b0e3e31dc609819d089e115423b84a993aa201416e82db000e27844a78b1f12b511de03493e300260fa4170851313d20eac23b885b108911de1f482e10c2a01241d58b61213a5bec189884701e6022c06880cd2e7612f223aca19143e280c5108a1d14361c7c63b8c130ee62aac7b58c490f96478449e82a90d1501a64f189e50c22276c4eb801300d20dac2f488150c2e185409a843d9d1a3d3c239854f0f66277488b843d039a277c224c64d18ee304c60d880508aa0b7486f89a0887b09cc4fa94330e3e304c60d8455039a268c86f8ca7034e02646f741358cbe1b2c4cd8485270d01a63d9881507d20b8443688a716c203ec2b8401393ce279402485e90c22004c0348135089210f45168a29145e27c44e18a050ca60b54191837b26323b7c17d85530aa228cc2af8f6108ee189c37285351df61a1a21ec1350026012430884490a9e56242f48f4f137617a47468273087a283452889f906460dec23d82d52e063a2417d8067195d10f62f48e8d0a9e10f43298e1113a910f62a78a0b1cda27dc1bd8e8905aa3844b8182fb087a196c03388e48893286450b8a0313823ec44f741359376278c30889db0092184400985e900d227744eb89e10ca60dac79685e91d1a024c7a7847307d20c8cafa89e10ee62aac23c81cf13d24c2442f813510b6112209ac2d905ae04d445487231c451126224880d15da03ec93b805b06f234ba224c80b1582118422684c70b92134c985930d06e61c7410f86fe86d701244ec41358f961bf414e974e80d309cc1778069280627ea034d3e300d227044e589c5222658844df89bd1392271c4e191df0d4a39d445d911705524784b8b4069a7c601a450f8a3b145e28345238a5113f21be4796832306f60b544b182fa80d34f8c09a836b145601a44fa436b98ee304c7ce87b706d627c4502890105aa0c8c721436b8346153c80c95891c2239844fb890503ae2aaa177c27313ca0b9e9f182e71382272c4e291132c4226fc4e489c71386477c3528e7511763e1488b847b1d1a0aa488891e1180a026445442e785ce287c51d8a2f148e2944796854f1e9e3a34b89847b1c0611e46028a9d01323f2c45442e7826a277c60987b71836115403e8a2d14524adc5028c652a4a445c2998c05127e11f203ecc7703461c7c60d87b718260d4c7a78e8d120227747968a9f180a026448189471d66089c3bb807c826b286450b8a1b143a1c7c62c8c7718261dcc0d188d88027279c00988150092184430b86150bd204d4365865f133608f62399322826b04d4a078a5b139a29244fd81c98c9a384209ac5e90f66205409a827f0392272c4e392670c9a4eea0e4c273039228bc5068a4713f21be42a78f2d1e9e0c8c1bd82d5034606ac7018c0515623a2c17d8a8300ce11d20e4c27303921b640ef86bd0d7e19242398f4f13e2281416a8e1106460dec9da856105f507266fd81c913ea28244d691171d1638e48778def0eee38d20e4c64d18ee3e749278f451c2104d61398a19143e280c4e08a1b13de08f43db83231d1618a47278626802704d400989e6826b205430b86150d96318c3f282e9159d004e02487b30c2209cc2f48013144228f4a078a3114b6283c4e68a492b56380cb9783230f6e11ccb268135039a26ca09ac1a921ba158c9e74013809217a430883e9102a1ecc43688a7039208f413f85d5002628bc50689cb148e153c2c08473026a26c40e6c6d9283104d619181a9055643740fa8563039e52b43404013809217a4308823d0bb20fa43d988150c2e18540098c630fca00ec5d1828f0d7e11cc09a8f4f276904d62ae858105dd004e02485e90c2208f42ec85d507d220543d986d90026113c0e681352299004e6fd93b51826153c7468581138e26b46cd8569012611cc5ad801300ba019c17380fb05d2016a173cddf1f82003c362842f039e22a40cf81f4839b1b641f488150f66113c09a81cd05ce58844df8ca7133d0b9eafd89de839b0fa40e6857084ff28a407e854f0db2077c2c084730d7d08f63d98815142e287c4e08a1b0c9a304c7ce87e718ee068c88789a708b22a9492e8934839301242f4861107d2) (ReplayFast.packedGroup 6 0x205494d89e51e9e11cc7e8843d13c502beaa592ce80272b3420480490bd2184430a86170026327c0578057101e199c19590d111020dacb7689f11ea21b544cd4409802602bc02480570656143c86843cf8cce1b5c71b432b8092015c333880f0c2e185436a8b08815f18444ed836b002602bc57185e913ba0fdc13989e9026b175c64d8c3d1e9e3a3431386290a1211da057c0490026327cb7e801315de004c057836b0656202c336866f001e275c308813513b601242f4861104e6004c64f8adf13aa00ec30b8e8d13ba024c88b847513c211ec4f283cf063a0cb49978855134201dc68f43cf881205441e78e89012e10041bc898505563a544d0447593c209fe23d827e86570dac057832a88132a0c6578c4b02ae1754730911106fa100a195c9d7026a18444ed8473009217a430882730026327c56f89d50f5e27744f0847b04fe44d4618885b13be20d4325871d0cfa113c9a4427f9d1a54cc53889bb06f6414417d8e8b007a32ba09ac0490bd2184499140af815e004c09a847315de327c30885e9009212c41b541358cce20543d78dd2815f004c33380490c22327c2f480af114e434414a94351fa21c7423984b1140628948cd89ee815f279c1b589e50026012430885e9015e0a5411e8fd0815f004c30890d113b6004c33388150f5e327c30b86150bd23d3c2398fd10d66073c14792cf0e2a1c6c011874d107e137c8e0880d0812569417289d70ac2268ca33901e8027012400980af00ae220461540af826a184400983e50bd202bc514832b17be1e9444282bf020e28cc3fa87fb0e3a14c413f432b809218440578a17145e28a409a8a2d00260fdc1398a31256e01a455594c114564ed438f8c772a4a11543e5941d03da092429984511a8d02be09a801307ca17a40578bdf0f4a221415f81070fea1fec38e853106551126212842b26262c44137811b078d0cae4f489dd04ff20e431683791c7d02be09a804900260fdc13985e904fe0cac0578a3d14b657dc5328a530ca6153c64d8c3d164e3a3423b8628815f0fdc21b8a3b14a246a461e8e8d1e9e18a4057847b024637fa21bc4ad13b90cae00981350bd209cc13f854f002604d417494c127c60bae4ea8e1123c626ea174c87b1ad909fe1fb80491432287ca098a21143a1dcc7c2847b08f209fca608a250e42326c5fc8d3d0df6507c2ed8251118909fe3b98a1b0e3e31dc60987cb15563dac12781ed12760ab209ac0490c22004ca9c9129026a067e5178069146104d609a819f0a9e004c89487b32a72205430b86150bd201247a78473039a0ba44cd865f04fd0ba62a791290d9609fea2289e928aa20dc82495d7235256cc22493cc826b004c894819f009254e450c8a1f144227bc51287210092205430b86150bd2326c7ba8bf92076176c4e088c9026a24e450d89811825067e1b5801322521ecca9c88150c220f942f48f4f08e6377c0cf87e523fa1afa0cfc5e91e9e11cc0e68e8d0a9e0d4c1fb86cb0eca51140cc82e927ce40b40cf89cb04fe175c5238f2d1f9a2ffc702419fa312067a174cddf05c22a4407d8474833f28f45208a3713562fe469e8c771f3a306cb8a40138092004c3d2819f00ae203c716887d0d9e0a541458b870d7e12745f1419f8c22276c17486110092067c2f482eb13b212c49698e8d065628ec50689f91996297a195c47908f6153c1398653100a011c19589e90bae42d4314883b09d610dc64d8c3d08ef048c0578ef0886f175c88b93c90e4d0cae50389f314823d9487682db234e177c55042eb93c601242f480130c220ba40cf8adf10ee2d34175854f0f820cac32984770df210dc34546f993da38444df468b9e9e11ec2a782731376445c3298e110d1627d223bc9c51c2227ca195c9c913ee0b5421b967e85d71f0450c8a1f2826280c50e89ef13820b5440282eb086e286a175c2d506460dec17d8c0912f61edc1758e6f122e0caa0cfc2e90026041c0249307033e297451f8a11144629a484789cf08ee497c525419f8092004c98383e905d2041c308819f145a28bc50294151466194c5fe89c305c211dc2898a2a833f0124009930705d2041c3e085e9033e11dc1f482e10df24f8c1398f4f13d21bfc23d87871476283452391a9222e34b4805964c8f0f144c5048a37279a469c85a883b279213ac393c39115391bfea85965a8df3287ca098a250a26286a23bc4770c2e18545768cf32e32234cb78419f809217a400987c105d24c1c0cf82731e9e3a344ee86f90bae42d4313862909d6142429c812315311be6009930713d11a2e60d87b700422ac44ab8a830a7222f20cfca19143e504c5018a1d138228941c7832310721cbc3968c9b116e233460288e31236067c402858105b20b5c343c4791151067e4018557184e0be417d819f00e60cae0ab91e685d3012430880130c2e18542f4881506561b1c32f8bf11612266c8678473026a1f9417484b113b10cae40a804900260cac5a6834b17e21f9423b91a289633d3c0d044778f4a0fa407d8ba316da0a1c8af85470fee13ec8c044759f82003c362844d051e17241bb432b902a004c30a861100920d2c5f887e505d211d4195953313aa277c23b8a0d0962281223bc4770962272c4bd89b08963193461c4477938625ec4d44475902a2fc415e81df08ea16441a6975688eb1e9469081cb053609b443087f485d3))) (q (q (ReplayFast.packedGroup 6 0xf948d140d5a07626ea057c9e700260db40578049080e1ebc20493ed01aa06843f6836b18f212c4052828b102e00cc4ea89e921da1c74b6987f7287e36fc5ec44b18cce05d43f194348813004c20387af015e035449b881713b5101e1b680af0092004c308840885df0dfc755427b8cbe4a72057c76300260db4258840915c61ebc37c80a505de15fc3f683cb06d6205c024827b287e02bc37f84072482135c1e18013014a27744eb8787066229c23c3c8170f0e16bc4c28ebf1f691e1e2cc84c5012602840088e49130909ee00987af0fda0a4440b80a505de2b8c01980370cde5544967871d01fe20346d882d313c229c44eb89bb13be0dec81c827a8ec70db44ea47098786490421e928309751bfe38485ca815f1ebc4398291015d1be600984b108121ebc06a8815254a199c14a86c50916276a204c9e513c60db42bf8409002600dc05286f913c2319423985cb1666131c65a8dbf15da2eec4ad46f9802627843b985cb098e458c4ef44098afe205c1b6803700264a943d982950812188ea03848b16650db606a83e906da1e943f689da86db27944ee836d193e278c02484ad13b10db61b680130afe205c56a862326aa003cb2380270ec64c32311c3e90fda1dc40098c9f15aa205c31c803327c61a8c23992cc8aff03544ed450f86f20bea1b6c01305a318e44f040d580920354009836d13b20b449f6857e85a3012400980d505a20db44ec850f014a188c4f486b38cc21a2e6eb89dc8c47012406a89768c2f5b0c52f843714c9143e009836d009203542878611a7da5bf22bfd57f13d115865ac89d48a1f0dac06a89e913ba12a64ef925113c90db616880d50026327c1f4836b09521e940838873100e0db401b85cd0b9603cc65a8aba86db327c9f1801327da1f042a7857b04e601241b68b270a1e28ecab391a914be291c50684572792402c46d8a9d12ae0554b63450f80264fb42878a071426497c504450f8a9e327c9f1836d164e0fa400987a510e620249f68273009227a43c391a70a1e175c2f7883b106e0e44909450f8a2628da284d049180a0964283c2550cfd12a606a82d1193e0dac2548507193e278a283c4750a9e0d4c21b8a652bae389c41d8c3d106e4124178872d25dd12a606a8c9f06d6004c1f483f7114e21bc438880905260dbc1bc89e3086e2994aeb883a88eb28e45298a57230a29421b6c6ff14ad0cae58581bf00510bae50f8a1d14421c843b98bf92932256c3e587c91176176c2ee82510a0e2312168c04901aa004c40a92a52ade18e43d983e5052a4a6c8d192a5052a199c5e440d5802612c406a82d12982275a168c01309622794195836b05a2004c25880d505d62b8c4eb42eb93c64f8c2a7827313ba27843b98aab02f20bac50442d1802612c406a89d707d221ec1d2886f1012324a0bccc770e3e306c0bc87cb03da093c1568d3312323cb447d81ac81cf294452289c90a1201f206ac32b0026039c05280d505de0b444f242ef806600dc3d786610e9a3564ab6935920f50b46195836b01ce03544ee867304e627844ea89e300e3153c32987732632319459388bb0c2a160c88b807081ab279413980490af60cac1b580e70026029456f82d10f5e277413f89e10a9e0fdc019803706da17bc2f589d513be380c06783cb05de0c74196932f1342005c66e40cf809221cc2e5880924820f0c26f84d709263fec21e84bb0b8e033c06a831486db09cc024857b06560dac00989dd0a9e02942c18581222e11cc23c847b13be192c701836d1506444455887350cfa25243e8844f134214c4942436d82a2025c04c862d130a14c458b819d21be268419d8017177e2ed2177c475150509fe4f089dd04fe17ac2b0427f8a9e0fdc2c0827f13a90b464f289e306d60cac07389e118ca11e49f1854f0b62277c33e8c1b0951039e4f382ef07d2004c1fb82d105262e8c5768d070ee20dac64f8353065609cc28786111176185c51e8a5b139a17bc2f5865328363cb446586a311e215fc1b680e7212639144d94617993e278c45d854f0ce609cc3298b2713ba18562f788db150624f43118c450c3e55e4730461184e6294451c8a53139217bc796836d135e312471a87251bdd143e64f89e313ca0dac1f489dd222e004c17783f705a21dc41498d0717462bb4538827306da26846248e350e4a1f1c9e48dee875b37bc71a42d1a6120fa401b8873100e202456a8c93075e20fc1d6969b2c224b2c34d800f031246440da82d085df0dac1f48c9f07ee0cac02482730a1e0a4c68382ef0bab4f8c2a78509164e27744f285618bde153c54189df2e4226ea284ca51148a306c284450f993e0fa41fb827300260124439880915aa324c98583ab075e0eb42e6969b09c64b2c070800f02ee0bbc28489dd0bde278c4f2827318ca2aac2bf8ffd039e424c14d829d23bd14265288a39148a27242f785eb0f6e3cb454e42ef8af60bba258c87707e110f6920937686db1b941b6432ba252275c00992a50c720dac63989dd065610f44f344778a9e380c23a443d8bd617bc40a87b3052a4a6c2a783cb225209cc21e89e513aa277c5418e0308ea0c74538932f05ca01dc564831723b2278a23ad04b22222ac41be83fc887b20543d982952536153c1e58273124e27544ef967b1506380c824837d156110263348d830d890cae1b58013254a0a5463987b30c72) (ReplayFast.packedGroup 6 0x1240328013000e01a4b7e80cf06d62774254806513d1033e442944c80fb06440f140658026001c6bc89db000e004c03480cf0f4e029403294c10cc230c4762953314e206744cc8379248d01960038ae3000e004c57780cf0f4e02bc034836b014a1dc44eb89dd13c227944ea803913be01f48e381210c96073c3518473033e0f34580877f04ea074c4d08065063a0b349974065adde1cd42a78e030c9622ec03e847720961894a8f93c100ca30f20cfc013000e153c8ca89dd13be380c09089e51506235446889070a1209fc196819e84ff01244d081d70e1205dc0e4d701001d067e1558c4908061cd40aa8ab0819f033c0038ae3015e01a489540cf800e004c5718aef00d201240578d1710e6172c052880709be124c4ec936d13ae27944ea80cf0e1209fc4dd83cd2be101a6034800682472ba4ba64069802602bcb1792b4800f276c1b4819f000e01a402481c906d627a409189e286fb35d47b141238a9e1f041fb89dd216a175c61e883710761cb4397810d156200844a9894f13c2194c713807d0246330c8308a8325de088c3c487048393185c0e4419f80d2001c057801300920f8c1ce837d033d0e760248013000e01a41b489d907c62b54057839d07d6101c4f28107110a21bc43888070f46485420493d90d2910261f1888510e21dc44378809009210241cf8a9106de03cc3e691988813175c2a793e3187a2014b46883b05e2272a203c3e3015e004c1be8a3c87d70124003806913b25ae41cec3e3015e004c5208a5f095a29941bec8852d2d0da6009806906d227941b596b9000e27a21b6c0e506bd0da640a879d110a21aa175c81510e621bc3ce88a680e319ac5f440698092001cb7e89db00e2001c03489e5020e004c1b596e913d22774b258dd680e301a40578013102a01c44f2879d073901c600389e300920dac03892df0cbe20548d8407193ba27a492f89de80d30124003807100d228ba038c049000e01c43e094d103910ba67ec87c8839328641758a2480e3001c3e0804900e227643e084372352568452f4071800e229c0098815171a02bc630400780e2001c0bccbdf13c9001e4ed8049015e072403894c110f61f046c882e9007214141fb800713c61f043b98aab13ba27642d889df160205e2003ca1d1472001c4fb41238a72048a166c0170599001e528854f148a59fc60982dd05b611544568007116225044a7847f1a8e3d3c3bc85ef11a9054612f823e80e301c44f340e783820cec189407193c6276c03881c906d6039c4f089e50ca62d349fc40e780e24c1c4f2407180e2278a03ec47b080d01c60e4804900fa276c4ec854f13ba27843b9865311762c9c4eb89d5100a0b7416d88b11296351c607822300e101f603e89da81330aa439287ca80fb01f40e4809913ae0eac1708a73009227644ee854f0ce60bb41a98833109627843b9865311762c9c1be904b01ce00ac850836d05cd039e825861501ce05441b440e7983e100415496ac813301f40e489d70f824f8c17689e10ee62aac2d889df0cfe2c0462487cb23c20aa4946407d93ae0724538801300fa0dac4ee867306a602bc42596310a0a039c1be89bb209614144f086531176026417387230e4a4444a8f86251d59026682585050a9e00ac2f781511d1a307c200809905522b54562817715250df64f088bb15560a0430a8e8d025e0f721b4ca8305ce1c8c70f42e78f961f24826911081cf07248bc407d809207244ec89d7009229c44ee8833015e004cb18850500fa039c4ef87c10e3e1f2c15185d505cd039e142877301cd01f64ef904b06a631dc60d83eb212a00ac2f7807d2d5907260578013102a072443d886f171a5432091c5ef1d1a048c31641c9802631cc4f289e7002602bc1b4881520b2072401c837d14e2102453b437d86fa275a1d6c725054e1f2a1bec8150392197c1be82d310190df62bf836b0092004c0578c7306d2205482c81c90072048432f83ad13b627744f19417209620142588409134259ec155837d0bd63124312871d188a1b2c8bd45eb8ef21bcc8f944b1896257bc4dd43ad824219cc0098815079627741e6887313b6278c3b88c390cb20eb420489a1189238d439285331bde185488b43ad824212c44dd89a11e5a397c1d6457f86d22752204c65f0d9a3f8c20485cc8963197c36685cd01da2d44225963e881303b45a841c9802631cc4f281c913cd101e2f58f4e839301241b4801318e627644f189d7039201240578407063a4cbc53a941713be193463b819d100a0b4c18980170db2441a203c0af0026205482c80390242072417684070ee2277c38f8c77182654944ee87cb189214cc12782a311aa236c47e894f035a41840bd8700880f02bc009881520b200e443989df079604844ee89db07d731dc84a8c1b0a9e412c2588ab10ef23b9454141c98092004c40a9059015e54cc53889d907d61dc401c81211376278c20381c91409101e7428407212e10220e4ca09039227b2204c40913be12c638f952521821f2a204ca2913e628dc0e4c54f0391101e4ee89df13c61c7ca9287b70f9609dc6f743eb902a02bc009839dad4a21ca1b6c7230e4a0e721b4c0af00260db42e683eb01f60da401c8eef2a250db640a801310e61ec40bac0132c6202be0098049015e015c1b686d502e90db602480af00ae1ecc00992a5052a203c2c4929b1536)) (q (ReplayFast.packedGroup 6 0x194091901b014a04f40dc87a32ea221c20dcc0650246406c1b4810713c20dac2a789d513ca53743b983571c4d04f608380070c020194091836910664a2c0dc412393c6041c174812300ca04f41b480070c0202940e48039100e275c1f38d9117721dc44f08653000e1804b0d823504fd0ba609e8007024620540e4c9d702eb35a401c413d86d2041c0328123027a001c300883307ee06e405281750ee20724437880713aa001c300961b233608d64ef871d0d2a521c2e541c987ee403c11a4175800e18041fb96ce827b0da40328107000e180440a886b0f3a05d2083c9e302460da403281c9027a4dd401c89e5000e180408385430f461fcc3fd82690c86172c2e6811323b90b36396872f119109fe00386012c910726003860126ea00e40e489d707c64b1c43841c9800e18749ba813d00721414174413da6ea0faa032c9e3080e001c443888306d2048c0e48065141e0b341f48a0a80cb08d440b8007110e220c300813d1512019401c413d846a205c0038887110620cc30095e100724a4c09e80f70fda2ccc3b893692996131c4f2872110724acc1c78daf04fd07262038235000e048c07d80f90072072429194ca86af50741ab8d3c880f101c1b480071066221c44181b8880f101c4f144158e6e418a203c369082a001c4418407145a0fa4518440786d210542038505000e221c44180490c3a10dc23b8a0f14161c8432987730d4611e45fc8d3d12b650742f085df0992092c7194477800e220c4f280070c3a0da42038505082a0ba639082e913c110de50e8a2114061c84174c77305d110564f18407000e220c4f2812306d200d49408a93000e221c4eb8007102a14141a9861d2bea10544dd8daf13bd1056afa8bf91a7a1c843268c771b6e18ac7ec8ca68813056c2004407824636721f5d01b00710f36303829918f1048e003860102460da41e682eb014a0fac20393ed13c9101e41981b90f4a21c414587f508071c7405743eb93c6048c003860105d60da44f083e98e42001c300964112b50f3609180070c020fa443887a506d22794003860107d221c4149886f10120dbc4f183791a790da616889e885d720543d9886a85a31d040034235800e18042e641238246001c43c8887110608d44f482cd13ca278c39089e10ca6001ca6384c729950b360038601151509fea5b89bc846b278c003888313ca001c300803302462b540e4847318ca001c30082d08393205c00386012c2a2cca091c00710f2221c4418123037336e44f4417593aa53748cd412393b605d442c800710f2180456a81230092221c44189d903722bb48d889bb13d2278c4eb95f513c906e62a783e927c627a44f189df0a260b4c40241758246001c0dc93e307d2180443988090d1205d20dcc3e9000e1804439880910f22b5444181b9051e0dbc0e4823504de58f211ac8071079072600386012a0a0724b2341b987d2001c3008873101221e456a8887006e06e40e49647001e5a6c0dd8414839309ac5f941b987d2001c30088731012201c01980372892003cb238bf30456557a0bac00710f227a2091c00710f2221c4418601102a18e43d992a5052a4a6ca2289e9015f30044eb401382c233da003c049000e1624057801300ae048c68b880f0f4e21ac44096a48247004c003804900ae2be4024800700ae203c09181750d92575400985ca82eb001c0ba8e0d024601242c491a283431b5c61f419fa15e27620bac175000e012402b80af00262e3401c417582ea001c0248589015e32920bac007101e012402b80af002608d443941238026590c00340618eb61fda003c013000e205c0308b330b2a16bc87240cf8cbe1b1c35d406180c2004c29185ca80cb4b1c25540618026001c0578817007201940038013015e205c01c817521e2067c03081a107ce1fb4052848322861734766800f027a03b426b87070b3200a424b81b90d39018600381750092048c00980af102e00e4878819f03420f9c06781c90fda1dc474b82cd00c211cc03240619d2e1a8c68982eb0ffe192c32a865714924f344c8839d00c2159a0e4c817079906860918007002602bc40b803902ea4a4c13f4123815e00e494f8013015e001c0ba8123033e02943f681a1039219846aa41c982ea004c02480070fda205c57180af00720da4aa38b4309be024c05181c929a627621b4c19f000e1fb43b8847306d10726a5d8db10e1a07221e6c0a3208d0da64f0959b0d450bae4fa8b9513ed068638385ca833f004c057817500724a7c68b4175800e004c0578817007201940248013000e02bc40b80392526067c43787ed03421ee4442817513b21dc423982eb0906501c2e6859901ee16bc0078daf2a6627a4ae585d71f350bae4f093e30d45068600980af00724a4c0cf82eb06d64d6c30b419f815e001c3f68013102e42e43dc81750c4602bc00387ed0026205c85c87b90072123c032d4951685001e4f38013000e35e4032406981ca05ec1af406593b60124003806900ca067c0d089e9002602bc1b480a50d6627621cecf752ce645421b4d50d1a2d0686003819f0cc201240328069002606844ec8369014a1a2c4f44369800e01a4032819f0cc202bc00988150f4e21ac45386c719550b3650c8a2513de00e450d8a211ef604848e38e751eea1cc45b591e120760a847f4427f90e64244437419f8092019403496fd24f6) (ReplayFast.packedGroup 6 0x27e0608341002e1b649c58513013e00e42448413098613040428077009e14842308445171602aa04fc6d90682005c9c580c1013e050c0b0800f1ac6121404084c3098213f4061cb11097200a2060c341002e0fa436c938b018200d428483691621030600b834107d21b64289800701820f3406185af0b7617042e28039091211e4588852f063607ec360880b295d14be58886d90a2600e424484770156002c1728bcd08e210b425f8541113911e61f486d9002e11e4258451383be0aec10d4369813e003c7e083688a1303041f486d9079a0d0400b938b01860c6c20d8039013e050c0078fc1084612140fd86c089631224256c53b097d11e606083e908ee1b641a08017271616ec22e800f00aa0f0c2e84477a74611ac63e43e9800e005c1a080c1095616bc2dd85c1012611e41f4831b06f20ed423b44ab8dca4cfa23bcce112de488490f43e98682024c2e080c10b7616bc23c84ab07d211da255c80b270a2f340ce81c108f511e606180c10682005c16386eb20f23d8c0c481c1086e2c441d983e90a8e3134007867106d6354c97a87f687d306cc0e0819d0b5e16ec06085c1012611e400783e908ba12ac23d43e9836611e400785af0182005c1da80ab0286323410583e9271912ae00b86eb0a8e0fa425f4479838206742d785bb018217040498341002e0b945e6847b0dd6151c1f4847888f70f8c670896f0a9e160c90f8ecf27d2331452c44798366070425f844f07861174280800f05ca2f3423c82c70fee086c14b81e888f331a4a0044778b5e4ea40de80c101862c44a1b443796ae106e01b80330576086c5c4842288270d0400b8d63098613040b384fd07db2c449bf802887d30d0400b83e90142121c24180a3001e2f0401c43e98682005c1f4821b1ec606241f5c1e9006e00cc1f643e988e6024c1f5841b2a760fa41728da7080f360c00743eb81260d0400b83e905ca0b8c5da80ab060e050c0b0842687d30b1c1a08bcd2c0e0f8c99d8ce1252e10648f443e3a24628d21e6c01706820f8c10d83eb068234fc00b83e3043610646b185af0b82035c8f482bb058e202418b81b3295e2f3440392db079a00e404f8369001d0f36244853b0d7e12fc3d483cc87c70d044048317036634fc1cf94af179a201c00b81fb07c62f546b185c107d220540ef86b50d724e34007836b07ea00e4215853b113a12fc2808dec87c70d04404831703f606cc69f94af002e05b40b0841d1a56101c06d85af07c6005c1a08809295e0c5c0d981fb02da058469f841d080e036c2d783b32212201c96d8d2b07620e7c76181df0d6a1ae401c8abd1a761c2429d80650a5d101e00b80c3080e077c35c80390a76130a203c1e9006e0a5c69d94270b260fb6249800b01550fa61a0801717aa0fa21f5c3411a7e005c20d84191a560fa606b8d630b1a0f8e003881a85a30d0400b86d927160b441f1800f100e2024242938d295d0f8e1a080170db24e2c168800f0cd2121435d86c1052e0f8c1a0801705c24e34588831b037a07ec014816701ae108c0a183f487c70d0400b86d92716315c168c3410db20b44527801705ca0dac5e694af14da0f8c0ef80390a76122426184bf0b8216ec2d7844f27650f8e53686d92736086c533829d05761cc43e580390ee24ba21e6c44f28010dae04f81611a3d0da6242938c86af0ca416c921685d71edc3268ca9182e1f9ca7b42e98cbe1b2c34a42d183824e1492542918a4214b4322425b867237aa11ac2c9050e0a2c1b741c9a6fa16620dcc8111831064e170831522c2021c957417590224a6a06ac0d513a905260c988091016186435e87ab0e0e04f676680388247197c6af40a5800e183c40c848b1d6901962f480499b8a01164f5800780ca0114003860110fe012402b901b05d6313a032c007009201142c4860100ae40fc43f82eb2d4901164f38065000e18046bc8065024601140038601014a5d1c4f28797046902960328123008a001c30081b92b0202944f2879710d621c440388092e66038c79794eb17120fb42e68291286a03c438e943f13c2066c0ce8b1513bd038e3a58d950fe90116032812300920b440038601037204f4ac080a506d2038c0ba88071012343cba381c904b621941b58039029227844ed95330de2001c30e884b1ce6550c0224149800e180479781652e8e06e40248b110852109c160826504ba09a4209833727962aa4027969f029109fe0e1869684b7001c30080490372560405282d1027a038cba38235977200e20e4d58113a905d602480070c0206e4ac080a505a204f4071923502e904f60038601102e181c1e68039028604f20dcc8151945048e0328a95024501167ba854f008a0e72091c0071106019409189e5000e221c43c95810c02029402480e30372172c26f89e913ae27540e480390f5e466c38e85cd2aa256e20e4c0070c0252520dcc817000e04f62d38b7c81c71bc430e884b13d2276c4eb89d513c22764a0b837f23363dd41ce8415234e1c74398894713be1984022880105ba0b6c59388a9099611e434a844f087d01164b2890311d6201432a8657115250340228ef901c617ea091c0071106279403280071106221c43c95810c02345c1e586670f4e27a44eb89d506fe096c8cd95332cf61c7439889df020f1b347f14065800e18040328123020e4b1c63c410793c6276c08380070c02)))) (q (q (q (ReplayFast.packedGroup 6 0x17a4234888d10ea168c2b9840f0c2623b4734954d1bb64c2c5ba96c0888b168c40986ed166e34142b98cbf028a4b1221bc9dd1376261420ec9d71e2a2752209d55b0051103e2ac8572880f204c82044058e6646fa1f5c81100ad0f9e44b8b7886d710c423e41ed962a1f2c8f0824f03da3fa2182c8051f960c0416c88a9071a3012168c47322d9097e22381cb8f3613820cacec30fe1036e0a284208007236c4a2854f1d1a1604657800308fd0306b9b9734813f121423084be80ef00a45a88ce88027005c1a08513058e4e6c7b1803902c2004c136825f04d64a7cadd4013802e0104163834127363d8c0ee807702c200a40e5809f2a0a121423084bf0182004c2168143023a035a060c7e905d1027e1a0807506d501de01280270a8e072c23587671b0e12fa020c341002e027c22280c10db2144c9c5843700520104163939b1ec6032c01c816101ae01dc0ca84852a09032e2a384b10f3e14043fb4041808216ec0658445086e00a404f80c1002e0d0436c85130b82036c172807706d600e423b8d1f080e1224258843d033a14041f3821b060a0de41cf8ec305a21c5ca2a93d685a3005c06086d90682144c06d807706d600e4203819d08ee01042e080cb0b7616bc3d887a905a251147ee950718ee2792182c34101b601dc18243e788320c5206dc445086e00a40608341002e1b649c580db223203041a080170db24e2c0078041002e030436c85bb0b8231f421e83cd8cd232e2065c445086e00a40608341002e1b649c5851307d6103c03b800f090a117425f40c1808217141b483cd076a111402085af0b7617141a08017080a0b0415d8029081e01dc06580c1001e0fac626841d08264f4c43d83e7084d104e1858bb4881f0ed404f8341002e2f3468f953b05ca058423c4405879a0ed422280410b5e16ec2e0809f0682005c10d8f63036610145e68d1f1a7e0df41728161081e003c6d98412880b3d8c0d98341002e086c1e683b50082032c20d81e887d70ed427f8846879b01042e2834107d601741e682e506d211ec1639079080a0c5223dc3eb00ba0d0404f80410b8a17042dd85af002e12ac68f814b06d2101c0ce847b14ae29345128a410c96001c34093ef0ac618a223dc01706820fac02e84ab0082170404f8d1f029616ec2d7800719c20f8c4b785d7106e3a5c65086290e624fa21e6c0410b8a0da404f834107d6017468f8161088a0fb400b840703660f3410d82bb08f3003c20ec45d083a00e21e6c09f06820fac02e8d1f02c211141f68017001e11741e68b89083b120425643cd801e01042e285c1013e0d041f5805d1a3e05841e6840703f6101420784450b5e10941be889d1b66360c0ca440f808216bc2e0837d006e0a5c14a842110e510161f5805d080e07ec04f83411a3e058422283ed002e12ac02085af0b82101420e837d006e0a5c2108d3b10e233f2203c09f0682347c18d84191ec50fae02085af0b7617041a0801707d611cc251849d0956101c1639079039e103c4428cc906f9103e2078a2d172628aa207c40f14362e4c50e440f8a9e159c5838b932bb9101e0038ce107c625bc2a785671e9e175c9f743eb888a103c1f58037008216bc2dd85c10b8a0d0400b84ab080d111604f83410102059c68f440f8682005c2558017006601042d785bb0b821714203c36906fa0da414e82c7000e33841f1896f0a9e47dc2b4844f0ace12fcafb85d70a6257143e7437d8682005c1be821a87d701042d785bb0b8217141a08017080e01dc01c84ab07da0aec1b4842104362ab41f585470fee140425f44078082171420383690072027c00b834101ae0aec20d83111ec506561a080172cba06540144407802e0d0423d8041019612ac1f685c10b5e10842dd85c5002e0da40ca83eb887a172a0cac0170a8e12fc06dc45d001d010604f8341002e036c5e883eb0d06021403b81610082103c23d8445080e13f4003819506d211e227ec40f013e1a0c0b0801706821b64289803888f345c4260942709fa59740144407813e005c1a080db00ee01043418161081e11ec2034445ad0e165a207c04107d6103c16094510051103e207809f002e2f441a080db010a001c0ca836900ee0fac10d8f630312003c0e081bd090211149c68028881f0fac00b86d90912130c29d8029037a0b047b14041802e01042078df48083027c3418161002e0d0406d807717a2108423d9687002e0d0404f868302c211ec5e880db00ee0fac020847888f706cc9b7803888f3005c1a0809f1e76036a020c421001a1b0c9d7859b102e204c0208bb5271a5cf221bc1bd05823d8c207c6d9081d1086003861a8827001c0ca92cb008206f45da40bbae76211a04fc09f0176103e376836887d70d0404083e982ce358a1b4c007008103060d982e3076a4f1205dc09f01820d0400b80bb006a028c0b0933f23d20da4006923086d303041a080bb02c2358c040809f002e013c1b484c1088e564205dc09f0182024c1a080170176358c20984ab02da059c1f48039090e37d4295851d0156131400482e5179a2ed40f4819d037a086c01482c70842103c234887108f50fa60608413013e0d0400b82bb1ec6086c0d983eb01425a1a05dc09f01820d0400b808500ee020405d83e9009e0da4260848301550fa600681b322ba2efc01c80ab090e48ba1b4c04f08ba2c4401482c1086d) (ReplayFast.packedGroup 6 0xc4a24ec3e106dd07ee02081fa8417082c2164449901619a43358f3b179907ee5cf86d91126224443d83b500fe0cd40fd8809103234fc2fd83132d3e09b40d985d10b9a13ecafe8db30a4a373c01484df0072127400741fb912221ec1da8335089207ec6d187c710160b9489293691d6a00d48378c908f8f0ed419a8da3112201fc5e6831302465a7c1368fe52bfa54b2185c48b0b3907ee333880d03f60cd418547b98f96279226dc147197907ee3338e37152e0ed419a831b062a54ec17082e5001e4da43e386c102be07ec26d4449876a0cd42248667152e38dc3dc83152a760b84172800f0f8e057cb6247b988920cd43dc830b86165d023e3c667007218d480947b9958e11262248891076a01fc19a87b90f8e1f3632f92da8f8f42dc63e47b999be4ae43b4444980fe112427f84fb0a02224c2e38335097612148928bcd0f375a7c2e8444990221b5c4468b4488231b4c163821480ff01fc1cf8411082613eca9687c680ff104419a8315062601fc0d9800f0822104c28084fb0799104e19a8deb1622104a208c2e305ca003c22f82e505c6202c00787530f361b642088c7d0eca0b1c40482e505c6202c00783351622121465c86bb0c6a1f4c224479b8db2104440482e505c6202c007833517be117c63e87b90ed209b43cd47b990161d4a3cdc769058208540ef848519721aec3cd80070f75112621681390891104620882e3101201fc333800f08be121465c87070d751d4e27d8cb88823199c20887c7101238dc3a992dd0f711f1e96e94ae8f730cd446f93a3295e1dbc3ca911e8ea70cd47048bcd2a760b946ec800e89b7047c09f842288230cd426d84110f9a2b8c54b8e090ea60c6c08f81930416108c09f83f489b71b34369833511be1eac0ef87c70cce382469f86c5093215da208c7b9066a00e43d487cd152e38242088bcd022654ec5b682e5001e136c6ea47cd8d9a1b4c19a88df0f8f4b743b747b9866a057c96e83ec8f6b1e5433387490fee1ece27b87128f6303b42e847af8e9215243f947a79a42085a3d2c54b0c851e8e4498b39084d1e5e2448dd28f1313b465347878cce3eca377c1cd00710c3e18786ee8ef3021c01446718b82005c33847738676005c37281c12c0e45746198d7117c11d8e427828510a51d6e1a08b628e833c4c486470d8e1a002c00492e710ea14a456a91811b823584734470d8b122e9497383ab0e1a2d443b080870326427441386930af11c363868ba525ce222417083ab0e8216e43ad80290ed2021c11d90fa8eb714042b7474b810e2a5a3a0d2e70e1a2e9443a888d11160b841d58d0706ea04fc3a0819309f614042e5913f1b660fca3a0c2e106ea209c38bc56f0ae61404537470d974a4b9c4448875111a222c38682e10756009c3aa82631c76064c683837500322094413882101f23f0c2b783f3101a00dc7e08aa72aaa2c3a386c3ab067e44e42c447099bea509a37fc00714b11be66938a1a8de7177c361c72d106d1ae617e82f9021a096483246b3902a1a2e366865f0d811a261918e468ce3152c37584c28c730b1c3758cea8c5716e41f346258b7e1b9c7f94623804608cc9674563867a158a30cca270bae29b230bc8190b1e05144cd406b80d6159a30ad34f08451846408865f1c4a181e96086c08c0337f476980a3160517ee4048807066a4b6a2f7c8091e1117ae8b88df50c79175640988110b7e1b842a588952202408c01b8339229e4d7c29584c28b8b22642df913a8b030cd4b7045618bda01120dcc5b50ae5067e256819f0372001c52141b9833e06e42f48af913d506e60cf81b90d9e20445928561000e312c50a45618ac60cfc0cf8007133915660038a14833f20cc2b181b904f61b3c4088b25033e15642b0833f067a1a7c2f485ed193a3e2c5ac89f105c2239c9ee86670cd2003c2c083a72ce9165e6d58c7e8b033e6462f45638ac6276c2568e170ac253344ee45638b5a3e0a2b0d145095a27743678811164a275c0dc8c4b130906e62b08811067a06e425689e9165257622b0c4a30ac61b3c40885730ade160403f800f0cd215822c0c2e327b915fea848a148ac716e4251456188822f9a251d5d1033f1b3c4088b250b12128c0cf8559895a2772297ca290a9e2862284c0071d7513f64eb916b13d112b63678811112a4332240c37506de04fc8434303ab46275213dc6cf102209ec0dd8e790902033c3e988290b7e204424080cf0f3a1b3c13d915d0cbe00340dd8e790fa6331c41487570e8a1dc43ac81cb067e1a6459284fd060612b4b4f884f0bd2173a27ec56d13d612b69f98240890311cc2568895090112b632f86cf04f606ec34c8811092e20a2240c27b037639e43ab86cf22ba0cfc18e865f16162044592887d104e1f4c45984810957021c2b944818cbe1a6418189dd06ca12ac4eb89e91e3a2612181c44f27fd09ee2568303091e12b4181844104f50c0e32f86cf1022033c24084fc84f70c0c44a88110d9e12b443e865f18fa1a5427e87d304f6078c6d98d82860712b432f86cf102230fc41584fd08822f841818afe89fb197c5f280ce895b197c4088c7e895727c48e789ee8947275c2b089e8893b0b9407494828903333c3e98fe288ff1ba459b447ba8ca0c5223cd03b291a20e223bcfeb24720dc2222cdcb0bd232fa203c5a30ade1bb468288130b462cdc2038445161e)) (q (ReplayFast.packedGroup 6 0x23b43f785d081ef022c83e83430092015436b88111052001c0b981cb007203ec35e86bb03ba0804242800f01ee090c30188728487003c0038829009227a44518243092a1fdc38e90032296352c8aa80d48487003c8da85748397122435f8205098614fc2a088a281f703ec01c417381161b5c408882920fa0d0c02a80ab0092001c01b81df039a4d349538fc102e6228c6d982bd15aa0fbc2b7829b09361e9a0b9c1b92a3a23b49cb40fb9f8219ac40580f72282051c32e94e9233d03160dc85e52a3902ae2de834720f9022e02b808b068e25f2052cb8f13b5022e02b8811014a30d4024808b014a015c0038529095a4484abe40a58116001c2948049014a51144f48479137e3b5493289d2814b0d0c00380a5113233bc04440a5969e015a045c0570dae2044003856300aa0cf40528fc1011641bc75a84a5090a4e2c007408b814a022c0b985d28117015c2b186d71022001c07d80ab004a022c0624173814a015c2b186d710225a7c06280ab00ae0294b4f80c51f8248fc65c40c5a24a05cc00740ab800e134c07d40a5867a015c02a88110dae30fc003852900920b940528633113212d2052c04913d2576c048c9e31952277a044c9eb00e31f6c6e2405990160b8c3ae404981a602ac02b8811000e14a402480591116170c595882d176e0d1404440598092034c05580571022001c2948f53228a511c181805928ee01c4ade405981a602ac02b86d517b60314052404981a602ac00385290396090c44580490606016419e89eb19de2794038d0812a610166055805700e2072c121888b00b201247a08007015614a418180d300ae1b5406289e513ae27ac9ea89df13c62e3cb8889a880ab20448a9404980aa172c2f480d3009101560e582431116001c055852900e2002c02b88110122138429285230b9a01542ce80d30156001c29483032d32300a048c4fb08950166121888b039601c405580571022001c294865f1e82203402c85d10b9a0244734802510ed090e06980071c620fc20e5c0ab00ae001c90d888d169e21141f8801916722bc428084ff1d9a31545a792d121ae186a038c0ab00ae3f040388811000e14a4aef80ab00ae01c40e58fc1048514b644590d6848702ac02b86c9102214b42e88ecd0b96045c8378845111610820e5c0d300e2072c66f8cb7108d072e03880ab00ae204400385292ba6315c0388007015614a4ae9929882e70cf453f407181a6001c0558057102201c407d84d3001e072c42385292436335489293dc80e3072c42088250156015c36486d7108e21c4408817306620ef4269808b224a01c440641cb81a602ac02b8811000e13ec07d86d70d921da466f826f108a222c41292b902e7034c05580070a52527207dc0fb24563efc0e540fb8a4e1eec12180331f8218d205ec11d04d60c441df40ab9bc2278c05580d313c902ae2dc88e711164ec438680d30ade15cc9cc80f301f223b40b989150156346caf540ab8e1a239c445856f273203ec07c857311da4ec40798173122a02ac05e8f9d13bd02f62b9870d0ade4e6447680bd017e239c44580f9276203cc0b99177080e2682055c9c709ca267c20380ab1a3524562378b51261923e694f94e891cf16247fc88450b7a4c2c69c907083cf0a540f348e59be627da444c895111123667ac8a1286cf0d9c4ce48d38e724072444c82920ee20b2415ca3714761c7c51e459b801a002c40985ad090616542cd81451a11207e0ee8b228a5b197c245852d1c491d7617293690c0d18c65098a031e7a281a069c0d30d9e22249c7805681a722240698c1516f621141dc9325226e4984318800713a6293c5008a1512f626e2318c8890c6221149928c150e8e207c425882916f6045c1dc91370eba20ac2e180909057222431880d3264a20ac60a8b7b108a0ee41a4481f81a622249928631105630545bd8845077242fc414463191124e3c1f540d3982a22244228cb30c62203c40888131cca034a318c889208218c460a8b7b111221141dc9137000e1d1c99281170eba024232ec65d1f81024604885d10b9a14942708669197518c64448829226e16d440f860300ae17fc3188b03178a00e221bc43713d5230e76c89c68a5b16b436a848b17b614b43f644e59f3a26ea113c2271226248427248bd8dba33ca453c16d0b82191a303c6070d7521e61718878912f0cecb3b4885800e293a441c9c30bda001c4e947098e12165243fc3392165071633281c48c1b197c63a460b85ca01ec18c432580f6003a0a7c60b0c1902de19280b7016a053cb35487b8a5a108243cc2e105ca51ac95d42cb884e10b414582ca8c1b183401c48778d922aea0cbcbed24ee065c55f4873a95615ba358c00d001254143588696863f2ad417e90db06020b641c69014860b0c7c0d4864b18b21a0455a82fd09e61154401830490e3222c420486f8efa4d8c3e44453915a114c558486785c20dd2432c66715fd218e1c791a090c3204c248906f2661217e0848ef083db5c4c39a81ec827f0dd41b7813f07e521762da93510ae63bdca9b485b8be63dfa42cc23b2e1921563c883d710a120fe44d8f42906b11b46404827826e047a410c48508be12ea40bc03903c24c7c3d5829a8ff319a424787f1a9f218143f6d3af0c2e53e23f5c1370c7d1f9634b869503862d723f0c65f0d961f36837899a8f8f1b343e645fb9012) (ReplayFast.packedGroup 6 0xa64a72499380da264a539c84b1dd529c612189a094d3277c4f1864d1bce16e47ef49cf9bce277c4f1907513ae273c68c8809151a47144dd49cf867e2a344dd49ad8dce152c2df87fd106249d42f546a787aa3512141c6a705061a8a4c1c3d52451260601285491fa525ee0cc951c92ef476c90189770be61fbc46885dd12a25b1a4bbcc9b12db3e34316496391360b1c4b149658e5e34448638fc9185d258e2a5927e92af03e454847bf8fea35bc3df459591362c0c8628b0300720afc3fa441183661042050c819275e165405180a10f99252e58187f6927f11a42ba493b8b82446a49bc5f7235d24d6162802892571b442a087f2924f2e743c7908a82bb04940ae49218d9a0da248ac16d11361d6a473cc3d0aca3ab480b4709902216b4754848b11321c2400c834320f9170e2e18aca915f16d484d48a78b6a2d2243bc5b91c2521ce44c90d68a9b17d45b244a5891617f4a7c447f8db62c620e2c46d2e7615345cd869d004e0712222c66328c90c362d18813061a11fc61a8444877f16f48588347009212942b78573152e02f41df819904ce459a356c1a30d5a3f2a438c7e71c0121bea0494f490c7146413c88d090c316b44098b7300323aa462a86d509161c2431b958290b7177c62284f3106d20b68d386f3180a42ec83688508f271e443c947efa0d2578a3efc7a70f762a723edc735071606ac7eb47bb87aa336a3d3c7830f270f4c428475d8be6049431446c985b2019c17e46ad8ffe200c72e44539da219fc33e81a308a51a46334866b009d1a3e80387e48c37186c014468d910e229a31dc07f1fc5186eb2b80788c1716dc2b98ef700f107b674388ae803f007c0f64175906605d2249c64b10dd112e003949a8783001c63441718642218a07ac28d02e103be04794e681d34ac4024400f81de003a053c0e9001d023e07a800e80eb01d4007405180a2003a01dc03b001d002e005808e8013002405342e58d2212f2145c335089508f65608bb0846f213ca1194928423003424941e7885a0a2c213419598ce295a0bad5b3233643b4501414988c20842029c61b000e27ac35b89d50e8a014c4f289dd208a3e548298f7e827b1d344f486b70e3a0352089c71d294903c671b8528811b319c2f88f9510b5014e7c4874500a6279202dc0930d05014e029800700b61d3435b900701fe03c44fb8a1d14ae296451685e5011903c6022861d0e3a1dec07889ff144a28cc7718c670bee1f247ca904d00f503c63bd80ff0e3a20e407889ef082a319c3e487cb1db62142078c71d106e1dec7ba80f109da1f22078c77b01fe1c7455887c91f2a213c7dd8850811b3e5420a8f75153a386466d407b91a23e4a029d007299617f402985cd09be38ba029c05300b61d4435b8007200e1d3c3a687450e3a1984a6585fd2b324d1c38585cd007229bc08b81132546227c03d880901e204f40a481bb011a14c42d3863e8293066c58981e72682388209ec1b52af503c6951889f267216ac31f8531011a0d046b1407b8bfa17340038daf00f63f0c2d585950c7e14c4250945706820236a4595cd011a280481d89d2811b43244fb877b0f9101ee2d3859880b71d343a286b70cc2016c03d84dd0e161c1c046803903c2001c38e929b1012066c0dd81b50291023603d8751268d01ee02d866100f6566409e407b846e162a02dcf890ea21adc330805b001e465426f93df0bd217f40ca87ab047a25b434686be80b71d44acc900701e217342e887070e9a1d1435b874f0e3a1984046911d0d1e001c078814905ca01ec305817500b5052606a948a811b03c42e686030072001c2fe85e9011a20240a4807b00b602a40b4811f02eb0de430185fd0bd220e43564149847a1afc0ef8e3d29865224227854f1d1a024c096805a811b00e4003880d133651b4172847329863d3ca4440538ea21adc803874d0cc2023400480f10b9a217402b88111e82203486b8053113218ec1e0811e811b1d44330808d001e465426f93df10ba015c40886c9290a162a046d007029202340ba8057010e06e20bac2e30cc22bfa0a4c7510e9e198453781b900ae20443648149101902363a890070ba256649a38707007205d402b8e15011a06e20bac1e102e9023679a808c8d6f001c4f593ab200e03cc2e885e90c691ab6519809301523a349a58a248cbb18644ee463589be1c2c560933706ed186e3a689e88bcb153c5b3456188c251722aec16d0b8218fa294c0390f522f2a292c48b0b5e0194a7c45238ffe20dc2ae867c896b001c9f444ad838601da145c28b269d04d63b1813483cb06240f2402d805600b43c944a58b7a01242b98083020102860508fc088f33f0435680a1275d0d961b2886129e6123c3f6444b8766108a1f7c147161102ae20380aa848716e486a420582aa18b2100c00719f902ae2d188131c9620bc1a188a28117022c2dc80aa8397202c64c8fc082e72c0c35f40fb93ba03de2b089da8157022c05586d710220124003805520fa20a41a180f702e603ec06288a281f71e843cf80fa82e703dc36b881110520124003907d068605cc45187dd0396081435b84c283971b5c04580f7102220a4024800720fa0d0c0b988a30fba20843ef8b030d82072c4069141001e15bc24d934283971b5c04580f7102220a4024800720fa0d0c4518b030282516a0b9c0f70116015405581b92a3a))) (q (q (ReplayFast.packedGroup 6 0xb54176861d113605b402f863100e620146fc875b079659a40bd8e591e19010e01f818505de0e1416a804314c6265c081903b10760ca48288d431f72095c27a88b711923c341af88f111fa305c034404385fe0bbc4818063070a20ec81d871d007e067456e80430ce61a74227840b1062018c0f5903b070a20ec27a803f04ae0b5450c898b06c635241948fb9059a22dc47e88f100d306bc82980688087240c1c282ff107640ec01f8de70de2010c9e6867b06c6102e2eb8ba7131d0d8e1c2898b06523ee41af404385fe40ec6f386f11206018c0f58385107613d401f825705aa156c7f082fb1d8222dc466863111c6244c402840b00860d7e81d8385107613d401f8257030a0b541948d43116e2334786897311e2244c0d1940d20a6039217fc2ef13ce18741c2883b00be3f84126cec100e70b5401f8385107640ec27a8631100a095c30e8ae905f5017e01f903b04ae0e1441d84f5030a0b541b1832705f63b044b98ae9049900fe16a838505fe061481d883b09ea043c02f867300e600fc45b897311e2201437b8610849b40ec17782d5100a3a8437b9668807f0b541c282ff1076043c81d8cad000e0bbc1268f2906be04ac01f891119ea0394477891f144629ac1e888e094470b541c2883b1e5224442eb83cb06da32b460488eb85da23ac6fc491185aa0e1417f903b049a0d7c01f8f29025620ec0878cad12060ca471448eb93ba275c48a8fe091c33a84199407385aa0e1417f883b021e40ec65682ef0abe010c475824d1e520d7c09580e511de238403948eb8086157c08784f5116e238c039405f85aa0e1417f883b021e32b4177805f0abe010c475807380e60ca44f348eb870a20ec81d84f5000e0b5446e88e311d622dc7e6824d1e52293c1ebc35f07b2039202fc2d5070a0bfc41d810f207613d465682ef100a0f5c194805f14964084b6b43d785aa40ec6f386f1070a0bfc4ef83851076043c81d84f505aa3f347e588b7119a23c4471891308160f5ca06436d93ca06160c2855b070a001c41d903b09ea419c176890306da07ac1938eeb1d823a4a1b6c90306da40ec39883851076419c69e891092070bbc4f3418585de2bb400387c114460e7448188eb234a29ac1c2883b20760b540818ae705fe157c03383d7100a06141ae4aed800e1f0481d873120ce0e1469e883b06da2bbc513810312232b9c082944b15da05ec846891095cf40ec3988385107613d48338d3d05aa22dc466863111e223fc4898805035e2bb40258ae695df0db481d8731070a20ec27a90671a7a0b548d2839d119a23ac48188ff15da0f5c17d8327035e0004573c17b2b2d0f5e8d28385107640ec16a855f00ce2014072812b15cd0db61c28007107640ec27a90671a7a0b5465682ff0652043c45b88cd11e2238c489840b0abe019c4028ae713d606161eb83d9030a0db2573d66928162b9c0c246f58dea59a2576c38505aa0d74a25827d0de92bae510873114352ba62af8f0c90db192c515486b90da4c744354a718dbe45a2418c6df1e0518c612b935d02fd0fbe83783ee85df0bbc022461186b60d7c0958e7c878b0d0c6c242ef8c22277c1c28631078a0b5417782ff00ba3992177c3c505de06a4367ca7113ad18c6318917d13c918c64ef86119e6a0f16773861100ae0bbc1c2883305aa0bb41a9863114062ba48be8a0f0d9e22542df8831063a0bec6c5806d134a0f144c44ae980ae204434f83851412394c32f903b0e3a1a5c0ce8cad063a2f0a177c3d105aa0bbc2f48e509543199c55045e397fa0f44a058105151a13d4031861d0bc52b9e01580e4878b1b5c2d48e2b078905fe33b817e92cb259434a4ae1a94639a42e84adf85e2545a569c0f915a52b763698368889719b426f8cb908952b6e40c830a95ab3274596814500112b3e7bc94b4959b3b3421085ca8ed71a54911876a95931b2c1b449819e2e0da45cd49658cc63cea3bbc65105b70b6c40245338a661ddca9247b1823a1ec426f94b490cb1cb44b2426b84d63f3a370d66d0051022602b86d50c4a27ac04486e1157902260448acb13d50226044861190e6015a044d58f00ae0ce4629861101111b863338ba08c23189443245eb8dc217ac4c0833922ba36244f5805710e6184423989db13ba473c4ec45eb9302015c2c489d51dd617ac86b4981930227ac5648abd159716241204ac98dc2015c312866117412b1e2a2846b098926064f58589292d18966a791248bd7226477541918d820644303429586de120409f82950d7917567fc80568a5716fc295909b00ad14ae2ea85bf0dce2254418854b0a5615d40668ffe8a5722543738e4b115e17542df88310a9614ac31280cd037114ae7f880370a564d7a2eac54b112a1b9c2df80190c4a131422089810baa11c44578e4b0bd5175644a86e70b7e11fc2ea8fee867b0cf46c24097812e02545424ac5800e26e255fc007114505361ea814d26cd2af6ab889e2955b533c52c4aa9ab8a295a552c9e5165e278a550c7950e292a7e19294b495372a6c93b9650953703e456d4a99876a15660f3831288ef23b423b431795320c5a28ec5ed0ab1102e03980010815071623686e10b721314260851d03892a669029124952b2d4404383bd0aee1a4c2339394888b199422247e1903237f42d780a30fc253e2549ceeb0b122752544c66729e529fe131837294fb) (ReplayFast.packedGroup 6 0xa2612c87c113be379c16689e12d7625dc092885e84e7001c19b881d13ca052444e855882930cdc5e683130102067498b89df18ee04044f140c7829227a40bc815904d20cdc0a489e9062606745e680c702c2059c00389eb051209cc4f0931713be2e5c1688b3084e70a240208337089212b40ce8272851306740208337103a0da4564844904e7277cb558c7713c62a5c9678d6b29a905260b0814b03c627740ac8269252e276440e95d90c5217a407d827313ca052464483688293056494b81e313ba27648c289e32bb20cdc63589df22ba0522139c6290c5e142c298881d0f82001c1a589eb0be6462441d91cb04b214e44a8895311a22ac4139810d007215ac243922684d345d4100c3b513d2078c1bc95db1075078e0ac816d0b8209a40f192971a2a2c420f1c26911c6078c44d89e502b2170444189e9000e27ac0b683f713b2080468a8b110512276c2fa85f70aba14c429f8e1d11962344497839d13aa0f6c5698851210200e43b889e307be5bca144c16d0b8234545888883094a33f42e0816d066e0c4c0e18d15267108060f1889b13ca001c4f580ad040209a40f1889b02b217044418007066e129467e855d0a8a222a0a4c31502923cea134c1e31136279400389eb015a17a4ae185fd040327644ed941718ce17943b189370005078e2e0816d03c6446c4f241e38f82078c19b85c102da01041008b110a8a191a100c8e103ce0b2c21394fb2521078e0ac85c102da010419b864511561514588855882b30d744ec9125085e0b844ea82d302b2078c4ee95d908b6505c2d797251ef6001c2f4912c83c705b42e0911b0b8205b402082e102b24494405833713ca09a410086250d96277c398829113d6078c3b88289060e1ee414e8423294e29f41fa80dd028e12dc31f43078e6205ba146d18f13c50a263b889e513be1cc489e8299051a278c211864d060e2c420f1c9e50082189436589df0e62449424282e31012202c19b86c503c60a3c9bc82890e2a108c4f18b110c9a1dd4183c6fb08ba131c65c42919012221c6b4886b18560a4401c42019066080413491251016207423083690d2909a62e0816d106644944058041066e09a458883b1060e0c242a2845d09f6112c06f868d089a33f4253869884d305b4419912505c2010419b881d11c2221c134844b19fa1dac26980252ba5112e892880b0c4a1b2c3b7845d0ea509a619b804102da238444385c11066449417182e11012202c1348423294e4de42258461088233f4362862514fa12cc06e444b906620742258cfd1592488a225c485196232e436287070ec905661ae89d900820cdc4f483b502b227740b688931842210a1aed1250b760d720acc8e313d2010417089d5224a0b4c405855b000e27ac47586250d961b444ef815908962014a0b85af2e4a149426f93ad152e5612225c64d13c62a5c0cc844a91d7414c892842f05a620744f088552406236c4a288ef06d223aa477c8050a9e154c23e8d6491d7192c32989df06be278a471c0411341116e2eb8565205e3dec41b883b09e6096422d484390862386216826905950d76042835c8ed711844058ac90d2a014c3b5488b96223952441c16d00820cdc449911b153121760b6893a814f057ca9b80a7023d028636c848b0b5e02823f6c3350aea175636f81c116221d646ad452180ae16d444585d489771b2c32f848b171612ec29087ec906338bca5a44d591062712075c23b0466023c07584d500511f86019813e8eb71bac8b4473f82c249c434146f7843608740ee92e48deb03ec99146778bbe380200acf67002918c624587e08c2315dc23784671ff64e522f1c4450aed157e163855e8aeb1b940e08313101648ca2afc34120f1003e0078028881716dc9a5808326a10f5e36f8b98870b11cc99d436d88be15ba1b1c74515410d7e7628ea312bd0d7622f8574855b3e04156435b94da5184689427f8cc209fa199d12508250bfe7b481d11726145c23e42cd8cce40c2126d09f0c51061619a8bac825719840298980820b014c5cd4103889e5ac2072c2c1005101ce5bb802880d303cc54d405f8d2e06d40df885c8097137c56040438b4e129201fce150ecd00ae2d9911a8003001c4f5800100560e14021883b05da54ac6fd806300be0932000c38505de010c41d81eb000229e47604001a0760e1441d84f5007e095c16a88b70c6223c4000402b85de010c81d8385107613d401f8257030a0b5450883d12cd2502c0bd8105119a22dc602897112c2012c4028e59005607ac2f1404b84ae19dc37b873e808706140258043007e0e1481d883b04ae13d403480732cd205ec07281eb035225cc37b803f20760e1441d84f504ae301400382d505da20147758e591d25039681d8385107613d401f82d50c6200ac4024073807e40ec1c2883b09ea095c021804b00d222dc49188e305de02b41fb82d51d4218c419982fb100a157cb8e406985de0614531838510660b54176835301fe17740828ec1147e0d7418e889b02da0f2cad4404b87ee0e1416a883b06da012c2ee81051d820d741e588ea809740ec1c2883b09ea00fc12b82d5116e23c4034806303d618c4000c805005600040bd83d706b500ae01f903b04ae0e1441d84f5119a244c46488fd116e23c416a81af182e503402580e5005604ac37a4069807e40ec1c2883b09ea095c602836d0086)) (q (ReplayFast.packedGroup 6 0x14e00380531de9099601f88950dd220a202fc0531bce2a32029c0570946099437180530cc2017a132c00713d6015c1328abd18f60d2a251c05704ca001c4f58df3069727542da803f2a3a0d2c77b9355156d11fe4e5806d13290a3e15488d284f708e4b5941fd80163de209ec03f111102262ad827b000e27ac01f85bf094625ac23f85eb051e022402b8acb0cbe00fc3b88abd26f604f40fe883c894709ec01f84a30953225486c44a38ab609ec00385bf011226ec2ad827b000e16fc04484a3095257244ea803f2bce50c44c289e5000e27ac5d58a090e6220e2254c8330ab609ec00385bf0112128c44c85c52bce001c86b918a811300fc5b9808884f7001c13d44a38ab6162213dc55b00ae156c4f5827b094602242c48752894709ec2ad84a3152509ee2ad858913aa277476f827b0ab6277402b84a9094626ea13dc55b007e14b461a920900ae09ec4dd452d807e20cc4ee852d114634a4aa7452d8dda27742ad828f0b5a015c32f852c8aeb15d463e846b162114b66eb89da8a4327a42968520811f023c1b847b1970234323ccc44b28c90f9e22c8680852300fc2dc8cec851f00fc1f383c5052101f6147807c8ed73bb4213475f8cc6110c34a42e385c646723a9ca7313a91d0e1da87428e970e943a1c10101e63fd40258a9a8db7049477846c58b4a0fd457190e125624f6c2d286c48d9f020c1f446c5a162460c08086b789ae2ce2348cc9d0d1f206424586130f9907ee1da81fb108d1a3657190e1256219843a6869508de21ba30ac3270c290fa61a083e88c6b0194078461789121504261461583520bf2300c38f06023f5402e8681089e15e22d4c391239a20e22accb590be217cc2ed85dd153914ae3338d0b1d6e181a292c78115051476170905682c700dc019842081b3058c93880d8896f483c2bb44b390c63012256ced3193a2cb4368879f0c2d051e0a3925a894f23344b88742894b1c7c504445b8cc21a3a225c2e315c911263488572886f22341a443f5a1622a5a1f5d27129690f861da903c862f021419d81c1062d099601f85b508fd0186011806104ca2c2a1e4cf7901b10f06041811e877f05145fb427584ea1dec8cb884e84eb310413a8b3502662a0c3bd895b283a20e441b81110496139c55842758ef61f2c13a8c2887631dec7c087ca8613198c3328f3a847b06cc0c2413ba2be49da077c1111e19019601980f901de0034184806505c223e2032c30901de003407c813b1d9a173457084d300ca0da4985875f108d04ee184800721ea08f409d80f902423ce44f48de70762274c5468a148763213c4f189bb10720e3c4638a06866f202440584851ba504ee07c85cd06120f844ab80ef001a03e409d8ecd15c2134c2bb856f06d24c4ca76802304ba47440688422861355cc0774307949e471c52c40ef81f217340778ac1028e051419b8ecc81df2b0401a962f028e3b34270802501f203bc9cc8d570aee15bc18385bb241d0c1e1bc823d01f22d84a6b89e8847b03e401a830706122b0411e8377100e17347668145066e138407784fb031620f219bc0f906e23fac26b94390f6200a2184c3090d6e080a184c4670cc6003419b830701f200cca7482e106120da42e64309a44624841844369801a00cc11f8ecd0aee409c269930b023a4c4c1e4433781f200cc01f9355066e17347668147069615dc11e84d309be00a411f811d204d08f69aa823d01dd0d2e233823d27310cde01f80f9066e119c560823d28f63faa19bc03f26aa03e41838feb10160b8491186e3061357cc34d826f14fd0c1e07c8ad885a31cbc3968c04859737e44f342919e6a17aa144c38d27e1096e69a8a1c848721b4516423b86621d2c2b94069940e1474502403f901e27ac7ab803f13d2034c4f2877b00d227540748ce28443275407495a301a626ec21b83bf2be101a601f89e904420ebc4048068844300fc4f4822101a620444038049152e0f02110c03f13d2012426b80c5ac0200a201fc0c51026276c3b8803f13ba203c92640c5848603141f58a69100e1c5438984d709be08840148e8f046639944ea946505de26ea110c3eb052227940628a69100e090c38984df0e2a088440789eb007e204c11d89d51cca021c4dd8eeb03d62c84367423b9012201ca29823b01b654dc4184243844203141f5829113ca29a440789eb007e204c07d871d1aa62b3412189d501e618d2121c80f007e0a444f283eb1012466c4eb824304b63baa110c3eb052227940628a69100e1e64b16822109ba17442dc8716818b3cd41f5403f852227941f582cb05120b44029803f01890b46144829113ca22541f585b514d2354c2b9811917d50a2614889e5112a204c408828913590b2e14889e507d616d42558807059629a46a988952b86204c40889ac85971b6c3b387e485230fac4198f57101e27ac3e08f3525f90a262d490750a5505d60ba883684e71de495e42699e9e276a078c6d90cce03c2100c6690cd649e20f1c3350ae903760b080a301b905e62d78601091624cc9d7866b1ef1056601b94a70c29052649b8bb2818f0fdc0ac81e313ba031c2dd85af13b208044ed80fb000e27ac09a89e9029205e2063c8e303c60564020833707ee09a494b80c704e62f7c40e89dd000e27ac1a589d9015a27a4aed918910763a7c38e831500ba159c2b59417089e13cc144915d12c9) (ReplayFast.packedGroup 6 0x33c78080d31dfa16e47c48be1285e04f4a9b8119108a0684452820d0412108a067c6cb0cbe2e6c3ab80cf102a3e24082876708da31f40698f5f19621c741678f011b6654dc54383690569033e365865f1f463e247af80cf0912097c56640cf820a1b2c2368be10cbe2e6c067868b0faa359a09ec11d1e010416365865f1dfa16ec2dc8f891ebe11b45f0819d17361c7408287571f461d140ac81bb031606240c68bc9027a15dc476826b06e906662f482ce827b3baca3b95ad02790566365865f173604143b3846d2ce238f209cd485047d0416365865f1dfa16ec00c846d17c22e6c0d0810516a215dca9b818d23fe1b2c32f8f5f1dfa16e45cd810516a211b42bb808705961d343b085bb003206847c48be1033a05644dd88a5261254cc09c4159810e0d3ca9b818d129a046413588ed06ea05642708acc820b0664082819e83433e2423686cb0cbe2e6c04f8cb90a365cea0cfc6cb08da2f840dd865f173650bc2bb8abb197251920ccc6cb0cbe3bf42dd846d173638f4082942f096d0416365865f020904f64fe8a01137a27fc4fc89f1130e14b44f9413980ba0bf2074c3350885034e3328834815706d4366926281171e543fb4089828a1faa032c017042e16440ee803900f20362031c65f0c760c5c9974057858e1e543da8413066e0cca02ac2c7084a2d048b481391605014e89285968093192c5c9828322dd00fe022805513c202244f4806513be015c02989a100c600fc07480490b7215bc234823b13760d2462c882f0e3a0662044c06500aa278401f883325fa12a4032805700aa278441992fd14d2277c02989a100c600fc4ee85b90dce18ac41789d706923c94b5d808913aa0b846d5803f284102262ac8e5080cb3cd402bc05700ab019402a805300c61b5462983490112034c0cf89e88113018c03280530daa015462988610691019602a80630daa4ccc384405580aa21cc09e4055800e01544f4806501f603a42c4954c80cb01544f489eb01f60194386887f1b9501964f4805300c625fc21b887680ab27ac05587c100aa014c044808b13b225fc19c80650ea502ae02a805313ca034c4f4819f011227640558eeb00ca2752055c05500a6018c01f887d1c2e1e7499e834880ab02ac02a89d90112080a02ac0ab00aa018c0298019134200fc43986d512fe21dc19c8417081a223444089bb038a27a4af389df0a565a444f140ab815604f6290808913b2018c029803f0daa25fc1a4862503724d5c40640ab80aa022c4f4803f0daa01243338529006e1eaca4f94851612266c7a68817259e12140b1966c811702244ec8833000e228c43b405580a6018c06989e9011227640cf8055069225fa02ac03f0c55014e0318985007e014c02a89dd015627940698563186a27a44dd808913b2001c0d08065027a3cd4045413d8dae00fc1e786671cc653c42208a868157018c4c2805513ba014c01f813d13d2494c0559041165221d44dd81a1007e18d402441a1883a27aa055c05513ba014c09e89e924a6275c05589db007e094c4dd81a10e1a21d44ea8e5713d5094e4ec8053027a27a492989d700c626142c4970313a904f63e0808913b220cc02a803f052241041a18abe8157011442580530dae00fc05589e501a630d44f4808913b2168c186813d0cbe0d9209ec0d313d202244ec8053059a29a2055c84b00aa014c36b87c10156276404489e9027a494c4eb413d9096015402986d70f8202ac4ec808913d200fc09e89bb00920f3c9d69383289d04f602a89dd00c626141fb80530dae1f04055858913aa0c0c75f405580a61b5c01f85210112276445385b500aa26ec4eb88af13ca04f454789de827b148404489d90b6a3bf2029c03f00ae04f44ee8521000e16d4132883319fa0f1419e8053137504f602b813d06860a42101c0e913d104f602b8063007e080c14886ed165216e418e89bb04a604f44f442538c3a034c2dc80630092103c2b9856f09ba01744348aa68407015c20380570b4627a4031803f165226ec09ec0070279018e03182031375018ea2c80628407094c101882500c60a4410180630b7a44bc177820380c616f401f8203105d0bbe12988251342277c03185bd12fa278462c871d2ad5094e03185bd007e383c5db882913ae26ec3738ebd13ca277c54789e900c616f47fc406380ae018c4be422188ae115418297131545018e4ec8089068e148419f80631375080e1a289d7067e26ec01f85bd1052080c4f48221112a279454789df05de0d2a101c03f0b86080a110c03f0b7a20a41a28007216215cc2b7820313d2228c1108ef70ece11bc30d4221800e0d1c19f89cf04a652f2101c5bd0ae6001c19f803f00920fd4101807911e60882031c0070b1227ac03189d48b8b326c313883710763c8427792ee8b7f0e4cadb45ad8e6e1e22286c7c30a1a1c9c41c444383823f8c96d86990a0244949d1846708861e6a2cdc309270914b61948839185a35341ca878d0f161dd402f8ac284a701940418d5304a65b4c97a80292d7a01e2251c08106122c2a23bd193212a2c5209ec05700a627ac09e82ef13aa0bb441985730ade117c56084770796029605289dc827b014c17689eb106600fc376882911460c342cd8ac1027a0f2c5a390fc827b11dc2b9405f8bb61b0a029c9d700a6015c2da805f05da04f42da803f112a20a44bd8e151aa5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5a05bc0b703df1e143d040b78ca60bb477587b3148626e45338a35133a10747b486a511761f2c9d0809703de02da3d9c6531a225954a0e86fb026609f42888bb28f4b170c42247a39392272c4e989c320aa27122f1c0cf1e3e178c0038f0111da308c4f545e38dca11b42f18a7a8f432ab4533476b8c061e9216dc2db27111136334848f0899196e0b28b0284bf226c12f46598a8617fc32142b98cb2196a12ec25d057204fa3afd0f30071111e2238ee88cb7196c5514315862a0c640e08350892b2b0401c9429290a1daa06bc16701ad0dbe366865f0f42077c15e86bf0fee125434a42998dbe1ff43df87f505320a4c1b9836f01e6202c5fa832a879f212c42085c3079e17a46884465956e211c331846526150f3e36f879d0b9a2adc3af85ca83ab194c6148c3b03aa0f3a3cec66519991e6e10f851c8f3309f47d447978cbe1b346ae4789a176431a3bfcab729691df618a83130ee75a7c0a8476b956e0dda3b0cb670ac50546433927702a110e6541891d0c9a2bdc6078439185d1d4e368817880d71764035459d8b4a20642ce88ed091e1e623a8c5bb16ed1c3633594f282c7058c2e644a5941e12945064709945e1c7c51547018df22882376c47d12822514456877f11b5091614982448dd31b9434e46e787222ac234dc6950d361b944a646e398da245416543e58596221c1f282bb0daf0c748158c6c8dab29d42b846cf8a16413445a41b18f9613bc3e740658ce2122400b854b10420b0c032826d03621fdc03c80d916051b0e0ef8172856705a431f42ad940a30e4501401f855a0aca00dc01b003d15662ee855880ab1b4c02a41358bda04d2105c5a10415018e3668062801f103c00742758e4209d202cc80900b11aee3348819001a123c30342ff800a0bfa1aec5af2111015619a8054864320ccb574119a24a0462105c35d0415015e375805682f302840bc414d86420532191c3230fb51aceb3d857080e716cc039432b8dbe0caa24ec49d0fc11ac633586b081971b4406540c18dca0302009c6d90025030e19a80c28d53009c99046998b761b3a30bc6d10c2d1a2e3cf892a8ac31b2c2b0467b901621e233cc79f0f2d18ee372973687db0cd41f6409f8d96027a2c5c6670b1506e619d81b882ff095c0bf427f8ea209fa31bc66b103d041e32f81068b2339b42c8463588c23eda0cac19514c90d1e043852c838f199c1a3411980520c9458994af038d00fe01f81188c5700fca9442cb807e0b2a30dc03f2b150c3e01f830e8c2b00fc9824611807e4f6a1a8c03f06a117ae01f889e8bcf00fc4da45c7807e28422e1c03f114916f601f85c68b7300fc52e434d807e0d321a7c03f069d16d601f889c8b4700fc4504597807e206a2c8c03f14a9162601f8a4a8aeb06ccabd4571807e279a2b1c6a70ec623422acc1550c5114b62d085728a571bac00b85c122e114a601f932f13cd149e9f186fd1362291c81489ca8a43151425f408f9582023a007c715001e1c4a27fc32f133913ae38e8a1514b229b44dc8a6116f6536453344e7942a3a9442843bf8ed610aa105d1252e4a120c1df8b1c831753e41df93ae82a3062c0a841e78416079a268d6f90d5512de4898fe6895326942b88a0c8327457c0c94445888a10c2253d157027d1146191903688870b0c1384437835240a430a82f9021a1012218c5770c2211bc3498330883b1df49474349871e0c8c5fe88390bba176c3978e4715621a9c1e98348882f1d1433093a4881f19bc8f742839ffa0b6414144078c960c8c976847703560b644268681115a10c45ca43d798520f3e0eb8181000a303a04dc06d0135081629c8627040a179a04ed23b1cc202741c592e2878b326c60f8c048733472cb94437587a2449c728436d8ffe19e42b44369890e00e21b2c4eb08b10d2e12b8e85180a129c32581a31cb220121a4c3450be22a0a016c5f3005a213a1a3c8190d750d16463884e86871a94354865508f90a86602872305410cfe1408bb2849b14d479f410984b224944a88399003a0424126433d873e0b8418c8315066a071a19cc72f1ee10c5e7a5806f0cf60c7a186c9272c1d0c166f3919a85df30f455a856909e2115460288b105b23a12167c36d2a7d0ad63fa86370fed0a462a586dd0ff50a0e2ab880484cb5c4c7ce871f18261bec3e5849316021144830425f858e0f5a129c54b0dba1fca075d3a10ca6249c86390a71a21003e11c823301d600e426892ad001d08fe37e87010cb2139c28888c4847713fc3d940e591262ce43d1842502d6039210bc3350ae908365a9953e84133e54468839c8407113c2b441c58c96249c3f741b98382166c3b941a18fce03ba0cfc4ed01dd056648b82ae827b3b948cb8cd70f9104ae5b3885b1539035e1a0807501ad0466a9989e713b226ec4c289d728ea2752082ca2517fa280a067cefd0b7204ac365865f08da041478080d3019e54dc08c8abb2c11033e08c86cb0cbe3bf42dd846d020a31f465880cf1e0223b40698be1090a32e48e881a1033e04f40ff8cd90a4e0dcc359933482330464082846d18fa034c365865f019e3c04a158efd0b7623b440688152292067ca9b8158833f0414365846d17c212140d081ff0d7d0466082846d18fa034c780942b0d96197c77e85bb08da041463e8f0111da203440a811902b32aec2e84119820a1b2c32f8b9b08da) (ReplayFast.packedGroup 6 0x91c28289df0c9615ec4ec8471024e39842178f490d45051e243803718da16bc16580170a7636a425e83c3275a172a096cc6d0b5e0b2c00b862b063a1b940608fb7244a11cc01c82bb1e62086a055c57118da022407d89db0c56002c0b381610296034c4f289dd000e27ac1658017063a4844314862d13c614c463389e10db2144c01c84890202130c2dd95da801715c406989e518da022400389eb00b6278406b80ab0ae231b416580170c560c742d7868301be002c7ad8113a3d607f2005c31d0ae231b416580170b5e037c315868301a6001c02d811319fa02ac4f289eb025a00a425c83cb00161b1484089e28017002c238412d88d211748f58f788227016c055857118da0b2c00b862b063a1b94060841b022616bc341922526f9044e2b880d313ca001c4f589e118da022406bc0fb18cd016e2b88c6d01120b2c05080fb13b618ac06b84730dea161c2dd805a81af15c463682cb01421b640698089002e0c7406b85bb22ee00d4a1340d7800e15c463680890596028406989dd13d6276c36c8017063a2764a0b81ef02263b3a055c57101a631b404489dd000e27ac16580170c560c7434c89d90156035c36c80a113b6505c37a81ef1d9e11cc089c4bf0126113c0968d1e81af001c2b88c6d011218ac165869901a627944f589df002e0c744f0877b172e11ccad385af01be34942e883c3248212f2055c57118da18ac16580d313ca001c4f58017063a1b9420d8113015627841be877b053a1f3c29880d713b616bc34184c301460da206bc57118da02244ee862b05961a644ec89bb000e27ac82a92d513c626644f440ab8ae231b431582cb0d32034c4f2808913ba001c4f58017063a028432f80ab13b607bc04f80d724e2484401c89e326c235ca089c57118da02244ee82cb01a6279400389eb002e0c7438e8113053a40744f080ab0ae231b404489dd0c560b2c34c80d3002e02844ed81ef013e01d406b93a9023d044e18e82cb0c5631b400b86e5083627944f5842d06fa16d4050874d13b648444f140d38ae231b404482cb01a63c7c4dd831d0c56051c3ab8112828f3c7c31d81470dd6157c00b82c7043a062453887f7112215042a389e92bb6004c01495c702ce108c1d18c6f13a9034e31582cb0ae231b40a3831d0dd6157c00b82c7043a06244dd89df23724b94690971f01a5051e2af86eb058e0a5c1be879f0025034e069855f002e0b1c375821d03120674b09854100262784ae389e9162a379c5d4814580022752072c6eb058e00dc2a0894b06f9034e2af8017058e1bac10e81890f820fdc7588bc7085a1d6cae381611605022616580170ae218ac18e816d0b82051c04480df03ce151407280d313d6221c36b84270582047498983c681a715c4044853f028e079c16580170c5617045e8816d063a212c06981450142028c4f08039057607ca0a2c2cb0c560c7400b85c117a205b48bb814527521732069c2cb0c560c742b8814703ce02242a280e50a7e005c2e08bd102da053c01c80a301a6084c10881e881a70b2c00b862b0b822f442b880890a7e0c740b6814703ce1514072814f0072028c06f805d01a61b640ee84c10e7e113c22f89d9282e15a2069c2cb002e18ac2e08bd10ae2022429f831d02da051c0f3854501ca053c01c80a301be01740f48cfd01a63edc4ec94170405053e00b803303be076c8bb8cfd04d63de2044cc6d028e079c16580170c5617045e8816d063a053c4f58089043200cc15d81df03b645dc21589e11ef2224c97e826b890618d210cc0170b822f440b6855d028a39c48bb42138b8205b400b80a103ba121439f91768113170400b816d17a2084c4f080a1011245da0a7cc6d0c560f940a792868427170400b816d01be07cc160821325fa1b9456384c30432131401481b5088201d2109c8930c8d07ce10d842b0dca224c97e41e78b820c7416580170c5605b406f8bd1028645dc05089e103e6084c58d84c3097a15744f586e50c0a39c497e8b890576224c9cf81e684270b2c315831d0a8a14fc01c927b057627ac5c481e78436084c372826b25fa224c0f341f38596005c2e0831d0c5605b45e8814322ee02844f08483090e163c7bc8039171249ec15d936f13d6086c0da849f25fa224c322414798da0b2c31586e3117219c40a3855e824f192c63689db0b5e0b2c00b89bb2e263ab40f981270c5e14c42858535083a01bc17a973f00421a043e1894508aa11f45ca441d8ad6113c00384bd1cb627aa093cc6d063a052c09380df00ba159c2a8800713d63a7c3768b9683e7319c02241ef859631b430e862b248207bc0b0801703e631b42bd841d2752173a20ec31d084107be20e851f0a62187492081ef059631b400b831d000e27ac2f6862d0296108641185ce883b18742bd8421248507be2bd93a90ba1067e2ad877510a231042f48133193a4f44326871f0cfa4c6c5829197086609f472040b785da033c2f180b71f123bac20e81ef13d656fc0cf93ef04ea12d20f7c71d03de1844a3b41efab7e1844ad6419f94a61c8452b40b78bc600641fb80cf08da156c05b861d0b662f743d981ef14b2294c4d78a572a0220e41d687c9033e20da0f7c65303de1a8c23984bd0a621f2453389b31be603aa3d9ca6114b628bc52895bf2caa37cc2fa83b1214d02de05b841d94c228bc42b8a3a816f02dc52c8a5327d6)) (q (ReplayFast.packedGroup 6 0x1f3a215c667084e188c1fa44278f561ea401c80f90b9e135c383930c8847049420044218a6e44443e8441b8cce357a072ca9701c90fd62e584d709be4c2c0148ad701e621621f2c4d706610e6e330874d1502211c0f984d7261503162fe94cb0b9a135c07980c4871b03cc98b43838df2286c4e0864d065319fc0d581a303310c1ea7e8b50840b0c5c83f4199988242043ba919702660f920c4d6ff2d3e3f92044c2d71c3500de003803680d3068c3404051871a101201bc9eb006e0224ae04037806e3d6c22f85a10ae602248fa8ee10b9a371c0288a6f01da19bc1188373259d00de0c48037011201a20a5c4df065101a66e585e909aa01a4ad685cd07a251e2044c08913d504fe7e58282811300dc09f8199060e213c4f187750f16275c01b855b1066158c4a8895d040a138c60f930b0296055c20d8089130904fe1c1813f0b850c1e01b89dc833306242f485cd01e6106c98584690331080e1408306832f2064a7c8599091e1c347bc413f8e8e211c985811d89ae4bca041c20301f24bd203cc1dd0d7d00de00381970b6e00dc447854b0c8e05a47d6403793d6065c2db818900163e2401b8079023a54cc9a5805d0106143c080411d8ea20fd49864079831226ea01bc1970b6e47d40cb85b726961d442b7930b023a117c423826d04c62b0403c849d027e00dcb018cb5184a56d21b9c7710481065e1cd85b3031215bc2b9845f11da17442e684dd0bd2180c01c954d06e6065a1cdc5b303120e6a1b9d30b06e62bc47fb8b5487cb1e645824189a2ea06221dcca6707a227ea188d66714cd0626003818907560c0c7fd83790ae20ee41888ee113ba0f946e58b8f00d23c6c4c643e5942a44144ce43bb9032112a188c3bb0313001c0c48101010e211c3a39135257a170a0c4c007031108be1e58d070605062611792bd06222114423841b0ae615dc2e1871d0fc61f4c227845f092e449418c819d273203cc71781890d7e4f8c1f2867f148e546c8638a44883b4d5c256422f810e08bc20dc7a516f6211a1e1c3c3174908be2d9919f174a2a5498185b3059e021c039800d224a009c0db822f093a04fc01b84e12c0615bc2e5844f0bd256d47b64419863206dc18c81bd0c350fc626c959287cb293c8ea8a588623211418885c2877b2e14683420d841a00a21ddc3bb077a01ca1e3cfc3104e2fda188c757066210c42228847004a009c1888de2878721145bd85c28783134ca3243b9800e27ac29493812b860c741dc80a590960c0c05243b9875644e21d0c6d514ee171a1bec13323590dce1b988ed0ba2173427c937086e715cc2bb863327850da650484a50cf904763b480290ae6047442342cb9aae49520f0c027004a040454b8667074a04b208ac2cb022a2ce41d283b910a621445c785e90b96173427c84d7248a15bc2bb95010b3a0782194c45f07990bd62e88af506e5045642985e90bda04520f0c4b5210228ba08ac8470b9a172c17a81010eaa137426f870701da04547178717007215dc2968497095e50ec0f086be85eb131cb2a80cf193a4f4425a931b145d0b2e42585c304d72d1c1f8421d8cbe1b2c245860684331c0c37e878b09910856892932728c9084e405866f0cda11ea108c39f1ad6434cb27803901f22db2101c0f326d6377455b41678cd63212051c6eb0c763c7c01481670145050626b87bc825b35ac26b92bb0ba2172c0a0812c836b06d40ee821483fb19840b68a812c9e07f41d084b883fb05b40f984d7262601d401441f3ab0a00e430185ca83df00bc2fc41e9a1a6199c207871309ba137c26b964f00724c4c04741e78f061492072cab90e25004e009803501c9076e389942d1571072673881c882c3213c6238626829f19f4342865104aa3fa20a3c0170dd646e4136821c825b00e498f858a8227059c03ac0f310b2047c5b4807481bf094441c40a38b5e005c09680a301be00e4089811d0835028e051812d8b5e1a0a093c0170dca482a06ec65f1779035e4cc86b70b95034e2f985f1109a1f3cabc8f810177339c00f408981e60f0202dc7750f95002e2b88c6d059618ac18e8017001602ec4f086d90112016c20c86f6811315c46368089059602ec4f080a101f6276c36c800b01a627944ee800713d626ec194862b07ee18ec32f80cf13b201dcaed884f0c523cb43c187810db501de1dc80768177002c2b880d313ca31b4044800713d618ac3bd80bb13be569c63682cb002e18ac18e85af01ba04b408e83e881771a7c4ee86730c9633f459c83a52a6602ac4ec8ee101ad02ae3bd86a3100a319c2a8854f0aa614542f986ec801715c406989e518da022400389eb0596005c315800b02c2059c05580a10b5e27843bd812d13be33f43258147024e113c3518473017612f2093c0d3000e15c463682cb015602844f2862b001605840b389e113d61dec0968cfd13be049c0a789d8824f15c463682cb015602844f0808913ba034c4f2862b001605840b3800713d61dec09689df0c9615ec4dd81270d0247542ec82f50346101472c8568828f034c2b88c6d059602ac04485af002e121c0a384bd2482147c2e5414781a6001c2b88c6d059602ac05089e50c56002c0b0816713c227ac3bd812d19fa277c2278147029f1b142d891d4828f18ac2b88c6d0016059c04489dd000e27ac05582cb0142278406989e502c21dec09681470052) (ReplayFast.packedGroup 6 0xc03782411b961dc42f486610e9a1c54389884709ae09848868028817f000c1cd806f93ae02fc4f58003006e01bc856950113b227844f289db21ee56d42a788bb0bea1e9c4f189bb11aa0224713406f800601bc4f280c593c631042f4830680df211c10782e880cf04cc19f400393d6019c00189e50606372c2f48b3515162782033c003018a01ba025c48b038d007620091c907fd000e4f58571003a09044ef89d7003a01bc0019329006e04a437887bb046e17d4b2c854f13f6294c3bb87910c962a0c402891d05ba3ff44568455087e012c8ea4003803a276c01b87bb13ca1e043c188d100060bb431589d90a9e07e403340038f7601bc4f281e711f61e0c3c086670d3e1dc430e842f03620cbc001815101fe0394315415191a22544202815081cb2a5c0728027066106c64f2842f0f7618743c1878111a225440f388fb0606372c82587c502a3108422b86cf0d0a19f43288150803b00742b8409b836210b2025c4e9099500761a9806f006e00745018a09140a026c0258a0b0c96471c61d81ad8a9e214449b833e8137012c752401d80de1bc4419809b039e096c0d6801d1456271c315804b148a22ec87b854f0bca1e9c54188d501122014742865705ce22b43648ead09ea0d2a00ec1ad04b6073c04d806f003a270c31588510f4e1ab41ea804b145a090c8e3892722de06a41108b30803b187402590f70a9e17943d3803111a223544848951086200747a5853708aa1f2471a8675100a060c0448b911391060e0c181d684b7073c04d806f006e286c50b81ad138243dc025825b143a0aa4351405191a210dc8b791e100a2428a154c84f0f4e04fe2be813e839f026c037877b035a073c154804b14890aa63c187810ef6012c5168ed70b22153c3dd806711a207e618b8404839f00dc0258a1c813701bc01b8a21149228c4a0781ad139a18ac04d90f70096294c32586a30f2604fa04dca4914623b947e587bb0096294c3c8864b0506234446588d5100a4cec47482ef05b2026a0d6c06f07560b845d281010eaa03cc1fa9277059501be03780bf93d602fc4f241518fa2329c15481ac819b115454240bfa922278a037c9eb019a15ec30e8037017e073c9f1950102a212943808bfb0c5601bc4f1871f109e21443d3830d148901bea8093e31492294c037831110a21ab43c981eb124e0f548b74151806e033405f81cf06a605440fc43138f4e583a149c2d722dd054610381eb2a024f8c2bd824f02a2291c52889cb0cfe471c0d18b010cfa2e5c249845508fa075c485894482a354049f18151141229143e4884f166a0ec47dd890f0dfa0264ae74151aa02054430e950110a21e9c1ea87c918262e0422b807a83f30d4ca8093e3141e296c5108a49139a294c315884f0d5a47543db86fd0df61e4c11341cf8b4e0d4c30e848b040a081c2b884a50e022fec6fd806f0526291c4d887350e660aac0d4901f03f2073c00883130ee238d429884bd089e1a048b986510c9e2a8a189ca4710321afca5690f90d0211e423f831e85271dd438f872321021e9c6cd83d50f9e2e0403d406f94b629244d9872b0c9a06a435686c90d024054037831e840f4f9c10385b90b1213942f342079bf6093c1038a0d148e272c4d89207064640a40d48f8708aa20043288aa305f9081e3ba82070f9612a41548d9b04db1ab40cc42058916169c54586370db2182473887f9275e073456095b90526421c1bb40bf84da00dc06680bf2a0227949f1857b0c3a00dc1028a1f148e294433e87c9172e124c22b836b0a6e250c4aa4205a10206261e58d07043e50744f040bf87560b845d28cdf040a42741898189017e37f2102c205174909b638e8ba4840b09b4afe94ca819b187401b80cd01a20ca41028a6114ce1c7c52743298e1228c2102c0cd106600dc30e80d117f618ac38084a5040a0ca45238e9d0e4a1c8c87b85e50f4e2a7454188d120923a1403788fb12a20c0416b85371c6a06ba194c54f0e6a1ccc18b82a38bca1f7a102c54f14b6292439587291f9608144734151941609944df40d186a615c44f580d1145e28c45158e990652270a068c9e501a2280c5068a09137e153c93e943d05ae06ac0cc40d193ca277c068824f0a9e1f2c3e490f7054641340a842ad98ee49f40be8198849f0e0c50f40d19a3a3b5431580678646153c3c187810d5a1eec0f388d511a20bbc037806708a503365d280cd07560b8401b883319be03445308a67149e13ac63b819d213a0c4c19d818881a31c7406693e306a600dc0688a0d141e282450582ad287a40740be824f033103464f289db2a02337c38e861d01a20f2c1ea83d31a0e098c01484e313b2153c3e48151827a01ea068d5010c3a27643e487cb21ee413c82682a300f503365d2803719be1c741d582e102a228545308a2714ce293c51a8c77033a42741898db70312032406880cd089e0cec4dc8ca70a6218fc25e85e91ea105460a88e9b141a283c504841907960ef20a8c71d02a227944f191bb1341106674d885082a3337c1d582e1006e109c0c4909d083205440d980292bfa2adc28083cc884f1b64170833b28be005c189938b02a209b479d8a6f090a117429043af8e9a10ca025c6670856109c30185ff0c46039401c83af01e608e493b804b0e3510ce1f294ca884f1eac3d4960b084d10c620282e6885f00dc4ec442d9f1e))) (q (q (ReplayFast.packedGroup 6 0x117c8e8857683131d2c001418190122b042428c0682373b4433e409980062f740c08189149e299c530871f0132289c001811b0016274c7b68c371202302c81e418993be27944f18c41191e4c6a0c0d0e1000505e662090810bd20f2c2e596532bf9046e1f0800281a329246db8a5a813b304c4ef40998006224c6b690e110822f74422826f2bfa2ce4a9692dc8007001c001404f85c20d443be40379f86013c35496228007026404e8747006e034408d800313aa3bac36f879d0cc21a5423088bd065638bc2e685e91b91046e3308747226a0d7c1f28dac806f00dc2b840d1813202743a3811d013a42a404c403793d60274378800301a205e401b830313ae277412086a716de27843c88a8313aa243c08d89ba806f275c04e809902f200dc00180d10c56277435389d9031227841e989bb2406235454189df038e192c3568ec91d5e20140d58181011106263a3885110a61dc43ec41798006034404c809d0e8e1bc43e0869f0f2a199c38a821f02f20c0c4eb95330482062435392ff04f22754b7789ba831327cc59f89c482f3027404c87470f2a199c38984d726d6020c869840f15824c2c1b88b7115ad034604c809d01a2372c04c809d0e8e17a4687833081a31d1c5d2409d93c627ac4eb800301a227740bc862b2b6a17cc2f8809d085e02643ab89bb13c2071c3c28793048223541e788bf13423da4757838b034a0a944ac417981a2027404c875713c21e145d2824081a310bc04c809d0eae000c79586c70cbe18340ce844f01a205e40c48123103203740c68cb50b9617a430993ad07de372c581946d08ca57ca0c4c9d70c561a9c07d884f0ec6276c4dd878b1d9e2d6c3648cae82f302643ab86c7020e05e400180fb174a372a0bcc0590245027604e8570817b02f43db864d0d5a396440282d9202a15a417993ce81cb19343958178813b27ac072809d2b69060622a8680813b275c4ef80e501a202742174179834e19fa04ec9e302f215ec04c884f0ec6372c353878b03ae232c54189bb11d202743a98984813b0274625417981321f0401b89e30c9a213c3b186a713b61e2ca0b8ecf100a380c0238caf02ae1ec431640e5806e03442f885f302f24f8c0728a03141a282450587850d46506ca3982811f7a2ecc21c8359044a3b2440240e582f203442f985f1006e060431580e513be06244f081b113750626a6294e103322942072ca1f143628747c880e51382471c1a9885107a61edc01884b7087106060bc80d10be617c4a71885113c60f4c4f0822f13be087c21c417993ae277c0c480d10be617c40bc8181085e278c42883d311a218ac4dd81c7017b306c05e41818132075c1204179831203442f985f1109a278c04c8181074214a4369817883031e34541906d006e276432680990f82254460d81f90a7206020fcc72b212a19fa0ebc3bb174a0eac5bd80f31fc9062600180fa813315c404c80030b8646dc0c441cf9722192c2f985f110a202ac14082d51765071e1db972e8363192c35186ad10a21e4c7de8ec9080e5cbc7018fc883331e443c785f3109a1ab414484771d5d06264eb89e5085e277c4f580d1031218ac0eb89ba8313026400185c3226906065598e610c5d05467a38ad081a3000c4ee40998ae2026400189eb01a254042e193090481026606893e3000627aca8080370132280c5068a0f141212945058369038e56fc5829163287a0ec4352835303020924113409993d60344a808c7b13ca0264a4889f88133000c4f580d12a0227940a8857b13ba31ec0c489e31882026435387a7208a2a0c46d891d1cc225140c88a4518ca10ec1b5856483230644609418981a227aca808037143e1be4a6481890361054601b800313d603444f2950102a2073c0cc8a2f148e24a45284199aa0231ec9f1884f013248449e893eb06521a948f08198839f31ec51d8a370a5e20ac04c82ac81a3279406889eb2922034400185c313d6545413541c7940e3a6c5068a0f141227b42998b0520a63e544288359044a2a0c764927c8323418498d40d18006170c98480030c22034400180370e3a337c0c8835313d6081c0d8835313be18ac4f581c7039e2834507943d035609b20e7c1cf13ba075e19187a70d4e41143568a831d5e3b24b9741cf83d628f40508eca838f27ac46189cd139626fc4e28ed50cfe1bf482290810d4e02640bd87988363093c51040d18006170c98481510006170c4f58037039e2e94424930b09c6541c0e389eb0362034441583290a9e3cb40eb8a5b06460a8a0ebc5ed0e561d8460241cf806e1c7466f819101a1071e4f58e9b2a9106c676a84d5109d03464f589db2d1e03420c8c00307560f0a0a8c00313d600dc50f8a191442484450b412986fa0f74142820282370b541bd8d37181103967c89680817b1edc602406f8ee2094a001c00313d500fe50f864d1435000e01f80031b9617a4b75403fa606000e072806f0606010c0a880032b9a27ac4dd8b3511c9000e0a880e5000601bc09486610e9a169c01b86e50f3a211c762869519aa02f4230963f023600fc00b83c882a3000c03783af0253039403780032c6a169c365848b0cbe1fc2072c003073627ac4eb89e501ca01bc2bd861d2b6a278c55290810a2a0c4a072c06f0b4e000c36584bb0ff211ac560930b0d96122c32f8819040a064414a40bfa09a3e3a037c9eb017e) (ReplayFast.packedGroup 6 0x555c00c8b030c2e3ebc67541138a961b443f9402f805e3e0404d40b78a9e179405f8e1d0131004e08980128157276400589df137601ac7e680ab022a02da055c801100602aa08ac7ff0ca2045208dc79503d10456327867715460db417e4113858e0d040a340f1985e30a486382811ff902ae35688051f9a469405540e181fe354c2fe96a680d315542ab806881af0e5c6a0883a80d30084602893d1152116403440d3a3b6249c7e688051f9624dc16c8ffd0fde16140248caf03520c9c86540c58b9a020e0798d53010503062fe85a70a965a7431f85cd11365a8a05bc6ad016d02f62d3854b2d3a191c9348e70816f3f348d28d2d180a396440280ab85b24054b7a8680813324dc095409593b6216c2f291bd13ad01361d1804c80f3226c3ca86670da2152c67587af01c60afc014807782d620fc32c960a80d7000c4f4401197ae3a0c56d400380062f7c008404dac9e10a2008c571000e00444f5404b8cce03c436c868e8023013400880c7000500464f2809900223bac03c89d4802301dc035804d00220264001804b1b8a17a42f689db0b5e17342e58d2524820fa4060812680f3026403b8011018a184203bc0110312013404c94bd0cc2000c31d86e500ed01ae0268f1f002101364f280110132013403c80950156277405e8dc513b241142f98071016e54044ea96551f2a268479388d1130a27844f18f69075a3b2403582a0817b000c1da92e703320b84206837101e62d4430840b790320eec10e40ab800602541da89990021025604c804d1dd602546e185e9002203844ea4095809a0264775818913a901e60088435002202640018079012a033c05b87a280f3004404c80030e9a198404a807908da1a6c38a8db501ad01e600880030d961a32026c011000601341da81e2809b02ac0268078815702640268011014e19843a680030d9a1e5c03bc077133101364dd804d012a37142f4800b002202ac0ce80e12a66276462889848157013402580951b8a17a405e800b2a0207ac008800307ee0384a9989d92caa034c29a861f0dca044c34b869d0c92113c05589930ad5044e00183f70e3a2d443e580ff04ee354469940e180060e941c685cc817b002c00886cd009a26ec00880e1033a048c16982f905fa0de402e884716a20f1c05e4101888e3fd2070cbe127323f0c05ed57515b502567af8010809b26ec04a819d001601340c49532809b004402682f8812b00443728ec4809b0de44cc403d86aa4202008c9e513be004400180c70079012e04c89dc807b00f4008800b009601344ec89bb13c6275474380bc809b01e42d291f48097026401e800b13ba012c4ea89bb13b23a1c7ca9053208a1ab47578381035632b2025c099007a0044a5e800301321b1407d959f03c22ce434c8100807b27944ef80110006031c01e83530022026400589dd009627644f181a71375012e00183a50132045442383cb19be0bd42dd856f0e2e117c5609652807b004404c803d152e184201ec003074a044a00dd3ad034900464ef89e50096004404c89dd208a278c4ea90812cc20642008c9e513be0264008804b297a27544ee89851f2a414c82288d111aa250c01e89d9003603ec13489db282e054c6339159080a054200dd04520a63e5446a8943150626144d0857b00b227843bd8b3517220bfc73a801b1d9201ac70c403d81322774008804b13aa41148298f951506261400194bd076a21140bc80fb13b6211c080871d0eaa021c6d08577083e113c08f867d023603843ff8801007a0254026417980060ed40bc40598cce2064406912500b2137c247844d095e062a0bcc3470201012e4f2804b0312000c4ef89e3012742043ba83cb0f362c12029c9ab13624c6c6099045031d012e4f280110312277c4f195f9137500464f280990096024c029801103d605e44ee85f10be627644ea8f9511aa241c4ef89e10ef6192c8e381830155024e00881792b3d012e0018011066a014c0c4819880230264029804b1b8a27744ef89bb0bd227644f28093002203ea049cdc500060fdca8093e3012609944f041a78e3e1edc136409380060fdc52381cf14a1004600586d909162b6c0498fc30ba6131c21e8011034e4c6c7d08990834f265423f80b48097014c04c818913ba012c4f289d51f2a569c82990450ef623544a180fb13b226ec4c289db282e2d6c88791588097014c0c486f1009617a44ec80f113ca3a9c04c800b2a6627740d385f10be6000c1fb8f95137600c448981b113be073c4f041b1909a1dec0f68361148a0e043568228834f000c1fb89f513f626f44fb877b039d03c631b8819061603c47e18b3d24f1012eacf884f0ee2012a0d2cd792c61012e36c804a8333000c1da82e1175a1dcc5e6417983f6000a053d5a72b3e2134a1d405382f2014c8fa85a100f3026403840538132014c0cc80fb0132014c0cc89e500062774acf884f0ec6214c82286d90cce07843b88b390202052c0538809130a276c0d2817703ba01e469184731cfe025a0d2ce2f2a6e17340b3cdcf2969029e36c8167014e03c20ccc5a1030a15ccacf88ed1e71014e00183b5066a084c0cc81fb0202165c0438db11bb2014a0ccc0031dc2104c0c6c8090415061636c86670d2105e604c800302f21d0c0c2819d03f618449f1871d11ad05e604c80030312184466f818d158227940bc89e2831b)) (q (ReplayFast.packedGroup 6 0x3ef448e88b5124e235448381d5050500864dd802100d6003c30e80ab0ab63f3403289b9035241ac0158a1503162ff2015ca59137206a45b58a67000200ac5004065800602ac2ad800f0c3a01ac01089bb00ca02f47e389b303522cc422780d52d120f8a06ac1a920d23f342ad8d4d00d102f67e68a53135e31ac0d4906b031501960078fcd000202ac03289e1017a03544d189a501c20e3c4c181c481ab167c0d4860113ad02f6834864b124e476c3e08fcd0ab603540d480bd0b6e35340e28069140a05344c640698c9601a406940d59f9a26a44d287bb17fa1fbc46881590b7d02f60d48fab166102ee44d92f50fe61fd42a18fae80cb0004032802b1345019603281a902062cc2032c00113ee00ae44d90f5226600ac2ff92690071014e44d80bc805b200c16e89371ffa236c541894f21d622b2010c06b001e1874055855b0042379c9f1902905d626c2010cde7001e274c4e489cb133e4a548e3884f0a4e074c0e891d5129220e457e885106aa089a007c00713d6003c4dd80ab00d600b4032802100a628dc000906701b5014e05589bb001e01ac0168065004231ac3988839072e419c54781eb0ab6061402996e3119a23245588c05123624e400f8ce50fa21f2c0d1861f03ce214c09789db184e160a029c731024e3f6c51487ff19821f442a689370f0602ea010c7c10ab6008451b8e9d185a28ac36c8b2d0b421124348402198d6014c2ed85dd20ce4114010894f0322278a032c9df00060194333861d005a07ac035800f0f8226ec055855b151e1cc463590671072049c1cb80ef1fb6138c2788cc10fa21a143b887830f02007c0ce8d8d122e137c26e88d12042048401d960301a9019630e806b001e1f044dd80ab0ab6014c74e80030f82511441b87c909da419c077945480a70bac4f1402d80d6003c3e089bb015637cc833802d00a6019451b80db93ea35248228a3702962b0406d876310a649cc1e58ab706e20de441d88390bb61c7454e812116fd036e2f48c9d27a10196029802d1376003c03590670f8237cc39881a710720e5c4648939034e02ac2ad814b19ca0664544924e80a7000c01689bb001e01ac83387c10156156ca2280fd012235242ed88c91272014c0cf8a4680a7014c0d48ce4805b000c03580ab001e1f044dd855b0c3a00b4333806509be0fc42e585d10c064d8401c87130e3624c411c920c80cb000c333861d20ce1f046f980db13ea43d4560936116fe1c7454688371072282407784e300c9036e00186670c3a419c3e08df30e6231ac08d883901de138c276906b0f92268c3b88189158201966c6876f09ba593cb29402d8006419c3e080ab0ab65114a2a8091072e03bc7ed84f10f92481c74e400f808a277c00789e4802743d45bf400f800600b400989bb015601ac03285a30ab60524000815102a6199c3ca8181001e1c746a988391fea03cc1bc9662801f052c3ca86670d16076c007840f0b9a54dc06d94b482a73f346f3809110722a345028a0d031e36da0a8d5ad1b9501960a880ab21ea2c0c36980650b66152c08a85ff0072077c15e81cd17c60d3410d849b26e1054605580650b66152c1818b47022b5b5431f41138006284c4ff951905aa0dec63d8e512dde260c13c8863122e425c157402d8006004c4dd802d149a29245048a8d0006293408985a3028d044e0018a4d1bce1c7408a800113e900b60018013137602ac2ad802d14ca57344d98a0f03520e3c546883b0e3a379c39e873b02a2434c7ea82f91d723c34464801b0d0202248c3910f146100b60018013015626ec34f855b0226168c0358147023620dc41c85db0bba0e3c1ca89a5180a06a4b488eb9205225d4810802d06ae381a0a3c71d1bce199c3ca86d101c71c5407187f5050e0b22089c61d137602ac2ad806b0226046e41b8a8d1f9a20e44d2906b01dd044e055861d0ab61c746f3873d0e760454ae495331076035c78640f58cce1e5438a86d10a96044c3fb80f524d504563ca8d6b26d6434c207960b15ad004e4ef8115137601ac4f280ab0292051c7e681532dc6000408d8839072e07ac009801501f6261442987630e81054e0a389dc82931b4c2568c9d09162cb410086c32759051e4f28147015504564ef800313761a7c055855b022a052453295cd136628f40d496911f9a069c6a48eb914b630144648975127200b446885f1109e1dc40f4871d19c905260a481790155046e38e8de7023627520a4c1151dd626ec055855b0292054c0cc41a7adc641ac4d54199907220dc0888fcd033226a40d4906b1eee33920ccc839106e3f340c78e6b0cfa26ac3ff96e3171e30b449b82851219063e08884f101de23242f68939221e0d920a9cfcd07ee1a7c055855b0e3a379c39d879503d227ccad689a3193623344648909123624e40a941498006045477589bb0d3e518c51993ef109e1d8c4298149136e1ffc326893716ce25e20a4c0030ee227fc1fb871d03d2297c394878b0d72200c0a44115822a000c055861d1376156c53295cd136606a41758fcd20d6296c0c4871d106e062e0a88f0c831307a486993610307180c0d24115822a02aa047c08f007105e62568b2d0b4211220a9c1a91d720ac40fa81d9000a19441f34151821e044418040658b66152c369801700ca131423490a4828f00ac32d8638824f044433f87e71819045636885b310ba) (ReplayFast.packedGroup 6 0x1b1c32f80e101d602544e089bf07f2270a04ac9d90bae58ac04a40eb90322ef489893ad2c610386ae581d30bae06fa019c9dd00d6065401581050226056405186c70cbe00cc0708a27033e274c53085090ace20ec41b872d05e2096415c880481c30fdc07580e1138103ae1fb80f72bb21d7407540f7943e04d451740eb81ee0d12019c819177a1aecb2784950066184c07541598f2a1d140f44113820a0514937410b86c6253473b41058056028c4f58195058e0fdc363865f00be27642eb9189026a1c741b781610bd2276c075cbbd2c61028e01580cf0329017e0a289ba805715c40eb805f0056036c5218067833e274c5fe8a14805727743e081950ce6075c015805f00ce3bac03580a313a9019e0828a1880bf00ac0eb81950ce61f041fb80eb14b2289c06d8a43033e274c4dc9477234a20dc41d825906f22b7c0338a6100be389c9d082d11562396460e89191e0d03ae4ee806b03ae00ac77589d907ee065433987c10bae462441d83790226042c4e4899f0b8a03ac2f480691395042e2eb883b06f209643398d4900ce0fdc08541138bae20ec8c482591d3e1d7477589a32c3a26f40758d4912e613cc8e585650ad61ffc03682f721c63bc2015c571005627aa033c7c10de225cc27781590c4d00ae4ee87c1032a075c01580670ce6041403580a3832a19cc3e085d723121d7441d8e9f04b2028c4e489bf234e1e4c41688d112e6237427991cb0aca15ac0ab971a8147175c41d837904b23a7c3ae8353211e469456f8a0b026a2814089956328e6194c3c280a282271f043788973010613bc27988590c4e15ac2f4805d00da174c4c484df15822b3a082c9c1020628745018105277a3524901838f06921e4c35385db11a225cc46e85a904ae055c90c406780ce07ac0e981bf1e7a044a0dfc103000227ba0acc5e900d100ae01581d713b205644ee408f810650e438a871303b64dac11c84dd0746023a0acc1950dbe01ac1a982c707ee46242eb871d107605841bc85e900d226ec085c5d710763a7c3ae8adf13c2278c3298785218e028e71381cf176615444a3827d181d01a604185d309be1374560970a80570fdc0eb8067005601a405189c10216038609a89c281470b5400080fd01aa05640818f4f109e1a8461c406993de01a409a89f080cf2714070800113e500ae1fb81d7014600ac4e0810b139226f44e585d72312171419c872d0be23dec70c90c680570fdc0f58067000203f4092865320a62154015406782a201a44fb89f90eba0d142f880668147075c4dd80a3000201aa051c1950e8a198436f89ef02a22bec34b879d089e06fc2b592bb00da137426b89870682028a0e7cd4900be073a0ebc9eb13ba065420b806b2b6a278c4f0805f0ca61e1486386a31376506c6a48f6f05023f220eac9e301d626820e9c9bf138a042c4de95c906ea572a0e8c33900be2ac20e7cf6f1809019e8638d1100ce30a20e3c66721ea56649b080392c9e5d2411c961f0b15065601085708007000c0ca41b1800659e2082c003020906ae00189308353000c32e41a780060d9a0d1c00311b1068600184fc833f000c30c419980060f8a0c8c0032bb5063e00196fc8317000c23a4189800633820c2c00312dd060600191a882b3000c9f74153800657da0a8c0032b6505360019002827f000c2f541258006297a08ec0030b69046e00185a2821b000c509410b80062742081c003144903f60018a5681c3000c52040db800629b206ac0031465034e001876c818b000c3b740ab80061d92034c00313fd019603280832e71012644d804880cb0144041931306e22da4560402193be001c00780210063000c67e402180d601944dd89eb0042192c05e9069124e27746a481c50be6049401840518e920472018c7c112d900ae0018a57124e235448388db129e297ca3083d68043001c001861d001e02ac2ad802103d600ac018918b00a20314533801d00d23d62062c64b1f9a1cc463581a1107101a600180510ab6187417580012cf23f1c52d80690bfa006c2e5823907be137c26b8ac10f5901a6001864b07c601a406b880301a501a68348fcd00d10146001855b0c3a0bac00096791f9a07ac5298a5914a22a3c3988c6b1eb220e40888f0d024e3f6c271864919821f443b8801f1b1a245c26f84dd2042593c6f8803a806300ac01080ab00a201944f587c103d618742ad801d137e000417589ed141a43d404185cd0ba217a42ff84df10a600e4560827a803b476c834864b017a00c409283d523662abc00e40318c96249c8ed81c500620e4c48d810b1075019600789e080a30084055806500a102f639e8507107101460158de7001e4f8c30e80ab0ab6014441b8b150fce310c41c40518056003c055855b1392294430e82ea809317f4899402b8006003c52b864b14da274401081eb0c3a02ac8ed8927005602f4509804914ca2aa459a8b91109e04cc14980508093000c50986f113a21f0406a8049146617f406281128093192c49391db0f76012206ac64b05ae068c86d845105f22c54340810d1c9901263258283009102f6001861d03d6295c3258a6d23b600ac49380bd0af6014c5328aa9166a5b6c42740bd800618740f58a570c9629b48ed802b146601945328aa9172e2cd44278133027d01962d986392aae4bd2015c00314ae29b4493946114be0d6c42788510266)))) (q (q (q (ReplayFast.packedGroup 6 0x177c02640b786fe2d648d985df2dbe394463d898309660ff2059c64b017a20dc41c91d5071203bc22a8c050a460b6a051ca0103522d6450a4089802606c44fb89ef13e605444fa87c123b64624901883b02121d74468401f80d6007c04480010b3e17f42b9856f089e548468785cd04e60b3cb928dc7036e08c43378f0e803f007c0354049800206f40d9820c803f07ac044801f0002167c2b7844f2b86012452c888523aa1cc40608a668093167c2b7844f0c3a15eca90804906fe39444c18c7b07a20ff428c82791169012600095c30bfa172c68784df066603047ac401f811206c400f804913d90226035807593aa016e4f5805b13bd017e05189dc80b75b7c4ee80a313c100ae9c080008043461c46883c4803f06c44fb8a0113ea1f0400e401385da00064dd806b000e27ac01080f700560e3c000862b003e2a34afa89830f4e1c744f180bb00262772010c00110960c0c015862b1c8d007e00389eb0002275c07b806b1376007c30e89e1071e0004315877b051e2cd4010884f10760f4c2ef85e111922ac47e48a8d11fa3eec3518e3502fe3f52015c00113ad00861c780010c560a3c41d80210e6e2a32010c38f13061e9c3bd80211e1a0aac2df40219e1a035c40082d70d4a249c8b7401f80d600ac4f5800113762794833959f13ba35242f9809b002b1e9c4eb400f8cc21d3c26b8a8103e5002e2fe9082801317a4b2440018ae2001c035800b137627ac07b800900020084007805f0c3a033c83389db134227648d280b6800326ec4f580010042002400780f703d618741fb80cf20ce27640868415234a23d400a815d01722612000c9bb13d603dc010800f001207ac1fb802b011200044ea89d920ce043403a8919003e537402d89e281130d04366860b036a0b04205406d9ce6026202fc00b1376008400480df00be03dc2bd89eb001218741fb89d9021a469447a815d12ce00044c2806d01660224087813116de17e206fc9bb00120084085800101be2802085c02b0012008400788190b5655642478b7d1ef212440e4810b1be620649aa89d482170d0436682bb0369037e2fe85ab032d022647a815d109e214c059812f03cd017e2fe8c9c801301ac003800b13ba0024010800f07ee27ac06780fc8013002c0448021001e197c02f8819005604744f586cb1166122c3b886c110a2213c14b83cb0bd20d3c10e83bf15b604dc0044089804218c4007405f8016017c0108089001d02ee8338d49013741145418f7d15610226015802113ba033c02590ab13b1017e050802180d6002c010402f8e72037c3e540219376278400389eb013603dc089805f004202ec59a877b06a619cc30e83f71f1202243bd884f026600bc8d280d7142e200416c8ee311763c62017c77b109e04cc833802f021a2ac450b87371dc60ec45d9402f8ef6213c099892d005e0f6a044d067134e26a48d284151176022204dc00701ee017c01080bb013627aa044c8cd119223fc0448c390cae2a8c0d782fc81372cd43bd884f03d6419c1a9861d07ee3e244ec810d1232042c00f85f51ce6026a089c9e10176017c00380f713d609d459a83cb0bfa3c144f1410f821604368338415234a2ac2085c133125a259c0f783da820b43d4ba5410390ca592203ac34102da07f480383a300e904062fb83d910a502ee0358007137627744f583f701760d4c6a480f720ce278459a90450ef6319c1268c2d0be62ac45d9894105020d0a07ec9d9026a276a07bc02b13c9036e23784d70476140a015c00b0055028e7bd9053038900ae003802a80c320dc41d838910aa2192026c0db233500ae0ca804d005602ec87a80a300c103ae0ef96a080c3152c58186c70cbe03dc00c809f117a042c030802901e63fd407585cc81ef2c0c07b803906de07343a287670eb2040207bd2eb0bfe0fc40ee8ad6814743d405140d584ce0972051cb0301461b1c32f854b0b82158406a88bd00c2042c01482b31fea03ae2ff84e081ab17042a586c70ce2005c24484c50072077c1b782bd0d260c3a051d0f511361b1c58180a302d60352051c89b0d8e2c0c05180d58ece1fcc3fa85491269028e44d83a30cb21d7a026c57113d626ec05d8353014600ac0ca804d01d603dc06a80fd14a2282c50e8a2d071e216c41c872f0bca42ec34440d5820a043408180d5024a194c61c82d705b21eec07841058c3a19cc3e0810f02260e3c8d28a8d17fa1e4c4c184f510ca28bc4b981050bca16a40568edc82272814506885b0ca61e147718c3905ae0b648d28f6f035a301434386aa821f18745018a17143e0e3c5468bfd1ede1eec27a8f0d021e0bec16b82d901e103de4f0806b005603ac02680bb06a6028c4ec857b0c3a03da082c99512e6095c0b840f7a34a56d44eb838f151a1e4c4c19033116a278c42685110a2a194c7b782d109a21c12075c02b032a02ec3a28661206a2a040c18038811f152c295404d93c2065401580bb011e0134070c35307ee0752047c6610e8a2a04b27808f21ea4bd204ac89b0dba152c04a81650c06190a06dd193218e25ca05dc9bb028a01aa051c02b1f120652026c2c704be226c98982990ece05ac32c804c812b1d1405d402b8ae200ac4ee4067826a2812019c79501c500ae03589eb032a00ac033810b006626ec4f1834913ad019e01980a3012a019c06d4095805600cc051806b032a) (ReplayFast.packedGroup 6 0x244a2a89d5279a054ca93803d20e50276045801f019e379c05b8011017601e42d9856f089e034404e89e2817700042d08ad5059d022e00f808b002202e4021808d93aa02344f540b9802227ac4ea95d913ba27644f2875d1d3e082204fc1bd0231022e000801f0cce0044067814b224a203440c802300f216cc13982cf046206dc38a86b5033501e64f589e527ca20dc41c811113aa276c7ba8f950202026c4ee40238cce009c0964011800e008c20180108093400441c40118002008c00f80490172022c1a88019002203d42a586d1008601e44f5865f117a02ec04f915d1b9659bc01440b9803e0044011808b01ea01243688753017201e405dc0010cbe5c6205cc0010022170400f87530046022c07a80490a9601e432f88bd0c1a39e42b08029037638bc9cc40799bce20e4668883700f215fa059c0010a9617040dc833b002e5974262850101a5022e045871d004602ba045c0010046007c083808b1bce20e466895030046007c0248011008601e44f540b18002152c36885c10676005c338938b0c2e12140588f3b01b1022e01180110a96007c36880451b9617a404582c30f2a199c6b58713255602c2024c01f0022008c02480010a961b442d98821224a12ac02995c30ade01cc0db8351022a11a430a915b0c06099c4a54049803e0044011804881632c0c9a28038809300042a586d10b66208489295c3022a15cc25580530c064d5c024807303ba2c0c0cd82c304c60ad203cc839022201e48cd8387140a280c080854f02561d8c3c68223047d01e64f689ef13e227d43dd96c90bca20b2011c01f0022008c03ac0010da2197cb8c88bd005205ac44d80610cb22c0c01c82bf0521008e000801f0022031c03c8de710720de4011801900c201be3688b030b2a33ac0a682bf058a00a401c85010961018644d81650ed5008e00086390cb65b42008c007004600440c7402380224034000801f019e004440c841d0ea6082c56a81490c3500461fb80230022017e4f580fd13b900460008023003e1b4440c848b059a00ec32f88b3042e037445e86c11336181c58886b10fa61f5c008403babb20242011c001003e033c0bc80c713aa276c4c283f70f821a7c4f589dd13be03ecb6f95a72dc63dec3b18ac315621e2c5c18517120a24644f185870562015c05881f71341007e003806b13d6278401d80230606139c00f8673166a017c4fd403b93d6278403780610b2e008c00f837300760002030c0610c3a15ec03a806100460c0c00f86610e8a028e2fe857b0c3a09046e58b6f0ee21e449b587150e2622d426b84dd024200e498f822d0dc1025646593110b5101be030861d012a008c00f867300ea01bc6088ee30f0a194c61490c70bee5a0445d828111b61bcc739894f10ca132437d40758046007c3398c112dba01bea8a807513f1018604a80230146008c00f8095023601bc120877102ea1c7418190c70dba01844ee89d90bae20ec668866101c50186000802300de007c3398baf00c1029e36e80e280c305d405980a7140e283450185d700c102ce4f689f913de1e4c8d38864812b02547c4801e814f0f4402f409593d6008c0378303003e19cc8638851082e3a0403ac05f141901be4fb8a0b14720dfc1ba8b58804701ac4f589d5004601bc03a801f1f1202364ed89d90202179410489e4811327944f0827513c501de00081c10dd101d60378023014d01be01189d500ea276c44d801f1f1202542a589d91d8e216c2f280890ee201bc1488767057e01da044c8511c320ce44f140758002008c2cb801f2b4e1dc44f0878513c600ee330874526d64e1a012c503078215da011c00100ea275400f80230bfa0094acf89e113ca276442a877b04ea2cd47ba8415073a3b1c4f18ab11c3219847dd8505124e465c3e786550cae1c7414e88a90f7a137c26b803b16220b8c16f9664804b5a4c011c00100ea275400f80892b3e17a44ec80b7011a19840598023076602e4387871d2576137c89292010032009205cc00126a60b8a012c001004a198481280232576137c26e9125064a38bc4068b13296a16342c982e5284d02364ee818b011a2792059c001200e02e423588c1016502e6000802904fe5c242e68499095e53ba05bc0c7000102ce0138661200e5a12044c9e1000201d400f89d5018e1fb400c86dd10aa02cc04480ff016e27748299203150607444f140b78002008c36e87ed0cc21d1457d86970e32113c230867b033a06ec0f284dd00760c9471794b524f2268401c92f52bb227744ec8d7f057e0a6c3ae8e9f0aca087c54187ff100615447648e45030d02ce36e846b0a8e2becb1284be811300043b38b110052070c13f97190d3a202c96c939880eb3d7c00f405f966a2d6402f919b218e464c27a897280db0dfc5ac80b700be0dd4b6f919b0e763c3202fc3d12365007e00f806a805b20143bb864b18760b7449b887110aa03c4066802c803f277c4f589e100be007c32580bd124e27544ed81010fde3b1c4ec405f93c2000403a861d003e165c83489d50166379c6d88053800216cc167404d94522864297806c803f007c03580530606017c5228a4f141201344fa405f93d601ac02989d50606007c4ec80b713ad014e4ef89eb13c2017c7e389d513ca187483480b300a6379a02fc3f713be27ac4f0801f0c9602f402f8088809b286c59a8b592366)) (q (ReplayFast.packedGroup 6 0x22e19a800080f30cec0004017800e005a038c59700c5005e00b806a80c7320c0004061945a01842a7893680c328b450e8a510a9e2d9c416872f2d69005e4f58001001a005c03080630a96170430e81b9016e29dc36e8f1f015a0b844ec8077234e01e4428807110a501e61e983d513b6179404a808c80ef02dc4eb40718bd21dc415987670fee0a7406a83fd06f208d2031c0010a96170436e85fd05660d7440388bd2e3200a2030c017016e0034000811b03720b8403087450cc200d404180b9014e3cec1f592f480c3000417080610cc619941848ab7296a49c47bc81632439018600086dd117a5c648af802901e602041719622802f01ac030801713d602dc02b80630ea601c441b80910e3a03d2038c61d001a008c6f388391bce00fc4ef80b713ae5b24033c9e313b617943dd882c80c7003403180230121018e009800d06a6008c4ef8de727c627643f38839017a178482e89e113c6249c3c4406193d602dc08d801700ae00f40a394a0807b00f402d96e680b3019c503403d9406269c50d8a19143a1a9cb5d8f252dc600f40e24057a2ea000200bc01700d500fe50d803f024d008e00082e10106174408284d70275005e0068057004627ac6f3805927c61bac00b85c10a961314227867108e619f452293fd0d45008e00086eb0676005cb2e97430052016400580830046023a02bc0b700ae27ac01d805b801a007c01acc950001007e000800d01060b8400f886724ee2db41e58b7107e621442e981430ee200d202bc00106760034170900506f2457c02894d6807b461c2ac40358e22137c385805703b5007e000800d06f2457c0288320801b001c00640118002470c41c400d8022003400f8a768057283c19689b2803f0034008801f0a51009606081a3065e069a00fc00103720034035801f13ca277c39880ae801b004400680b71bd1008e2ff84cf0b9d000e4f58185033206242f68135000500361fb801f03d6008c30e8025001a00ac4f5806b13b227544f2803513be1cc463588390bc2177c1c38f951a662ac43e587d112a61e0429b40358cbe0272006c0010022008c035801f13ca009403189df0e620c74000883906f2014ca9d800d0429008e0008025042e00d400f89eb07ee01ac4ee89df004627642eb813518d628c2011c035004a007c4f58071000201fc0a58023066500d6012801f13d601ac01a8079007900d600086d90b4202d43489357127e104a012c01f002202dc18e80310002070437281e301d22c449c2846b25ae01da00fc011004a007c01a8a770a52016600086d32e8602c46a980b2806b00944f5801f002229dc29480a10149009600080110176007c012863900c22c0a012c001003e022c01a8011063a031c01285bd00b61e5402c405b93ba01acb6c89d880b3000416386d30f6a2c4402c805b090a398c35f81ff0bf5016e00082c70da61ed45888667005a022c02d8dd30f0e12840ff87f706360c946a9405b80022c4404f85fa80b3000416386d30f6a2c44333808b273603acb2e86171d8600e4014815f16820164242871508e21fa4262405989861fa45504057953e0002012c001005a1b4c03f8057004a2c442098333039601544048485066e117c3ee86c1097e09140ff84430ef20c6a012c0010a8e11a401240358002004401a80ba80831e7c29e87f6806b0004015801f058e1b4c40c848b029200d4405912522622ef44cd84db275a2b6c09b828b0186117426983cc806b0004008848b063a00b416386d31032016401a8041028649e409b820105162c8c0619165271a07fc638403580020b1c01a867925d64b149c294af03fe032a02ccadb0916183c309804196061bba016c00103ba1042015c0410001007e0008011063a016c53b8529060627ac00f900d005600b436f8baf0382166c53d8b0b0946033418d402d93aa27844ed89df282e2764325802c80570004ae18528803f0004008852914ee0c7401585ab003e1b7c0e0859b1fc62c2c0b4805910a5007e008802b0a5201ac2d589d713aa27848cd83050bfa31ec38e80a30ee256642e68807003e49145be40d1ab860002015c06b00565bda066c117273100ae008802b0a51030627f8a1480b701ac00080c1058e016c44d8011063a27ac068854b0dd60332068c71d12c5033641c83790ff646ac212405b8002016c060c0110177031c6f4405b800227543f6805a81731b7468140b5831a000204ec0010d9a03a204cc78d10a10046008806a812f000404282e30c15012600086cd18fa070422d8467010e4494024408d8a9e0262045c0010d8e197c08380e90382175444b876680db187409340598bd24a8200fd36b01da55447174011800e004402c8303003e0684359401f8002016400f806d0806041a036c0070116277c398806c8117016405740798142012a036c01113f6004402c8a671492283c1dc806c80bb1cc40a94059800e0164008808d003e010c05c40598002022c38e8011003e156c067807f035602ac41b80c700b201e441c861d0b66014c03992bd022215bc0bb824700ba113c7ed89eb107220dc4ea89db13ca15344c289a113be1f447ca81270d0a193c0f880970169022e000809d011602dc00f80bb0cbe1b2c10b82e90d2e18942358461038606ec01483251c5e52d40608dcf015200d4a5540c19032087205dc011011a007c021803a807b) (ReplayFast.packedGroup 6 0x54052802100224f8c6f38a45149e291c9fe80091a2100461a880108043002c1fb89df27c6379c0068353106e20e405e87e702220372005c00b0061007e1cc8020801700340118035001a007c00583f7013e01b403493df00bd002e0068083006e002c051823301f900de00e8035802a007c3e08035144e293c52c899d148628540d4900b1896055c31091a70c5e142c7c64035803e000c01e401f801a000c00f8025814a014404180c301fa5aac065401f803a165c00680a51b56027c00a8083006a01a408a8166803b01940064003800e00940f58003003e379c9f1801d0f82025c01b803928aa20dc33f83930722177c074817d0a46201203cc50900f2293a00ec01f27c6379c001802503d620dc41c89df003a04442918677017a01e633f813f100900e60d18a14803f007c018401d802a262c5018a271436007450e401f801a000c0128023006a007c4f54003804a0fdc4ec800327c6379c0068353107202442f085df00f1000e006806d004a00e41fb8057020a000a02bc00d013e020c0349441015d00e602b80311bce009441b800d13b2022c04f8015014a175c4ee889b01a617f4a6590f523a605ac2e680392d3e133c076407981ba02f41258a45149e291c9fe941c80db0f7c11c810a80af00340328030804b001c01281eb00ae4f8c2ad88371072277c036883727c627742ed89df00ef20dc41c81110ab602f4009867f119203a449c800508b1015e00b8030806f29245228a4f04ea291a012c0250f8200da012c00700490076197801c805733e405840259bce1c740f58015001a005c5298a4924da00ac012801d141d00ae052809f0116043407b80f5022604c4096814122ae06942318dd0802f003400a80a5004603540288083018603dc0148371010e5aa200ac06b000e27ac0068057016e005c03b8a77002a20dc068883906f201ec084861d00f21054088802b01020e4455889a118920aac3c080bf03cd02061a989a501ba091c7aa8029001e3a6a03dc0f3010205a408f40798222280c4d385ad2bfd0056084802b00ae034400b80b700ee29dc0068007010a1874056871d0e6e1ce44ec8015142a2b14a3f91a70556003c5bf88b70186048407c88f7016a056c6454015816e015c068810913b21ce40738e73002a0232015c007021201e401589ea80f3032402b80d1002e02dc0038aeb24da1cc439c8a091456469c3d3808c805701e4015807701c6153c41c85e52092105449b813d01c602dc2a78937082a20e482485e500ae18740068353134a03741538f550fa21e0c03d40e3819202dc5158a05260226a463582ab0bbe1784b648c49194e1e9c3c0850d017f42ec2114079805601dc02b80d10c3a02dc50189a7143620dc41c96c90b5a03ba015c07700ae034400380c90c3a02dc00b80ad14ce283c51089b3005628c441b885b107217841c885e5011a22dc85d87bb053e038a03bc00700f2042405f89eb01ce153c41c85e52092105449b813d00ed039e06489da817f015c06889d880f3021400680a500f2043c9f28108810b001c4f58017010a02dc05f8109134204ec7b98ea51ea9025e50e8a2704ea287a042c057001a02142db80e7012e15e423780c281cf015c2db8085026a00340528579089e20e41bc8119033a1a144ef40bf817e00340528135028902fe00380e700ae03440f581350192187405b80170332062441c9049025204ac4428a150dfe124c1c883fb017e1f4209ec7a70e4d04a605b8017000e03240cc8415026a20e4824854f001a0d4c09e812b110a285437f81290c962dac23b8c39027f05f4074412b826a02dc00b88392092153c7ac89370f4e0e4409540e7801a029409a80c9016e005c5338a0f14a628c441c837907220e4c07387bb038a292209ac135000e042439c89eb0277032405b80172b3e27644ed8e730bee153c00a812a826b3c7c09a4109802e2792071c8f708110326006801700ae04ec0a180b710720de42d580a5000e17f407194cb0b9a04fc32084fb01e6042401480c9013a029a0a2c16f01cd050e00680b7002e015c09d871d01c7001c09f85fd0b560294a6585cd21ea190431e80f309ee146c0618109005200e4064809d0456038c138413b80ae16ac00685fd032e04d202ec05d279904de38e8b7f0b61015e02b800713d602dc00b89d713ba27944ec81910eba3dcc3d391a7013504d600b8037800e00c2000c0370001024e0498000809f013c00040138026053a099c211000104c61098000825f0eec000412d842a0002093c315000104962ba8000823347b40004117975e0002073c0e7000104569d3800082270cf4000405580aa0002087c7c70001043611e8000821714740004109a9b60002083c45b00010406a32800081ff12ac00040fd90ce000203fc07f000103ee083800081ef104c00040f58b020002078c5ef000103b61f6800081d7064c00040e980263fa2071ccf10001037e8d8800081bb004c82e40d99a7e000206bd1c500010356b45800081a75b4400040cdac460002065c6150001031e46f80008187457c00040c1a2c2000205dc013119d02e667f8000816b2db400040b3975a0002058c9690001021e0438000810b0214000408181020002057ca910001029e18c8000814b0b8400040a3874e0002050c3a90001027e1cf8000813b070c0004095836e0002047c1b30001))) (q (q (ReplayFast.packedGroup 5 0x5a7c86984d7018e0312009c0090002000c00680a50e3a04dc86980f9004220ec1bc8d5710b252a2008c0030002004a002c00100120064a2a8091002e00446f381eb000a187401f89eb005a275a00cc00d000600643338001014a009441c883706f252a46ab93610322041411c92770b921c6a012c00d000600640048001014a1c7409b90d3004220ec1bc8d5729510086082805c8033199c052808f03ba5caa00bc00900060004006835307ee27640099455012204442ef80dd04a209541468a471d3a507c5244013801a01b4099871d106e04140c8401183d60044001800101220024a2a80430009004600a804b000500060088015001a0294009802b0022002400180010156006400b89ea803300342d9805301fe19ac0398095056e58e405993df20bd005ea83800d13c6024c4f24013802207ac0104001801a005440c812f01be2cb4770866901860002008c00d014a000c20d866700120044009883906f200640e3811d002e27aa00cc00d002a02941a880cb2d561204253871b09ae03aa00bc667001a0054052806d026606940d585e91aae21ec6f288531b2e325a009c003001a029420d8667002a004c87a810526c202a411c8125277e04043bf40138006003400b81eb001200444eb89df10720e4441b811100265b8c4ee40138ab623240098f0b00ed005e03f81328023199c06f871d026e04cc86980f9001706942e88b7109ae03c2004c0350022379c00a8003004a024441c80310c3a00fc2ef8111001a0d4c004801700160e446028019005a293c51a8a611b76142493e918f089e05f405d90e9008e0e1201ac003008600c600880250075005e0088003004a02446f3883903d6001430e803f0bbe04440218017072200b45278a610c9a01e2016cde710720e4403340058222379c0c081a9279a463c32682550fce30140748947000a05ec10c400b934a28240058a0c804b0034052801100120054012802b86a2277c06b89e2804b07ac00880219bce278c4ef88371b6e19342788076802f00244eb401180220024022800d0046016a008c009001a005c0124009802a002402b80110032000c006802121ea01ba010c00900ae00ea008c0150006379c41c80910222003404f83f706a61b4c04589d9005a177c06e8247019a5a7c07c8ab701b22c0c3348da502721af42468b89021500260018009002a0064006809f014a0044b2783df0da24bac30b8541091247e425f856d014d00460068003001202bc08596ab00fa03e436892eb02e6580c2428ab68017039406e4009801a027c00a80a50da603dc163807f00820154b27889b00560dc2001c007001a002c9f18de70006) (ReplayFast.packedGroup 4 0x3c061802901e6004200fc9e500421e9c7b9804d208a1a9c00f81550135008602c8a028017029407d874f200e030c079806324ee002a00dc00d0cbe005405280df00360d4400b80210142021c09340218cbe401c08380290d5e036a00dc0490e3a03ea00cc65f0d8e045c3a28023023600ca004c005001a0004099874f200e00240798b4a802700340528122800b0014009808900260014006835314b251fc5308a670f4220dc41c8aab283a256c0178f5c802727ac0028001001a567c2f489e5002600241e58b3513c1004e33084d70e9e13340a0400981860294b6040058012004c00c800513d6156c4eb806113c6000c8d38653218e249c1ea801c800b006400280008033004c00480010032006c4f5401d91a22a0c16888371072177c373401bab6a17a44eb91a713c6000c4f086530f0a040a00cc00d0e8a198481a801a8027004c4ec4017804e02740604013801200047c489eb13ae27744f08015130a1e4c90181570d4e16a400f4009801227ac4f0800d000202e4070400980020074002c0710019000e1e98098800301ac00380150002000c004945506f200140068017009d0046052927727be1732001c005002a000c000800900220d440098839106e0de400680a500320644082823924ee17242c54019801a00542e681a50b96)) (q (ReplayFast.packedGroup 2 0x34052812313ae278c00189db0f7627648d385e50039002e4f58005001a0004052812307ee00241a9800b001e27944ec841513b639cc4f18d3d0eea00bc06e400f800a000403a80050002002c00680a502460fdc02f400b800a033c000400993d6000400280090026005400680190036002c1a88017003e) (ReplayFast.packedGroup 1 0xae2001c03580030002001400a8528800b003400a80b91bd1000e4f5800b000a000400480cf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z4089,Z982,Z982⟩,(R (R Z1612 u64 64) u160 160),(R u109 Z2411 109)⟩,⟨⟨Z459,Z3297,Z459,Z459⟩,(R u7 Z1127 7),(R u100 Z1773 100),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z635 6),Z3496,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1950 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2814⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3085,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1013,Z4119,Z1013,Z1013⟩,Z1633,Z2439⟩,⟨⟨Z504,Z3313,Z504,Z504⟩,Z1170,(R u100 Z1832 100),Z2606⟩,⟨⟨Z686,Z3583,Z686,Z686⟩,Z1387,(R u71 Z1994 71),Z2755⟩,⟨⟨Z849,(R (R Z4033 u27 27) u91 91),Z849,Z849⟩,Z1509,(R u100 Z2251 100),Z2839⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4145,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R Z2484 u110 110)⟩,⟨⟨Z557,Z3357,Z557,Z557⟩,Z1200,(R u100 Z1849 100),Z2644⟩,⟨⟨(R u71 Z727 71),Z3644,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u100 Z2043 100),Z2777⟩,⟨⟨Z886,Z4052,Z886,Z886⟩,Z1529,(R u100 Z2267 100),Z2859⟩⟩,⟨⟨⟨Z425,Z3247,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1722 100),(R u121 Z2519 121)⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,(R u121 Z1249 121),(R Z1901 u69 69),(R u100 Z2687 100)⟩,⟨⟨Z771,Z3746,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),Z2126,Z2796⟩,⟨⟨Z937,(R (R Z4071 u27 27) u91 91),Z937,Z937⟩,Z1563,Z2348,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2938 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4095,Z989,Z989⟩,Z1618,Z2415⟩,⟨⟨(R Z468 u66 66),Z3301,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1142 71),(R u100 Z1778 100),Z2570⟩,⟨⟨(R u6 Z647 6),Z3505,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1301,(R u7 Z1965 7),Z2732⟩,⟨⟨(R u65 Z821 65),Z4019,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2201,Z2819⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3099 u122 122),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1027 u5 5),Z4124,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3317,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1178,(R u100 Z1836 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3603,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R u71 Z2002 71),Z2759⟩,⟨⟨Z860,Z4038,Z860,Z860⟩,Z1513,Z2255,Z2844⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3210 u110 110) u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4149,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),Z2488⟩,⟨⟨Z565,Z3375,Z565,Z565⟩,(R Z1210 u72 72),(R (R Z1874 u5 5) u45 45),Z2675⟩,⟨⟨Z735,Z3663,Z735,Z735⟩,(R Z1422 u91 91),Z2051,Z2782⟩,⟨⟨(R Z895 u66 66),Z4057,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1533,(R u109 Z2317 109),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z433,Z3257,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4165,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1730 100),(R u121 Z2528 121)⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,(R u121 Z1261 121),(R u6 Z1915 6),Z2691⟩,⟨⟨Z778,Z3754,Z778,Z778⟩,Z1466,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2802⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4075 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1575,Z2382,Z2899⟩⟩⟩,⟨⟨⟨⟨Z141,(R u121 Z3027 121),Z141,Z141⟩,⟨Z995,Z4099,Z995,Z995⟩,Z1623,(R u109 Z2420 109)⟩,⟨⟨(R Z473 u66 66),Z3305,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1150 71),Z1789,Z2583⟩,⟨⟨(R u6 Z653 6),Z3521,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1312,(R u7 Z1973 7),Z2745⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2215,Z2824⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3104 u122 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1037,Z4128,Z1037,Z1037⟩,(R u1 Z1644 1),Z2466⟩,⟨⟨Z532,Z3321,Z532,Z532⟩,(R Z1187 u8 8),(R u100 Z1840 100),Z2627⟩,⟨⟨(R u7 Z704 7),Z3611,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,Z2011,Z2764⟩,⟨⟨Z872,Z4043,Z872,Z872⟩,Z1518,Z2259,Z2849⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,(R u57 Z2497 57)⟩,⟨⟨Z569,Z3382,Z569,Z569⟩,(R Z1215 u72 72),Z1881,(R u100 Z2679 100)⟩,⟨⟨Z749,Z3689,Z749,Z749⟩,(R Z1426 u91 91),(R u57 Z2072 57),Z2786⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,Z1538,(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3261 u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1105,(R Z1744 u66 66),Z2537⟩,⟨⟨(R u109 Z613 109),Z3446,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1275,(R u6 Z1923 6),Z2700⟩,⟨⟨(R Z787 u72 72),Z3816,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1477 u125 125),(R (R Z2165 u105 105) u110 110),Z2806⟩,⟨⟨Z963,Z4080,Z963,Z963⟩,(R Z1583 u91 91),Z2390,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z3039 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z4115,Z1001,Z1001⟩,Z1627,Z2427⟩,⟨⟨Z487,Z3309,Z487,Z487⟩,(R u71 Z1156 71),(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1320 u122 122),(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z837 65),Z4029,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,(R Z2219 u105 105),Z2835⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1045,Z4141,Z1045,Z1045⟩,(R u1 Z1653 1),Z2470⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3328,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1193,(R u100 Z1845 100),Z2640⟩,⟨⟨(R u71 Z720 71),Z3635,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R (R Z2034 u8 8) u36 36),Z2768⟩,⟨⟨Z878,Z4047,Z878,Z878⟩,Z1523,(R u100 Z2263 100),Z2855⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3242,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4157,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1715 u2 2) u36 36),(R u57 Z2505 57)⟩,⟨⟨Z575,Z3388,Z575,Z575⟩,(R u57 Z1226 57),(R u109 Z1889 109),(R u100 Z2683 100)⟩,⟨⟨(R Z760 u8 8),Z3697,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1439,(R Z2086 u45 45),Z2791⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4066 u27 27) u91 91),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1550,Z2342,Z2890⟩⟩,⟨⟨⟨Z451,Z3293,Z451,Z451⟩,(R u7 Z1120 7),Z1760,Z2551⟩,⟨⟨(R u109 Z622 109),Z3488,(R u109 Z622 109),(R u109 Z622 109)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),Z2713⟩,⟨⟨(R u1 Z795 1),Z3824,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R (R Z2169 u110 110) u122 122),Z2810⟩,⟨⟨(R (R Z977 u52 52) u148 148),Z4085,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1590,(R Z2404 u45 45),Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,Z4091,Z984,Z984⟩,(R (R Z1613 u64 64) u160 160),(R u109 Z2412 109)⟩,⟨⟨Z460,Z3298,Z460,Z460⟩,(R u7 Z1129 7),(R u100 Z1774 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3498,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1297,(R Z1952 u110 110),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2815⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3087,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,Z1634,Z2444⟩,⟨⟨Z507,Z3314,Z507,Z507⟩,Z1172,(R u100 Z1833 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3585,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1388,(R u71 Z1997 71),Z2756⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1510,Z2252,Z2840⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3206 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),Z4146,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R Z2485 u110 110)⟩,⟨⟨Z560,Z3359,Z560,Z560⟩,Z1202,(R u100 Z1850 100),Z2645⟩,⟨⟨(R u71 Z729 71),Z3645,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2045,Z2778⟩,⟨⟨Z889,Z4053,Z889,Z889⟩,Z1530,Z2268,Z2862⟩⟩,⟨⟨⟨Z427,Z3254,Z427,Z427⟩,⟨(R u70 Z1093 70),Z4162,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨Z592,Z3417,Z592,Z592⟩,(R u121 Z1251 121),Z1905,Z2688⟩,⟨⟨Z772,Z3749,Z772,Z772⟩,Z1457,Z2135,Z2797⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4072 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1564,(R Z2351 u45 45),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2943 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4096,Z990,Z990⟩,Z1619,Z2416⟩,⟨⟨(R Z469 u66 66),Z3302,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1144 71),(R u100 Z1780 100),Z2571⟩,⟨⟨(R u6 Z648 6),Z3506,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1303,(R u7 Z1967 7),Z2736⟩,⟨⟨(R u65 Z824 65),Z4021,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2203,Z2820⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3100 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4125,Z1032,Z1032⟩,Z1638,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3318,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1181,(R u100 Z1837 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3606,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u71 Z2003 71),Z2760⟩,⟨⟨Z863,Z4040,Z863,Z863⟩,Z1514,Z2256,Z2845⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3211,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4150,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1685 65),(R u57 Z2490 57)⟩,⟨⟨Z566,Z3376,Z566,Z566⟩,(R Z1212 u72 72),(R (R Z1876 u5 5) u45 45),(R u100 Z2676 100)⟩,⟨⟨Z739,Z3665,Z739,Z739⟩,(R Z1423 u91 91),(R u100 Z2054 100),Z2783⟩,⟨⟨(R Z896 u66 66),Z4058,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1534,(R (R (R u109 (R Z2323 u105 105) 109) u110 110) u125 125),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z434,(R Z3258 u125 125),Z434,Z434⟩,⟨(R u70 Z1100 70),Z4166,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1731 100),(R u121 Z2529 121)⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,(R Z1263 u91 91),(R u6 Z1918 6),(R u100 Z2692 100)⟩,⟨⟨Z781,Z3756,Z781,Z781⟩,Z1468,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2803⟩,⟨⟨Z951,(R (R Z4076 u27 27) u91 91),Z951,Z951⟩,Z1576,Z2387,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u121 Z3028 121),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z998,Z4100,Z998,Z998⟩,Z1624,(R u109 Z2421 109)⟩,⟨⟨Z474,Z3306,Z474,Z474⟩,(R u71 Z1152 71),(R Z1798 u67 67),Z2586⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1317 u122 122),(R u7 Z1974 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2216,Z2829⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,(R u1 Z1647 1),Z2467⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3323,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1189 u8 8),(R u100 Z1841 100),Z2629⟩,⟨⟨(R u7 Z706 7),Z3613,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1400 u27 27),Z2019,Z2765⟩,⟨⟨Z873,Z4044,Z873,Z873⟩,Z1519,(R u100 Z2260 100),Z2850⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4154,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,(R u57 Z2499 57)⟩,⟨⟨Z570,Z3384,Z570,Z570⟩,Z1216,(R u109 Z1883 109),Z2680⟩,⟨⟨Z752,Z3690,Z752,Z752⟩,Z1428,(R u57 Z2074 57),Z2787⟩,⟨⟨Z905,Z4062,Z905,Z905⟩,Z1543,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z2887⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3263 u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1110,Z1746,Z2541⟩,⟨⟨(R u109 Z616 109),Z3469,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1277,(R u6 Z1924 6),Z2701⟩,⟨⟨(R Z789 u72 72),Z3817,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1478 u125 125),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2807⟩,⟨⟨(R Z972 u148 148),Z4082,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1585 u91 91),Z2392,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R Z3050 u91 91),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4116,Z1002,Z1002⟩,Z1628,Z2433⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3310,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1158,(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨Z840,Z4030,Z840,Z840⟩,Z1505,(R Z2220 u105 105),Z2836⟩⟩,⟨⟨⟨Z368,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z368,Z368⟩,⟨Z1048,Z4142,Z1048,Z1048⟩,(R u1 Z1655 1),Z2471⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,Z1194,(R u100 Z1846 100),Z2641⟩,⟨⟨(R u71 Z721 71),Z3639,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u100 Z2038 100),Z2770⟩,⟨⟨Z880,(R (R Z4048 u27 27) u91 91),Z880,Z880⟩,Z1525,(R u100 Z2264 100),Z2856⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3243,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1079 u150 150),Z4158,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R (R Z1716 u2 2) u36 36),(R u57 Z2506 57)⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,(R u57 Z1234 57),Z1890,Z2684⟩,⟨⟨(R Z761 u8 8),Z3699,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1450 u61 61) u157 157),Z2117,Z2792⟩,⟨⟨Z925,(R (R Z4067 u27 27) u91 91),Z925,Z925⟩,(R Z1555 u27 27),Z2343,Z2892⟩⟩,⟨⟨⟨Z453,Z3294,Z453,Z453⟩,(R u7 Z1122 7),Z1763,Z2560⟩,⟨⟨(R u109 Z625 109),Z3489,(R u109 Z625 109),(R u109 Z625 109)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1941 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),Z3854,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,Z2170,Z2811⟩,⟨⟨Z978,Z4086,Z978,Z978⟩,Z1598,(R Z2406 u45 45),Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z4092,Z985,Z985⟩,Z1616,Z2413⟩,⟨⟨Z463,Z3299,Z463,Z463⟩,(R u7 Z1130 7),(R u100 Z1775 100),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3500,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1298,Z1958,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z811 1),(R (R Z4017 u27 27) u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2817⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,Z1635,Z2450⟩,⟨⟨Z513,Z3315,Z513,Z513⟩,Z1174,(R u100 Z1834 100),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3598,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R u71 Z1999 71),Z2757⟩,⟨⟨Z856,Z4035,Z856,Z856⟩,Z1511,Z2253,Z2841⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4147,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2486⟩,⟨⟨Z561,Z3372,Z561,Z561⟩,Z1204,(R u100 Z1851 100),Z2646⟩,⟨⟨(R u71 Z730 71),Z3651,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,(R u100 Z2048 100),Z2780⟩,⟨⟨(R Z892 u66 66),Z4055,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1531,(R u100 Z2269 100),Z2863⟩⟩,⟨⟨⟨Z428,Z3255,Z428,Z428⟩,⟨(R u70 Z1095 70),Z4163,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3424,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u121 Z1252 121),(R u6 Z1912 6),(R u100 Z2689 100)⟩,⟨⟨Z775,Z3750,Z775,Z775⟩,Z1460,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2800⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4073 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1569,(R Z2353 u45 45),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z991,Z4097,Z991,Z991⟩,Z1620,Z2418⟩,⟨⟨(R Z471 u66 66),Z3303,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1146 71),Z1784,Z2579⟩,⟨⟨(R u6 Z650 6),Z3517,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1306,(R u7 Z1968 7),Z2738⟩,⟨⟨(R u65 Z826 65),Z4022,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,Z2206,Z2821⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3101 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,Z1639,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,(R Z1184 u8 8),(R u100 Z1838 100),Z2623⟩,⟨⟨(R u7 Z701 7),Z3608,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,(R u71 Z2004 71),Z2761⟩,⟨⟨(R Z866 u2 2),Z4041,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1516,(R u100 Z2257 100),Z2846⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3231,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4151,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1687 u105 105),(R u57 Z2493 57)⟩,⟨⟨Z567,Z3378,Z567,Z567⟩,(R Z1213 u72 72),Z1879,Z2677⟩,⟨⟨Z745,Z3668,Z745,Z745⟩,(R Z1424 u91 91),(R Z2061 u72 72),Z2784⟩,⟨⟨(R Z897 u66 66),Z4059,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1536,(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z437,(R Z3259 u125 125),Z437,Z437⟩,⟨(R u70 Z1102 70),Z4167,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1733 100),(R u121 Z2531 121)⟩,⟨⟨(R u109 Z610 109),Z3443,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1269,(R u6 Z1920 6),(R u100 Z2693 100)⟩,⟨⟨Z784,Z3773,Z784,Z784⟩,Z1471,Z2158,Z2804⟩,⟨⟨Z952,Z4077,Z952,Z952⟩,(R Z1581 u91 91),Z2388,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u121 Z3036 121),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z999,Z4101,Z999,Z999⟩,Z1625,(R u109 Z2422 109)⟩,⟨⟨Z478,Z3307,Z478,Z478⟩,(R u71 Z1153 71),(R u100 Z1826 100),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3525,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1318 u122 122),(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z834 65),Z4027,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,(R Z2217 u105 105),Z2833⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3178,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,(R u1 Z1649 1),Z2468⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3324,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1190,(R u100 Z1842 100),Z2638⟩,⟨⟨(R u71 Z714 71),Z3632,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,Z2025,Z2766⟩,⟨⟨Z875,Z4045,Z875,Z875⟩,Z1520,Z2261,Z2853⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨Z573,Z3385,Z573,Z573⟩,(R u57 Z1223 57),Z1884,(R u100 Z2681 100)⟩,⟨⟨Z755,Z3691,Z755,Z755⟩,Z1430,(R u57 Z2078 57),Z2788⟩,⟨⟨Z911,(R (R Z4063 u27 27) u91 91),Z911,Z911⟩,Z1544,Z2340,Z2888⟩⟩,⟨⟨⟨Z448,Z3291,Z448,Z448⟩,(R u7 Z1116 7),Z1757,Z2547⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,Z1283,(R u6 Z1925 6),Z2704⟩,⟨⟨(R Z790 u72 72),Z3818,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1479 u125 125),(R (R Z2167 u105 105) u122 122),Z2808⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4083,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R Z1586 u91 91),Z2399,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4117,Z1003,Z1003⟩,Z1629,Z2435⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3311,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1163,(R u100 Z1830 100),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3553,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u71 Z1991 71),Z2753⟩,⟨⟨Z845,Z4031,Z845,Z845⟩,Z1506,(R Z2222 u105 105),Z2837⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4143,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R Z2482 u110 110)⟩,⟨⟨Z555,Z3352,Z555,Z555⟩,Z1196,(R u100 Z1847 100),Z2642⟩,⟨⟨(R u71 Z723 71),Z3641,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,Z2040,Z2771⟩,⟨⟨Z882,Z4049,Z882,Z882⟩,Z1526,Z2265,Z2857⟩⟩,⟨⟨⟨Z421,Z3244,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1720 100),Z2511⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,(R u57 Z1235 57),(R u109 Z1892 109),(R u100 Z2685 100)⟩,⟨⟨(R Z763 u8 8),Z3742,(R Z763 u8 8),(R Z763 u8 8)⟩,(R (R Z1451 u61 61) u157 157),Z2122,Z2793⟩,⟨⟨Z928,(R (R Z4069 u27 27) u91 91),Z928,Z928⟩,(R Z1560 u27 27),Z2345,Z2893⟩⟩,⟨⟨⟨Z454,Z3295,Z454,Z454⟩,(R u7 Z1124 7),(R (R Z1768 u3 3) u36 36),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1944 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z800 1),Z3866,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1483,Z2181,Z2812⟩,⟨⟨Z979,Z4087,Z979,Z979⟩,(R (R Z1609 u64 64) u160 160),(R u109 Z2409 109),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z2936 121),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z986,Z4094,Z986,Z986⟩,Z1617,Z2414⟩,⟨⟨Z466,Z3300,Z466,Z466⟩,(R u71 Z1139 71),(R u100 Z1777 100),Z2568⟩,⟨⟨(R u6 Z644 6),Z3501,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1300,(R u7 Z1962 7),Z2729⟩,⟨⟨(R Z814 u145 145),Z4018,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2818⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3097,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3316,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1176,(R u100 Z1835 100),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3602,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,(R u71 Z2000 71),Z2758⟩,⟨⟨Z858,Z4037,Z858,Z858⟩,Z1512,(R u100 Z2254 100),Z2843⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,(R u65 Z1679 65),(R Z2487 u110 110)⟩,⟨⟨Z564,Z3373,Z564,Z564⟩,Z1207,Z1852,Z2674⟩,⟨⟨(R u71 Z732 71),Z3661,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R u100 Z2049 100),Z2781⟩,⟨⟨(R Z894 u66 66),Z4056,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1532,Z2272,Z2875⟩⟩,⟨⟨⟨Z431,Z3256,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4164,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3425,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u121 Z1260 121),(R u6 Z1914 6),(R u100 Z2690 100)⟩,⟨⟨Z777,Z3752,Z777,Z777⟩,Z1462,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2801⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4074 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1570,(R Z2354 u45 45),Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z3026 121),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z994,Z4098,Z994,Z994⟩,Z1621,(R u109 Z2419 109)⟩,⟨⟨(R Z472 u66 66),Z3304,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1148 71),Z1786,Z2580⟩,⟨⟨(R u6 Z651 6),Z3519,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1307,(R u7 Z1971 7),Z2742⟩,⟨⟨(R u65 Z828 65),Z4024,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,Z2214,Z2823⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3102 u122 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,Z1640,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,(R Z1186 u8 8),(R u100 Z1839 100),Z2625⟩,⟨⟨(R u7 Z703 7),Z3610,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1394,Z2005,Z2762⟩,⟨⟨(R Z868 u2 2),Z4042,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1517,(R u100 Z2258 100),Z2847⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨Z568,Z3380,Z568,Z568⟩,(R Z1214 u72 72),(R u109 Z1880 109),Z2678⟩,⟨⟨Z746,Z3670,Z746,Z746⟩,(R Z1425 u91 91),(R u57 Z2067 57),Z2785⟩,⟨⟨Z898,Z4060,Z898,Z898⟩,Z1537,(R (R (R u109 Z2326 109) u110 110) u125 125),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z440,(R Z3260 u125 125),Z440,Z440⟩,(R u70 Z1103 70),Z1736,(R u121 Z2532 121)⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,Z1274,(R u6 Z1921 6),Z2695⟩,⟨⟨(R Z786 u72 72),Z3810,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1476 u125 125),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2805⟩,⟨⟨Z957,Z4079,Z957,Z957⟩,(R Z1582 u91 91),Z2389,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R u121 Z3037 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1000,Z4113,Z1000,Z1000⟩,Z1626,(R u109 Z2424 109)⟩,⟨⟨Z481,Z3308,Z481,Z481⟩,(R u71 Z1155 71),(R u100 Z1827 100),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3545,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1319 u122 122),(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z835 65),Z4028,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,(R Z2218 u105 105),Z2834⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4140,Z1043,Z1043⟩,(R u1 Z1650 1),Z2469⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3327,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1191,(R u100 Z1844 100),Z2639⟩,⟨⟨(R u71 Z717 71),Z3633,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R (R Z2033 u8 8) u36 36),Z2767⟩,⟨⟨Z876,Z4046,Z876,Z876⟩,Z1522,Z2262,Z2854⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4156,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,(R u57 Z1225 57),(R u109 Z1886 109),Z2682⟩,⟨⟨Z758,Z3696,Z758,Z758⟩,Z1433,(R u57 Z2080 57),Z2790⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4064 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1549,Z2341,Z2889⟩⟩,⟨⟨⟨Z450,Z3292,Z450,Z450⟩,(R u7 Z1118 7),Z1758,Z2548⟩,⟨⟨(R u109 Z619 109),Z3472,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1286,(R u70 Z1935 70),Z2707⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,(R Z1480 u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2809⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4084,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1587,Z2401,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3083,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4118,Z1004,Z1004⟩,Z1632,Z2437⟩,⟨⟨Z501,Z3312,Z501,Z501⟩,Z1168,(R u100 Z1831 100),Z2594⟩,⟨⟨(R Z682 u110 110),Z3555,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1386,(R u71 Z1993 71),Z2754⟩,⟨⟨Z847,Z4032,Z847,Z847⟩,Z1508,Z2250,Z2838⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3199,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4144,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1661 u161 161),(R Z2483 u110 110)⟩,⟨⟨Z556,Z3353,Z556,Z556⟩,Z1198,(R u100 Z1848 100),Z2643⟩,⟨⟨(R u71 Z726 71),Z3642,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R u100 Z2042 100),Z2776⟩,⟨⟨Z884,Z4050,Z884,Z884⟩,Z1528,(R u100 Z2266 100),Z2858⟩⟩,⟨⟨⟨Z424,Z3245,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1721 100),(R u121 Z2516 121)⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,(R Z1237 u27 27),(R u109 Z1895 109),Z2686⟩,⟨⟨Z768,Z3743,Z768,Z768⟩,(R (R Z1453 u61 61) u157 157),Z2124,Z2794⟩,⟨⟨Z931,(R (R Z4070 u27 27) u91 91),Z931,Z931⟩,Z1562,Z2346,Z2894⟩⟩,⟨⟨⟨Z457,Z3296,Z457,Z457⟩,(R u7 Z1126 7),(R (R Z1769 u3 3) u36 36),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z633,Z3495,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),(R Z2723 u181 181)⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,Z2188,Z2813⟩,⟨⟨Z980,Z4088,Z980,Z980⟩,(R (R Z1610 u64 64) u160 160),(R u109 Z2410 109),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
