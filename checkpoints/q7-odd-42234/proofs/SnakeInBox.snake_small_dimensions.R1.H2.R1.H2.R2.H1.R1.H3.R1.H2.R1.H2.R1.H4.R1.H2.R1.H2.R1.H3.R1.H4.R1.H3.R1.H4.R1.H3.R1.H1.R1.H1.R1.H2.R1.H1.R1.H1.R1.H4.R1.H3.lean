import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2465319 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153054011731607728) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 3473785) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 5973401625)) (node (node (lf 9961593105864873607174) (lf 141304291885304) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 11274616839) (lf 3020251173) (lf 3020251173)) (lf 14161600707) (lf 69825364418639)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 12214255640) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 6375858207) (lf 3162451) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 117661166649416) (lf 66524279136309) (lf 66524279136309)) (lf 1728595) (lf 110016382146554406048989228))) (node (node (node (lf 1597603) (lf 17114783959) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (lf 4228341815) (lf 136354006221000)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 15301640199) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 778273)) (node (node (lf 84628054252200188107210772) (lf 3260721) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638579237) (lf 109962437656616) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173263995074) (lf 6778593321)) (node (node (lf 10805821584) (lf 3277149) (lf 10805821584) (lf 10805821584)) (node (lf 66524279021593) (lf 138552693194836) (lf 66524279021593) (lf 66524279021593)) (lf 14430134467) (lf 139104127590605))) (node (node (node (lf 1122439) (lf 8389500989) (lf 1122439) (lf 1122439)) (node (lf 101716705222793) (lf 12080685108) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866551) (lf 122060489179290)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 11274616849) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 15772459235)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 119858847760436) (lf 103916265447573) (lf 103916265447573)) (lf 5436465223) (lf 13355929156955920744490)) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455803985946) (lf 139652607492186) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 118761551708308) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 141304358953151) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 1089638) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1441185969645944864) (lf 8389304349)) (node (node (lf 99516339626131) (lf 3408153) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703081) (lf 15301640209) (lf 7583703081) (lf 7583703081)) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 499741) (lf 3227973) (lf 499741) (lf 499741)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 95119098552483) (lf 3408241) (lf 95119098552483) (lf 95119098552483)) (node (lf 846779546229620890) (lf 136355548954736) (lf 846779546229620890) (lf 846779546229620890)) (lf 122609976631447) (lf 1144045712696787118)))) (node (node (node (node (lf 286739) (lf 679987) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 3219847) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 8120901717)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 12214255623) (lf 4094042157) (lf 4094042157)) (lf 8338874188302428700867) (lf 122610245099679)) (node (node (lf 118208171532435) (lf 3375401) (lf 118208171532435) (lf 118208171532435)) (node (lf 92484965266054652776169490) (lf 14362001432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416455883) (lf 6913040425)) (node (node (lf 12819095707) (lf 3424597) (lf 12819095707) (lf 12819095707)) (node (lf 31339772715033) (lf 128656283091016) (lf 31339772715033) (lf 31339772715033)) (lf 5704933395) (lf 132507057873101))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1105925) (lf 3288670245) (lf 3288670245)) (lf 4228309039) (lf 6376087627)) (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 15704342535) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 1585318751787155488)) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 125355600674856) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 8120770601)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280873) (lf 14362132566) (lf 136901614280873) (lf 136901614280873)) (lf 1744981) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 140754468831420) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 12483338298) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551833759) (lf 745549)) (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 12214255633) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3178813) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 131953475846196) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 15235113123) (lf 3211625) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559979) (lf 136354743648356) (lf 105016045559979) (lf 105016045559979)) (lf 1761367) (lf 110620845065368920025317422))) (node (node (node (lf 1417349) (lf 140204310388959) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 16107217008) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 6376087631)) (node (node (lf 810733704834072708) (lf 3522841) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 15704342545) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125705) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 3227975) (lf 12684861589) (lf 12684861589)) (node (lf 135802102669479) (lf 109963645616186) (lf 135802102669479) (lf 135802102669479)) (lf 5436465225) (lf 62129722712141)) (node (node (lf 125905692565667) (lf 3539313) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094124077) (lf 139654620758136) (lf 4094124077) (lf 4094124077)) (lf 8191327264458147414166) (lf 62129722499121)))) (node (node (node (node (lf 1204357) (lf 2023603) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 3441021) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 5973286937)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 13422362631) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 140202699579551)) (node (node (lf 963857191810515078) (lf 3195179) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 15704342552) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 8121016393)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (node (lf 3825639449) (lf 139651399532616) (lf 3825639449) (lf 3825639449)) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 1220741) (lf 136905775325369) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 1187845) (lf 97318121824421) (lf 97318121824421)) (lf 8523341855) (lf 6107521051)) (node (node (lf 5570207763) (lf 3326217) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 16643981319) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3506485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 136350717116456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 61030211084331)) (node (node (lf 6644097059) (lf 3514795) (lf 6644097059) (lf 6644097059)) (node (lf 136351858458792) (lf 138552827412566) (lf 136351858458792) (lf 136351858458792)) (lf 5973385237) (lf 69826572574827))) (node (node (node (lf 900799099506311300) (lf 69826438225983) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 25841543503907) (lf 14228168788) (lf 25841543503907) (lf 25841543503907)) (lf 1144019321196232862) (lf 8389353549)) (node (node (lf 29138736029715) (lf 3277077) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 13422362641) (lf 16040452263) (lf 16040452263)) (lf 963883583311200390) (lf 7315693637)) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 131407411962059)) (node (node (lf 29140078338083) (lf 3441003) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399583387) (lf 16107044966) (lf 103916399583387) (lf 103916399583387)) (lf 12617996333166656897046) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 1153061708850118846) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 16912523388) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 6376054815)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (node (lf 1080961229026295952) (lf 16643981329) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 972891882211819716) (lf 6913024039)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925142) (lf 125356808634426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 101553901283135817486237712) (lf 59930565189677)) (node (node (lf 125906229469349) (lf 3473779) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504349) (lf 9076798001593970114710) (lf 132507192107217)))) (node (node (node (node (lf 1335431) (lf 135255098540210) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 3359103) (lf 783718705347707014) (lf 783718705347707014)) (lf 1135011022429913244) (lf 136903762043081)) (node (node (lf 139273) (lf 3326211) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 14362001415) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 1144036915530023070)) (node (node (lf 31338296188951) (lf 3457325) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 17046683672) (lf 12550824099) (lf 12550824099)) (lf 129207314768067) (lf 7584129097)) (node (node (lf 270367) (lf 3539287) (lf 270367) (lf 270367)) (node (lf 66524279119897) (lf 14227914836) (lf 66524279119897) (lf 66524279119897)) (lf 14698586323) (lf 132507057823949))) (node (node (node (lf 73735) (lf 1153058410315055288) (lf 73735) (lf 73735)) (node (lf 101716168335497) (lf 1089560) (lf 101716168335497) (lf 101716168335497)) (lf 69823216672815) (lf 122610245066907)) (node (node (lf 5570256915) (lf 3260685) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 17046683655) (lf 7449468971) (lf 7449468971)) (lf 56630687899719) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3424567) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 3391845) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115739) (lf 128657491050586) (lf 34638576115739) (lf 34638576115739)) (lf 119311307530389) (lf 69826572574767))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 14630821978) (lf 58827026554915) (lf 58827026554915)) (lf 4094042145) (lf 696349)) (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 14362001425) (lf 3288719401) (lf 3288719401)) (lf 5436416069) (lf 13134568224772871192612)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 55528894308389) (lf 3342701) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816351084699) (lf 131957099724906) (lf 102816351084699) (lf 102816351084699)) (lf 119311441748119) (lf 1144046262788374734))) (node (node (node (lf 647185) (lf 141304359002361) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 1105937) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 17046683665) (lf 3959857203) (lf 3959857203)) (lf 972891882211803272) (lf 61029808365639)) (node (node (lf 4228112411) (lf 3490127) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 941365585509941392) (lf 68727060930637)) (node (node (lf 8412526037914533249156) (lf 3375481) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4094074909) (lf 66526426882133) (lf 1153054011731837136))))) (node (node (node (node (node (lf 286725) (lf 1153054011597390000) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 3506553) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 48934106505241)) (node (node (lf 1302673) (lf 141304291885296) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 11275395112) (lf 4094009387) (lf 4094009387)) (lf 15235342531) (lf 69825364418591)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 12482723864) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 7584145509)) (node (node (lf 86441664369572614550798358) (lf 3227987) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825655849) (lf 119860189937736) (lf 3825655849) (lf 3825655849)) (lf 5839167571) (lf 110016824881924623227781164))) (node (node (node (lf 873787397950718084) (lf 17114783927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 4228341807) (lf 136354006204616)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 15301927012) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 6376071201)) (node (node (lf 84628054252196339615170568) (lf 3309873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638579221) (lf 116559507521576) (lf 31339638579221) (lf 31339638579221)) (lf 1679437) (lf 8121098313)) (node (node (lf 10805805200) (lf 3342685) (lf 10805805200) (lf 10805805200)) (node (lf 101717107974313) (lf 139652204838996) (lf 101717107974313) (lf 101717107974313)) (lf 14430134419) (lf 139104127590573))) (node (node (node (lf 1237127) (lf 208915598770236) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 12214255621) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 120410617757850)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 11275477032) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 15369789635)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (lf 6376005711) (lf 13355938164155175485482)) (node (node (lf 12013854883) (lf 3424615) (lf 12013854883) (lf 12013854883)) (node (lf 11584825526706189451290) (lf 15301656676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 972894631594852500) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 15704342533) (lf 102816082665643) (lf 102816082665643)) (lf 1441185969377509408) (lf 12839492371139302883356)) (node (node (lf 117108525670547) (lf 3424537) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 15302008932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 129757741859012)) (node (node (lf 10537361557) (lf 3293509) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (lf 16040845519) (lf 1941613)) (node (node (lf 99517145063587) (lf 3441009) (lf 99517145063587) (lf 99517145063587)) (node (lf 855786745484361882) (lf 138554572243056) (lf 855786745484361882) (lf 855786745484361882)) (lf 122609976533143) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 203416228479026) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 3375485) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021045) (lf 5973385241)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 12214919222) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 140202699612367)) (node (node (lf 118209782145171) (lf 3424553) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 14630469656) (lf 12282405043) (lf 12282405043)) (lf 129206509478091) (lf 8121098343)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136297) (lf 131954818023496) (lf 66524279136297) (lf 66524279136297)) (lf 6107619411) (lf 132507057873069))) (node (node (node (lf 303109) (lf 206716306915384) (lf 303109) (lf 303109)) (node (lf 2751766537) (lf 1089543) (lf 2751766537) (lf 2751766537)) (lf 4228309023) (lf 6376087579)) (node (node (lf 1543675923) (lf 3211529) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 15704580202) (lf 1433647) (lf 1433647)) (lf 7822338331541218279556) (lf 1859683)) (node (node (lf 50031738724379) (lf 3391797) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 11275124776) (lf 33538661720085) (lf 33538661720085)) (lf 663629) (lf 13282196226605524254760)) (node (node (lf 6644080675) (lf 3440993) (lf 6644080675) (lf 6644080675)) (node (lf 101717040857256) (lf 128657222615126) (lf 101717040857256) (lf 101717040857256)) (lf 48933972369429) (lf 9298240007367613317292))) (node (node (node (lf 40134926082057) (lf 17181941948) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 13422362629) (lf 828759099802173576) (lf 828759099802173576)) (lf 860289795624386718) (lf 1024091)) (node (node (lf 14161240211) (lf 3178773) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 12215001142) (lf 12819226795) (lf 12819226795)) (lf 927851487757353094) (lf 1053967672365564066)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 136351522422836) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731143) (lf 130307900334283)) (node (node (lf 8338730055520019054755) (lf 3309929) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559963) (lf 138553766936676) (lf 105016045559963) (lf 105016045559963)) (lf 47834326425623) (lf 140203907735787))) (node (node (node (lf 1679493) (lf 140204310388927) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 16643981317) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 8523604059)) (node (node (lf 954848892909928580) (lf 3162395) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132503030833321) (lf 15704662122) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 129757741613220)) (node (node (lf 846764701413228692) (lf 3342663) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (lf 7583965263) (lf 62129722712109)) (node (node (lf 125906229436579) (lf 3359091) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094124061) (lf 139654889193596) (lf 4094124061) (lf 4094124061)) (lf 9076798002144061571222) (lf 7583965233)))) (node (node (node (node (lf 1335429) (lf 1859795) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 3473789) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 8120901657)) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 13422878792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926090784102505085681668) (lf 1144036915530088654)) (node (node (lf 963870385950048390) (lf 3244331) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550856883) (lf 16107044888) (lf 12550856883) (lf 12550856883)) (lf 120410416439491) (lf 8121016361)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639541) (lf 117661971955796) (lf 8120639541) (lf 8120639541)) (lf 6107586579) (lf 139104127639757))) (node (node (node (lf 1351813) (lf 141303956054201) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 1089553) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705591) (lf 52232909905947)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 16644104312) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3522869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 138549740404776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480331) (lf 59930565173291)) (node (node (lf 3422904355) (lf 3539297) (lf 3422904355) (lf 3422904355)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 5704818709) (lf 69826572574823))) (node (node (node (lf 237585) (lf 210015244632158) (lf 237585) (lf 237585)) (node (lf 32438747504683) (lf 14362001413) (lf 32438747504683) (lf 32438747504683)) (lf 1144019320927797406) (lf 8389353501)) (node (node (lf 46732801122323) (lf 3293461) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 13422960712) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 7315693605)) (node (node (lf 2214830107) (lf 3473729) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947558) (lf 109963377180726) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 131407411962027)) (node (node (lf 55528894275619) (lf 3457387) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911276715) (lf 16643981414) (lf 105015911276715) (lf 105015911276715)) (lf 12617969311018801217558) (lf 140203907735727))) (node (node (node (lf 918828892453732484) (lf 1153061708849987774) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 17046683653) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 8523604047)) (node (node (lf 30238247673875) (lf 3408159) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961228892078224) (lf 16644186232) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 936859236700815496) (lf 7449927751)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 12483084346) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 114912858317001) (lf 68726792478797)) (node (node (lf 125906229502117) (lf 3506547) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860085) (lf 1777753) (lf 132507192107185)))) (node (node (node (node (lf 1597575) (lf 17114800375) (lf 1597575) (lf 1597575)) (node (lf 819747502366670982) (lf 3383707) (lf 819747502366670982) (lf 819747502366670982)) (lf 1135011022429847708) (lf 136903762026697)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 14362402902) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 1144036915261587614)) (node (node (lf 48930482233367) (lf 3178801) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 98967321215016) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 7584129065)) (node (node (lf 2214830105) (lf 3391835) (lf 2214830105) (lf 2214830105)) (node (lf 3825541145) (lf 128657088397396) (lf 3825541145) (lf 3825541145)) (lf 14295916739) (lf 132507057823917))) (node (node (node (lf 188423) (lf 136905708208312) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 11274616837) (lf 101716705222821) (lf 101716705222821)) (lf 69823216672799) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 17046757502) (lf 4228243495) (lf 4228243495)) (lf 47834057990211) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3473719) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740181) (lf 109963242962996) (lf 101716973740181) (lf 101716973740181)) (lf 1062963875027697860) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 3424613) (lf 11476967587) (lf 11476967587)) (node (lf 94902964506261946789871642) (lf 131956025983066) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 117112149942421) (lf 69826438324327))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 15301640197) (lf 58827831894059) (lf 58827831894059)) (lf 11806195463340117327904) (lf 1024077)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703087) (lf 14362484822) (lf 7583703087) (lf 7583703087)) (lf 5436416009) (lf 130307497681093)) (node (node (lf 270365) (lf 3490115) (lf 270365) (lf 270365)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844221098) (lf 136355146301546) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610110881991) (lf 1144046262788374702))) (node (node (node (lf 385055) (lf 141304359002353) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 1187975) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14161584323) (lf 52232909938719)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 17046839422) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 61029808365607)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (node (lf 3825655861) (lf 138550948364346) (lf 3825655861) (lf 3825655861)) (lf 1080978823360118928) (lf 68727060930605)) (node (node (lf 8412526040113556504708) (lf 3408249) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8389107765) (lf 48934106603545) (lf 1153054011731837104))))) (node (node (node (node (node (lf 155655) (lf 811091) (lf 155655) (lf 155655)) (node (lf 56628003266595) (lf 3539321) (lf 56628003266595) (lf 56628003266595)) (lf 95509714816837451367415836) (lf 66526426882073)) (node (node (lf 1433745) (lf 141304291852528) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 12080021511) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 122610245099727)) (node (node (lf 84023517546408279781031942) (lf 3227943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840803) (lf 13422362648) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 8121016421)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (node (lf 3825655833) (lf 125357748158536) (lf 3825655833) (lf 3825655833)) (lf 6107603027) (lf 132507057873125))) (node (node (node (lf 1089541) (lf 16577650871) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 3539327) (lf 3288670247) (lf 3288670247)) (lf 4228341791) (lf 1794139)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 835591) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 729121)) (node (node (lf 84628054252200188107210760) (lf 3227955) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661834789) (lf 117659019165736) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 8121098281)) (node (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (node (lf 136901614297269) (lf 119861129461846) (lf 136901614297269) (lf 136901614297269)) (lf 14698569923) (lf 8855504637150434525356))) (node (node (node (lf 1368199) (lf 141304224653501) (lf 1368199) (lf 1368199)) (node (lf 828759099802173604) (lf 12214902838) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551866527) (lf 999919527894007962)) (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 12080021521) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 15369789603)) (node (node (lf 120409073901723) (lf 3440955) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 12080431156) (lf 103915996881045) (lf 103915996881045)) (lf 7449747535) (lf 131407546245347)) (node (node (lf 15235080355) (lf 3457383) (lf 15235080355) (lf 15235080355)) (node (lf 11584834533905444192282) (lf 128658162139236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 117112082825364) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 15704563818) (lf 129204361732267) (lf 129204361732267)) (lf 1441184869865881632) (lf 1826911)) (node (node (lf 117110136283283) (lf 3473689) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 835601) (lf 97318524526761) (lf 97318524526761)) (lf 119311039013063) (lf 129757741858980)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 125905424130211) (lf 3457393) (lf 125905424130211) (lf 125905424130211)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (lf 135804653068439) (lf 62129856716849)))) (node (node (node (node (lf 548899) (lf 2023651) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 3391869) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021037) (lf 66526426865689)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 12482723847) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 15301640216) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 7584145481)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136281) (lf 136352864600136) (lf 66524279136281) (lf 66524279136281)) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 565253) (lf 141303956299993) (lf 565253) (lf 565253)) (node (lf 3288670217) (lf 1106053) (lf 3288670217) (lf 3288670217)) (lf 8523341879) (lf 6107586635)) (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 16107044871) (lf 3288719403) (lf 3288719403)) (lf 8412634141899923931268) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3424565) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 128654135607336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 893005) (lf 1925227)) (node (node (lf 2886000675) (lf 3473761) (lf 2886000675) (lf 2886000675)) (node (lf 136351858475188) (lf 131955757547606) (lf 136351858475188) (lf 136351858475188)) (lf 5704933445) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 16980476092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828759099802157192) (lf 13422862408) (lf 828759099802157192) (lf 828759099802157192)) (lf 1144019321196298414) (lf 745501)) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 12482723857) (lf 16040452267) (lf 16040452267)) (lf 963880284776317062) (lf 1876069)) (node (node (lf 981886983952629915) (lf 3375425) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449862223) (lf 130307900334251)) (node (node (lf 1351717) (lf 3359083) (lf 1351717) (lf 1351717)) (node (lf 103916399648939) (lf 139653278580836) (lf 103916399648939) (lf 103916399648939)) (lf 52232641372183) (lf 132507192090831))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 16644087928) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 6376054863)) (node (node (lf 954862087049461892) (lf 3195163) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 797232803100295312) (lf 16107044881) (lf 797232803100295312) (lf 797232803100295312)) (lf 114912455598217) (lf 7449927779)) (node (node (lf 1302559) (lf 3424585) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 117660227125306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7583965261) (lf 68726792478821)) (node (node (lf 99517413531813) (lf 3391859) (lf 99517413531813) (lf 99517413531813)) (lf 8389107771) (lf 9076770979996205891734) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597573) (lf 1859763) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 3506557) (lf 100617059377319) (lf 100617059377319)) (lf 851282596235411612) (lf 119311441764553)) (node (node (lf 927837191354318982) (lf 3260675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 14227767303) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 1004422578034032798)) (node (node (lf 963870386419851398) (lf 3260715) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12282388643) (lf 16643981336) (lf 12282388643) (lf 12282388643)) (lf 129206509461699) (lf 6912811049)) (node (node (lf 2214846489) (lf 3473751) (lf 2214846489) (lf 2214846489)) (node (lf 31339638497305) (lf 119860995244116) (lf 31339638497305) (lf 31339638497305)) (lf 102157552558725185994768402) (lf 139104127639725))) (node (node (node (lf 1613957) (lf 140754200477912) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 1187973) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 50033349713947)) (node (node (lf 3422740499) (lf 3195149) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 16912449543) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3359031) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608667668) (lf 139649252048936) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 59930564976683)) (node (node (lf 6644129827) (lf 3309923) (lf 6644129827) (lf 6644129827)) (node (lf 33539064487979) (lf 125358956118106) (lf 33539064487979) (lf 33539064487979)) (lf 12544182333624451366932) (lf 62129856897103))) (node (node (node (lf 368657) (lf 210015244632126) (lf 368657) (lf 368657)) (node (lf 58826892337187) (lf 14362386518) (lf 58826892337187) (lf 58826892337187)) (lf 4228358193) (lf 696397)) (node (node (lf 29139004497941) (lf 3326229) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 14227767313) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4899528773) (lf 6778560549)) (node (node (lf 1946378261) (lf 3506497) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 116560447045686) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 29140078370853) (lf 3178861) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276699) (lf 16912449638) (lf 105015911276699) (lf 105015911276699)) (lf 12617996333166656798742) (lf 140203773485263))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 17046741118) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 8523603999)) (node (node (lf 47830433718291) (lf 3490079) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 16912449553) (lf 1466419) (lf 1466419)) (lf 972888033719779464) (lf 7449927719)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651826838) (lf 128655343566906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 6641602578041397330052) (lf 3539315) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860077) (lf 5973401685) (lf 141303419347153)))) (node (node (node (node (lf 1335443) (lf 16712130775) (lf 1335443) (lf 1335443)) (node (lf 819750800968704134) (lf 3408255) (lf 819750800968704134) (lf 819750800968704134)) (lf 1135011022027194524) (lf 119311374647496)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 14630469639) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 778329)) (node (node (lf 48932092846103) (lf 3211569) (lf 48932092846103) (lf 48932092846103)) (node (lf 6863008549520194945170) (lf 100066832859176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053955576194228418) (lf 8121000009)) (node (node (lf 270365) (lf 3440987) (lf 270365) (lf 270365)) (node (lf 8120639529) (lf 131955623329876) (lf 8120639529) (lf 8120639529)) (lf 14295916691) (lf 139104396091597))) (node (node (node (lf 319495) (lf 140754200232120) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 11275378728) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 122060489244874)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 196625) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3506487) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 116560312827956) (lf 103915996995733) (lf 103915996995733)) (lf 1695823) (lf 109411845445267746617638954)) (node (node (lf 12013838499) (lf 3457381) (lf 12013838499) (lf 12013838499)) (node (lf 11584834534455804051498) (lf 136354072559706) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 119311307415701) (lf 61030076833871))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 15301910628) (lf 58827831861283) (lf 58827831861283)) (lf 1441185969646010416) (lf 1024029)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 14630469649) (lf 3288703017) (lf 3288703017)) (lf 99135164195684672269221896) (lf 130307497681061)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091763) (lf 12214648886) (lf 105015777091763) (lf 105015777091763)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 88253503491431971867082756) (lf 3309935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221082) (lf 138554169589866) (lf 855787295844221082) (lf 855787295844221082)) (lf 135804653084887) (lf 1080995317913600174))) (node (node (node (lf 647199) (lf 141304358969585) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 196615) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 69825364451407)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187603) (lf 11274616856) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 56631493189671)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 139650460008506) (lf 31339772813353) (lf 31339772813353)) (lf 1080978823360086160) (lf 68726792429645)) (node (node (lf 1368103) (lf 3424633) (lf 1368103) (lf 1368103)) (lf 8389107757) (lf 5973401673) (lf 1085498367919390896))))) (node (node (node (node (node (lf 548871) (lf 811059) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 3187075) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665325) (lf 5973385289)) (node (node (lf 1695889) (lf 141304157634800) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 12080701492) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 140202699612375)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 14227767320) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 6913040457)) (node (node (lf 10671579287) (lf 3391829) (lf 10671579287) (lf 10671579287)) (node (lf 8120639543) (lf 13422608456) (lf 8120639543) (lf 8120639543)) (lf 5704933443) (lf 139104396091627))) (node (node (node (lf 73733) (lf 1144050661371592886) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 57349) (lf 26940786647049) (lf 26940786647049)) (lf 8523341883) (lf 6376087635)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 1106022) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 663585)) (node (node (lf 84628054252200188107194376) (lf 3277107) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661834773) (lf 119858042454056) (lf 33538661834773) (lf 33538661834773)) (lf 630859) (lf 7583899689)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297257) (lf 125358687682646) (lf 136901614297257) (lf 136901614297257)) (lf 14698569875) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 17181941996) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 12482723845) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551833775) (lf 745557)) (node (node (lf 14161207443) (lf 3293455) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 12080783412) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3522875) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 128654940913716) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989323) (lf 131407546245323)) (node (node (lf 12013887651) (lf 3539303) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559987) (lf 131956697071716) (lf 105016045559987) (lf 105016045559987)) (lf 118761551593620) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 16107044869) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 6376087639)) (node (node (lf 117110136348821) (lf 3490073) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 1187942) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614601) (lf 125909249589412)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (node (lf 135802505339063) (lf 139650191573046) (lf 135802505339063) (lf 135802505339063)) (lf 1712209) (lf 68727060930667)) (node (node (lf 99517413499043) (lf 3482023) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094124085) (lf 138555109113976) (lf 4094124085) (lf 4094124085)) (lf 9076798002144061571270) (lf 7584194609)))) (node (node (node (node (lf 9518817198302440767492) (lf 2023635) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 3416479) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021021) (lf 8120901705)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 12483354682) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 140202699579599)) (node (node (lf 819742003734659206) (lf 3162411) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170915) (lf 835608) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 7584145449)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (node (lf 3825639465) (lf 138551887888456) (lf 3825639465) (lf 3825639465)) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 1122437) (lf 141303956299961) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 139269) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8523341871) (lf 6107586587)) (node (node (lf 3422724115) (lf 3293449) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 16107233392) (lf 3288719399) (lf 3288719399)) (lf 8412670170696942895236) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3473717) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 131952670539816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 61030211084363)) (node (node (lf 3422871587) (lf 3490145) (lf 3422871587) (lf 3422871587)) (node (lf 136351858475176) (lf 136353804124246) (lf 136351858475176) (lf 136351858475176)) (lf 5704933397) (lf 62129856929895))) (node (node (node (lf 756683911430455428) (lf 2089087) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 1144019321196298398) (lf 8389353557)) (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 12483436602) (lf 12819226791) (lf 12819226791)) (lf 963883583378350214) (lf 59930162520101)) (node (node (lf 981886983952621714) (lf 3408193) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 100949364644900102929465414) (lf 130307900137643)) (node (node (lf 29139809902627) (lf 3391851) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648923) (lf 15704342630) (lf 103916399648923) (lf 103916399648923)) (lf 12617996333166656897094) (lf 132507192090799))) (node (node (node (lf 1679517) (lf 1153061708850118878) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 16912449541) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 8523604055)) (node (node (lf 954862087519248516) (lf 3244315) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1080961229026328720) (lf 16107315312) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 119310502109321) (lf 6913024071)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7583965257) (lf 59930565189709)) (node (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504365) (lf 9076798002144061472918) (lf 141303419363565)))) (node (node (node (node (lf 1204359) (lf 1728691) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 3539325) (lf 100617059360931) (lf 100617059360931)) (lf 1135011022429913260) (lf 136903762043093)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 14228185172) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 1144036915530088606)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 16912449560) (lf 12282388627) (lf 12282388627)) (lf 129207314800843) (lf 8121098341)) (node (node (lf 2214846489) (lf 3490135) (lf 2214846489) (lf 2214846489)) (node (lf 66524279119913) (lf 125358553464916) (lf 66524279119913) (lf 66524279119913)) (lf 14430150867) (lf 139104396091621))) (node (node (node (lf 1105927) (lf 140754200477880) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 196613) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 12765570287405265141786)) (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 16912539772) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3408183) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447603) (lf 100067638165556) (lf 103916265447603) (lf 103916265447603)) (lf 15906513101) (lf 61030076801067)) (node (node (lf 87650737709102135901454371) (lf 3375461) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064422427) (lf 14630568026) (lf 33539064422427) (lf 33539064422427)) (lf 119311307530437) (lf 69826572574799))) (node (node (node (lf 630801) (lf 210015244501054) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 14630469637) (lf 58827831877675) (lf 58827831877675)) (lf 4228358177) (lf 1024085)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 14228267092) (lf 1450033) (lf 1450033)) (lf 5436416071) (lf 59930162274341)) (node (node (lf 237595) (lf 3522881) (lf 237595) (lf 237595)) (node (lf 11437233557518980268054) (lf 117659958689846) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 129207851638955)) (node (node (lf 55528357437477) (lf 3309933) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911211163) (lf 17046683750) (lf 105015911211163) (lf 105015911211163)) (lf 12617996332616565440534) (lf 140203773485231))) (node (node (node (lf 385041) (lf 1148553160883421374) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 1187847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 52232909938767)) (node (node (lf 30238650343447) (lf 3359011) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 16912621692) (lf 3691421747) (lf 3691421747)) (lf 972891882211819656) (lf 6912794663)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4094074925) (lf 48934106603593) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 16712130743) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 3441023) (lf 819750800901554310) (lf 819750800901554310)) (lf 1564735) (lf 136354006221012)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 14630838362) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 778321)) (node (node (lf 84626873552489231146975240) (lf 3244337) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482805) (lf 102265856147496) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 8120999977)) (node (node (lf 270361) (lf 3178845) (lf 270361) (lf 270361)) (node (lf 8120639513) (lf 136353669906516) (lf 8120639513) (lf 8120639513)) (lf 14698602707) (lf 139104396091565))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 101716168319113) (lf 12080021509) (lf 101716168319113) (lf 101716168319113)) (lf 105015911309471) (lf 122060489244826)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 1187864) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 120409073885339) (lf 3522871) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 117659824472116) (lf 103916265447589) (lf 103916265447589)) (lf 5436465227) (lf 13355938164705535279146)) (node (node (lf 15235063971) (lf 3539301) (lf 15235063971) (lf 15235063971)) (node (lf 11584834534455804051482) (lf 138553095848026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 118761551708356) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 141304358953183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 835589) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1441185969646010400) (lf 8389304397)) (node (node (lf 83418980840616371454885892) (lf 3375385) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583703085) (lf 14630920282) (lf 7583703085) (lf 7583703085)) (lf 114912455614661) (lf 125909316706469)) (node (node (lf 237589) (lf 3195205) (lf 237589) (lf 237589)) (node (lf 101717107957927) (lf 128655075131446) (lf 101717107957927) (lf 101717107957927)) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 88255274378863047984037892) (lf 3342703) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844155546) (lf 139653681234026) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881943) (lf 1144046262788145326))) (node (node (node (lf 647215) (lf 141304224751857) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 1105944) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 12080021528) (lf 3959873587) (lf 3959873587)) (lf 58829174300739) (lf 61029808136231)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 116561655005256) (lf 31339772813337) (lf 31339772813337)) (lf 1080978823225868432) (lf 68726792429613)) (node (node (lf 30239321546787) (lf 3449251) (lf 30239321546787) (lf 30239321546787)) (lf 8389107741) (lf 8120901719) (lf 9445818464107209818288))))))
set_option maxRecDepth 524288 in
private def p2465319 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c46f88a71432191c52b859f0bd6349e33288569a2b294c40e811b01e200a40138c830cca345268dc4770995345642b8a19114e237c688c19f024d046e300811a9a1f102c4264ccf828e0f8a484c79900e5046e08d8d0e86871b04531411b8686290c08d89088cfb19f40404c9f8f8a214a485c9ff121524262f98d4e82370d0c5218a53103a047408d80f10002289c688817d020a236c44988c3199e107c6738a3f103a17cc5178a27085e109c0408a470a7a0c4c64f837103fa0e9c51d867d9212229c50c867d10a61f1452f467d8cca19f46b085ea921300ac0148027121224a411784550669344601580291a2a29cc68d8d1119ce349c5374d159aca28ec68a8a5e9acb20746b24d159a2a28fc40e802b0052182c5278c830cca215c50c88a712520cd41fd8a6f10fe1c3c5334d658be634ae1d3883a9a2b0e9440e85f310750d0e5298d1514a6207408e811b01e20d0c2168ccf9a5629ca1a1c81d0be600ac014834314e6344452f8a6f199e28ec6558d27947e0fec22f8d039a8a0cd21a1c343147e0bdc40e802b0052182c5278c830cca340a1a1ca5f145228c4012881d1aca013c51d884f0be6080c69388830c22182c5258a4f0b2e20ec3848a5b094e170c27c83430fea1baa6b2c5f31955358e339885a9ac3167c52b4d5f8ec6210a6aec7971ab7129c3714d3b8f3a34ea609cc131259356618983dc9aaf207c41b4d5599de293a6a9c31308820f726a8c66f10ad353e40f88349a27117c23183fb05c2344c51f4d4d994a269a6a5c02b0052009c09383351a9335044704cbb90e232ec4394d47859e02526a2cd41129d350e33986a90a8b15144294d41941e24aa69fc81d199934f640e88369373283c4dc4d3b8f3e01ca69cca031a6f26c44734d35903a185c6554d33903a320a695cd111a5629ba698c4a70dcd34be1f283dc9a5b1eec3804d2b8c16293c6418d298d0e192c52b4d27903a344443f8a7314ce18443058a4b149e323464184b30cca297c42b87b3143e227c49c89c306a6201c3804d25894616fa691c9351a43286c4a64d15903a34524fec89f13f9347e22982cb07c1347648d88eb940e23aa68dc5f31042219c2f585970c16293a68cc9fd13fe254268bc81d106934562f988349a2732ac51d4d1190f2343e3098a6a9a1b215c2a688549a170f944254d09861a0f72683c08102662304476ca0911d9341630d883a9a070cc4680ccfb125133fe337882b194e215a67ec5cf0a96214a67dc8a71432215a67cc3a7045e28ea67bc40b07b933d61d38cf386260dc2678c3450dd133be016802919d133b640f83a5106d33ae0f886e499d3160c2da4ce7903e0c2c1d2837099cb202c671c929143627aa670c6850a2e191266fc49d0b7d33763d1807299b7167c343863e99b3283c5064cd7994a24a266ac6171075334e30b883899a30e9441d4ccf903a1c3c38a8a67149621f4666c6191069332e6148928999319ac42b4cc78cca17aa662c6890be1330e65b832c998327e44154cbf8a321912499c8a5126532f6343887299771a443e9809499730cc465bc92b113a27ec4154cb5994e20aa659c30b07460dca658c8a3131532be4d88930995b283c4c34cab875220ea654c855194f27e4652ca1b1431328e34385f0841f0c5c18a8022800728bc0018a270102083c461890593ee2412650c3bd1283229c4a04c9f86260ddc5188a29087e10f404a4c9d85f2326e0158029066132662598c8c992f129c27c4c958c3620d2649c99313fe287a648c8c312d327dc4b44c8f8d6a202a33bc58b0cee12fc2e74c8d8b2e18542f64c5998b224aa645c30b103e0e941b94c8991e224564ed8914990f0be41f9832c990b16144054c838b2e185c2f54c8185ee286450f88a7113e24a44a68939065e117c08b835498ff0ab412f4c7d92e2281c4ae4c7b8dce1b9429c879b00e531e637386e50a7212aa637c56118dd31de139876098eb1abc3b6873898e71abc3b68c1f0e7231c650589cd94362732637c2d3012931b640d887d10dd31ae357874298d314cc14d807298cf09b41f14c658a66190a631c533108d0f3e40b83cf0c7d318613183de98bf1114221809498bb1b1440c4c5b8fa221ec4374c59941e27ea62bc0ff01fa306a4e2c9e7138931561968c53839a1ba2628c0c51031313e41084450d2221da626c0cf0661312e1ee81910c7d31260a3863e988f12cc2b24c4581f60d52621c20306a531061ee881110e130fe346868b012930f644e892b065d30ee45389849873103c6134c37881e10340394c358eb61d84153853300e530ce4608c3180be223e44788b4985f22240074c2d8d8e14643af4c2b801e017c4448a07116530a650d8934984f1e543c98072984b145c345863c984710cc42a4c218eee307e1fd8842983b131428984889837081c1048c19801e02044468a091181305e4608080982b033c0664c13913e2842608c47d08f21d62607c5a10b46008a606c1e30695302e1c3882a98131c2c5ae4c0783e21b9a602cb450e162d225fdcbf917f60e1c0f88c03873a2c72600cb990e162e725ffc5f317de16fc2538bfd8bfe183c5c04bfb86f20d1c5fcc38707262cda5fbcbf317eb2f245e9870317c12fce5f98bc30e162f1a5f9c7050e2e2f425f8c5ff174d2fbe5f786090bfe2e4a5f7cb9f0bea2eba5f6c031017a058c0a4808300e5) (ReplayFast.packedGroup 6 0x12c1cd81269ba307341a5834f05ea0c2c1f28acb070610841a9822308b6067c55f4c3b9b562bcc36a889d126e2bac1bc8c3b158e0ea41d28ac315963744567842105fe37641a94dd19b562bcc57586d5113a24dc61d8ac7157e0e9456583a9158620cc1bc88e1039a0c346e88adb01f637e40678de1069937e62f98df7833e04826f0c6cd014a102c6c3871b15dd374657586d5113a24dc6d58af318762b1c1d48de1158530ee418883306f2073435785f3014a02840ec8ac3074e091c5658abf03fa0bdc1ab835301f6107c2168adb15f6185c6e88ad710e6035c3438adf0b0a32142da8c3b13d537d607d8abe9be70bfc1aa4df1814a02841264def874a0c2c1a34ded814a02841d3824c9bd718646f4cad30e0e2b9a6f3c58d1115379617a830b1596378e07d8dbb88420d5236acdbb15861b5438f8af29bbb1d8c4264dd58b0e16246154987861e0c4401146d59b762b0c0ec8ac7141a27b44c381cd0daa37746ea8adb1bc318646f04dd58be62bac6ea8ad70c3637863908ad29bbf049449ac9351436237a6eac6af0b0637542da80cf069537761d28acb0e422b4c30d861915ae2b6c2c18aeb0d5e17cc2da8dd5019e0d341f28dd7159e102c57b8ddb8eda210a6ecc20315cd375e17f880a9bab0bd44054dd390f2211a6ddcdbb15cd374630c861715a6123c56b4dcf908a0f6a0cdc19b01aa0482446ca09111930ce61980809b9b03ec2e94dcb851a0a1c2324dc981f60d5a6e3c2f706a936ee4c38dba9b8b1d0c39d85290a09370e3b68c1e9acf1eec6b34dc1833210ac2314dbf875209326dec0d5065d36ee0e685f3014a028438287070daa09345798ad30752186c30c8ac715ae2b6c55f8ce981ae33a26dcc19f0d5136de1f3845e9b6b0e4c6d9c2f907ce0cb2459c8b300bd36c66d58af29b5f36845794dad95c636ae3828ae69b530e644154da7883e0f6a6d2c5cf0b6a12cc24584f2985f3684569488b911630ba6d1c4b90b9d36863888ae69b3f035c1974ce18b3e33826cec0810f92231c4d289dc9b37109c42c4971940e25c220cc4790a6212c220bc41900da105a6ccc5990c7d365e3568bd29b2b03140874d938a6e14d43714d7f9afe364c590871b1709364e3938719165136465d38d8f8e062ea26c6cd8d165e2c843868b2a9b1b3634393871517a136365c5870f170d362e38a8ae69b13010c02385f11535361e0318065014e1ea44014d7f9afe2f1a6c2ca4d0e2a29826c1c3950096049a6c0cbb30c2e2e8a6bfcb8b0e422cba6becd7b170e1c845954d7b8e0e35e63848b209aef167c31e44e58bd613942f84d758aba15444004d739026170a6b8c49b0dcd35be1c9882a9adb17e4677496f93ce25ba6b5c4331aa135a6531876d14b5359e21688549acb000451b4d6183fa0dca6aac8a7131e173a69ec8450dc934a66528a0a9a2b1f2c6364d138ec61fb267cc8a714323542679c66f197310b442b4a2f8cde3544513cc930b9d24364ff899291cf286c4c748e5903620ea464c80d19d5228e3608818913703940a380cc8fcb00ac01482f7197115160f8811b8d821e143724001800229ac1cf811b0fc9150e2a185448fcb00a4013882b1406228c4738d108687020444d88c880071f94354400181e2000407d8a4300060de408d81190686355a450c3f3077d0d0e1a18391147d19f62b786a8868719f46738c8b03fa0de41cd8a3b14be107c1a18a6f10fe21e45338a731aa21c3450c8a4b114e186c4c28d548687107c1858a31145200941a18a4707da195c527861b00a2292c45088a714323544539887d0e1a299a450c94d08c20b5c383824d03e2296a1a1c41f103e11045398d511432287c453889f130a270c6778a4f0c96186c52b8a4b0b3212e440c86ab0e0e34b41a18a5a8cfb0de422ac81f1075000e00080fb148603c408d80f90006067c6768a3f1a9619f41fd8d4a8007290c0018833033e009c014812711c6227c4a888df114e286440f845519ce0dc451f83131a960f9c5234455883e117c6a88a7310f2110453783ed148d000e0cf80270052049c47288a1121a238c44f89ab11be229c50c8a43103e00ac4958a3f1a960fec1f38a6f148e21fc43c831314ce29cc33788570d52214c20f842f08aa15ac3d98371000633e2495c81f19a10006529800112560de469e492b9256185c52786191496297c3868a6710fe195c537492b86f2224e40e883a8003294c40e811b01e200045138617149e224c20f892b145e29ca495c41f005a00ac0148027033e10b40938a4311c2339c44e8a3f1256261c1988cbd901216d2449c6171126293a517c647197a295a513ca530002345a449c029004e067c09388e3113e254422f86570cfb0f944258a6e8003294c40e80f11a26000430b8833149e107c32b8a6f10f229cc213842d148e33cc521400194a62074078800114e621e45378d291906195c52740019a2605f420f8a53103a03c45178001144e109c216842f148e290c082831319ce0dc446d8377147e0e9c44981fd1476230c33e4d1394a6207408d80f1005a00a40138d130c2e18645278a4b033e049c47188e5113e22844d5896f0cae191c5378a5710fe167c533856f0d52137433284b30be1344e529881d023600a40138d1514e621e443e8a6f14ce067c09388e3113e25446894d1594a6046c0788d15149e20740148027033e)) (q (ReplayFast.packedGroup 6 0x2eba767cb93173e2e6441088350c323a263838b7e9d0f3a242f848bf803e0084743435f8f963b0c6eb8ec10fa61f443d6835f173e2e6c54b8a5115aa2a545278b99103602546f8816d0ec61e7469d883502a2103c0b285f316d60be461f8b950b1622fa61fcc3f1ba318fc32084850a390d7e3e58dd70fa20d7c6e88df09baf1ab43578bce9ba33b1c3ce85990b8a00d47658d3b137b0594321435f8f5a1f2c3e88df11d9e3b1c76087d306be17142e3880f0be626f45e98a61176e20dc30d8d3b161e103c3338b7313e23b445ae49f19bae37446d249bd8be626f441b861b13e21c1c52649f18c3617cc69d840f13e21c1c76449f193e21c1c76b49f193da283c4c887071afa2c141d386671b4a2d4a4dec763156629b45788ab114d62f6c5de80951a7605b40a8840f16f20be445fc80b13e227b44f38a0f13a6264439c873b0cee13f412b88be86bf1eb43e587d11be23b3c76387f30f3a1d8c76087d3091600d469d8151081e3b4c383835f0b82203c41a8ab315e22ac45358bdb177a2de404a82f902da202c4f889e7137a274c36c87390e76076c28084fd117f096c6194369940e22fa1afc03509160c7c2db8ed513e2279c4de86d90e1207341af8b8d095a35f440d8837003e008423e83a71d0d0d7e2db861b09de1264598824d048e0eb41b4821306be378276aced70c363b545bc4ed796d23b5617c880a9da700d418f8bd3103620d441b861b0b6e12b400f802108fa206418e8ed1874e35f2767cec70f3a16042c585c5006a34ec76585c102ca190c7648ecd8e0e2eda765c4790a393b265de861b17053b1e01881691a753b0e76087d30f962f245518a5d17862f145cb881b0d6a37c469d8835081e05942f986170c362dc45d38b8505f212e47618ec50b02162c5da8c3f0c7d3b164058dd10b9d3b0e33286671b322ed2760c87b10fa2f9a75fc031006a171275ec88710dd3aee7088af29d73020408088c513b6237275bc2f906593ad622083769d6721e440d886e9d63206c43e88349d5f1ea47174ead9d422b9a755c31306ed261e51a8a7b130d3aa630d8c96931327fc4c44ea7862620624ddc9ff13753a9630c8ea38e0e2b4a750c70d15dd238e4ff88e29d3f1d5c322496d93fe25b274ec76310053a6e508893906a924fe4ac893e9d331c143888ae315a618547404e978eae0f8a74ac08300c23a4e0648148841f28d453d820e9d230c2c40c4e8f938a2652746c0a7014229ec04384f709f212642684e8b994e214a744c4cb003e00842418e87863a2062742c0a7014a1eb43dd87ff0f0e2baa740c7111d013a0e18688a29d03325c5694d59883e10b42138d589cff162c6d14e7d86d6206264bc0a70142325a73dc9e713c939e623c86e29cef20842f34e75862220626f2c797014e02946f24caf8b2e179a4c5c98b195e0cba739c42710a939c6410886e9cdf1ecc25c8a2710a539b607d83851b4a10b470a83549cd70e44734c3e705f20cba733c70b15dd39961aa8c5706a5230e46180809cc71e5c6fc4e1390f6029c0528e12935f26c44d74e61839a1b9a638cc710e75397e25086e29cbb205c28c8c2d07b2191272dc6c117ed39663aa851c9caf1d8c3fe4e5581e21752729c581103137d66fa83549ca31d8c3724e4f9c562bba6c5cd8b1585393622088709c97239c4d34e49810e020c34d4cd3903a334a723c7b310a538de40e8e369c8b020c53d80bb021d390e50b8933065939063928ac29c7f33644d44e3d85ee0cb271dc41f10e138e6072834c9c6f185c41a4e359c1a2062719c75307c535665678d59159538c63cb8e2f8fc21ff2716c7df0eb138ae3858ae6992332440404e29903a186441d4e27848e2afc0e68e2581ae0cc2711c42d197238861a98e1f943e24e64ff8938938727fc4e14e1d8e262b0a70dc60d073e20aa70cc82b0c1a2afa70bc879106d38564cb89b11279383600e801f0d9537464c88a0f13d9227e05380a1010e29ec0328a351ba1116e43c87030e1220dc5778ac3113e0ea4706845a9c27200c3cb8dac9c231c145714e0f90f220d2706cac71c17035c55f4e0991ce27e26ecc0cb0295369607d85d09327264c197489f814e02943e587870ffd116e55f845b113e206c6d286651c0621f441b887315ce0de420f870915860e9c1d48acb158e03ec17b833119960d526d2c89f103637a430d8ad70b062afc22d85f318762bbc43e883715ce0de43848ac3074e0ea45658ac701f60bdc19885d11327239c494489f9bd2186c56b85f315d62bec337889f13262bbc50cc7b110a5264e6f4861b15ae021c05380a5010a195c57b887f1bb1229e2d38148913f160c05380a11432287c453889f130a264c6d24e07874e0dca702c3e51099380e61d8aee9c030ea441b4dff832e1aa26fec19f0cf937ee2138cc89bf321ec4244ca39042328a6f8c87b108d379643f88029bc31b2c40c4957944a117c452c8a512ad37663f088009ba312c426884f298771c0c573489d8c3637a236ac66f10a5116e2f981cd0daa22744708937129e36ac5798c3b1be22b0c0ec8ac71ba20c341a58347019e0f946ec8adb157e0e6c6fc80f101f6116c5654dd1839a37c456181d9158e2afc5618acf1ba2033c6ec8adb039a17cc1cd8df91bca03c407d834715960f9422dc81f06e2107c0cf839b024e089c22d4dd98be618645698abf033e) (ReplayFast.packedGroup 6 0x222601588889eb31b047ac4f778c363a320cdc3910335361e0528d869a5b1ad46964cf7861a33da3f2c3810fc935be2ff8d6e820700ec08142e3813a0b8a06ec02901b9037e01480de83bb00ac0ee41df8056077a082c03b0209040601d8100841b00f4106420b807a082a260c03f0981130e01f84c2892b00b424a4493805a124a24bc02d092d15c604f8570809b009c02640db8052036a798c2971e61113e40e844e9b2b02947bb435f814e0d7a68dc0471a3515fe0218d948afb029c2be44d1808e1342266c0470999133e02384ce8997011c26544af806a12ba2bdc0a70afd15e6053857885e7029c2bd40e9806203a2076c03101d903ae01880ea85db029417642f1814a0bc20d0c0a505e5028e05181a0809f010402741a38146068a028c04100a131fe13f8c7e98df011c637410f8086043a088c0430221045602181148227010c089421d808a0872255c035095503be01880ee85df0294177421b808a086a10fc045043d08660228218896300d425844ad806a12b20fdc03303f507de01981f683f300cc0fc41f5806607d2765c5311d95106601a841891131ab435b86b9001e077c4448a0711f53de63028da49eef0a541774f75833e0e4422f4f7380e21072647c5170c7927b650789ed191d3dc628b87589edf158c2aa88009edb1fec2ab88029ed71c345bf4f6986fe31127b3cd4d0d51274e4f389d29eaf3d5c4154f6593fa20aa7b1ccb50da93d863a786429ebf0cb4496c9ff1259273e50789ce9ebb2e5c3818b989183206c43848b596fe1c445cc44038cba1f0404088c1141222d420187750ee6017a7adc4a50dd53d663c787590a621b8a7abca0d13f53d566008b9e9ea7062c1ee4f5181a204827a7c7890f1601ca7a6c26b07b50da61b480809e970a6c13b44039086100c200865b00bd0af615f82bd06a53d2621d8f478cea215a7a2c0d508060cba7a1c15f065d22ee02f89a511753d0633c8f3f8b16173a79ec76710853cee3258b9493cb0b5c12649ad93ca279c4d64f3985ee03ec1bf83571c2a175279bcef317392236446800e92c726944b1488f80be223c48e496193ee258279ac0cf065d3cce4048da492bf28244af4f31837607ea797c4b309ed3cb60e181c107b53cae40a86c10d8a3ca613b83da9e4f03ec5834f2599263692506ca0f141a210a791c2c907c53c863b186ea9e3f14cc3d34f1d8f76214a78dc27307b517a640785e89e33131c2f64f1787ca07341964f158c260492789c49b0dc53c460fe824a9e1f131c2f34f0d8d0e21da785c59f10313c2669c81249e0f093c1f14f0587ca210a781c70317393c065ce8eff8e062e5a77ec58b17293bee50f88529df312943714c3587c60f6c0b28c349def1e343ad49098f36242271ac0cb1c693bd6040836912353bce3d98b989de30bfc21983be9a4301bc03687a4990716644258d99131f18f4153816518c601ca227c18d0322320a226c44f011e11321bac385033e369422f8d21131d0db61ba881106d93bbe34188569ddb03ec30185d29bb30c4c40c83db07c210fc6ec4eeb859a09da774c66d0d5215042e74ee780de01c420a4edf83221142769c34b068e05a40754ea587da2dd263ccc79197700d4373435f8a6e15e219bc337154e0d7c543881d10fa38045418d3f0e2a2a4a642c38318bf0bfc607c42106a50cde40e8ed31d4a21f465d881d1da621f469f8ea5066e1f4c76f47f193da202a19bcea5103a3b4c43e80950d22112443787f1066e321443e835f181e20747528d3f106e0eac62f87971dcd303e409881d106e0ea45208b43181e1e5c6c4c1e50dc9321640e8ed31d4a02540c6869110fa320c6c4835f190a20dc1d48e879682191c59e4c5f9bf2200c20882ec866f21f440e8691031a11247528ed318be34fc74385f10996120c40c8ee91bf20cdc41b4ee98f2e20dc1d48d7d9afa3b9e5e18ee5970a1c545944d89903a3b4c752887d0b921a1c2cf887310de36243e9809519c7062431f435f90fa338c1af8aa31dab1e5c423435f903a3b4c752887d19762074769887d1d4a317c1af4d47808a351a671c81d1da621f469f8ea51daa338c761c7d3088621c2671cce31d853b5643e835f86be212a769c68f18b5338e55387071525336e17487d31001321643e8d3f1af930fe01880350b850d7e40e887d1d4a3b4c3e887d3187e0c7c41b883506f2186442382a70f2e10540b28cdb06bd30fe17a82f905ee3b521afc829107e0d7c3e583e5187e2f0c5da8b0d178a035c35a8c8519c60cba61fcc3f1dc7191c5db4ee1853e10523f8c7f1108d3b4e1f28ea510fa207473888710d1e1a4441b88350be6185c30c8ed3074e112c76fc2c50ff620043ce85789da70de418f83ab06a2111c769809505f22a4c5418a9714fe012c0cf80d7024e3b766a4832e9db70be417b8b509db3165c30b85c09d4b3794571887d103a2b9c75288349dab3b4c7618043008a3ad45454ec3812a317c7614ed3951e2d4404a8ecf88923b0e3488872987f1c1c6f8879d0fa61f443e58a4d152634ec0b28c3f1d83191c5c1435f9d821f4c3e88ec306be3b3c6f88ec71da23b4c41a861717521f443e98ec106be3b0c7678df11d8e3b4c76888350c2e3b52769ced115662ebc04a85970b823b4c2e24ed79566025276ac61b0e0e2e02769c0890c2a1a4468d8873031a17c2768c81b1042))) (q (q (ReplayFast.packedGroup 6 0x2d1a805c12f1855324642387870e362d221bec58b05f2405c64882f90b16402c3568bd50d5e0df45ef8a7b071e0f9c6a08847129e1e1c22e82e117c90df635986b103b20be42c58d51143e2874496890d124e173c2e8803f1aca212c1f283331d6e0efc055837d072a04b444688d90201324617c858b1922402a804c8cf116d3246804858b132217442e789a9207205f450e86b10d5a1c845eb803f086a214c2a58c91098540e604f809b0d5140de5d3866717692b7e56f801b002e00644b9503596361c7c5a5503393f235ba818c71f165540be1708a1aa037406c5cb502d892a003c4b2502b8c8e2e92814c6ad1689409e17c87f0a04b206c439502396d6191c5b750219ff204c280fc89111dd0a4e3b88292a03b191c5a0501b8c8e2ed280cc8db1185405e59a90130fe240563568b2aa02728747da50118c162c22807cfa9201b1fc450e500b901624cc53d50099a8229ea803cb31200b2f243848bd2a0071c7c59250019682199c59f4fff972a199c5c94ffd8d5a2eda680c4271a0229ea7fdcb1f0e3e2dc27fcc8ed182d3fde2c585d09feb0e741c98b1a9fe720ac4fc8ca51f6929ee1f38a7a9fdf3fbc7f8c66b0cde2e927f7cbb30cce2f027f6c2ff06a53fae132875c9fd3192c5de4fe78d1e1a4400d4fe58aaa157c27b4fe39f8a120c2f64fe184e630d27efc82b17e21c7c2ff8b248adb15b42b58c329fbb13ac3fe4c0381f617521c5cc03071a0e2c57e4fdb96be1db45ad4fd98c1e2c827ebc18b02953f563258bc09fa724240398fd189521ba27e7c2731e9e1d6a7e6cf4f0eb13f2e049855b1f931d8451a82749f8f157c2ad84889f8b011c02185ec9f872c4c7e0cb0f1f7f1c345824fbd831e04527ddc55f09a13ee63258bb89f573ed47d54fb7965a2c440cf839b08bd3ed621388569f672f7c3b68bcc9f633ea45b08a1916bd3ebe3d787389f5b062c0a44fab99722d427c6cf8d17b21db45e34cbb806632ea7d4c43310ad3e9e5b98b5d05fe10cc1de4fa5811e1f7a7d1c5630fbe3e86047869a9f3f00cc018834a9f3b1b2434bc30f10311a4e34b80910d253e6e04680890d353e662cd86c710313e5e0c781109f2b3e54307861316093e5658a861117192a9e5598aa69f270c3c40c81bf068d3e461a4834f061e07da7c7cf8f163a0e1457e4f8f87360e0c5804f8d8ece1ddc5e24f8b8b321b0425085190b8a1d6451a86430f1e2fb27c4c61316193e1e3258bb49f0b2c2c07d8b589f0700840e3851b0ec13e0636386c9004536566ca8a069eff0c442ce88189e63042c1b84d9590860fcc55dc64b16812ade14a875a956717fc3098b08955f17fc4fa4aab8c9625ca547c479093a2a3a543c01d06222a1a553cbaf0c022c52551cb3f0bfe2d2a54fc3f30eee2a2c609884295370c74021804506d92a5e0198031069d2a4e2e58356951f1d6451a87aa945306ec5144a8b83b2321a543c0e515070d2c1a482a303ed29fe2cc85190a2212b42df4a7b85f20e3c0ec832c94f310841c1845c94e31b042cc84a114b314642444a358eb20a6c3b04a2d833e0e6c2324a29852e07d250dc2ff08420e0c1018353141f348c22e4a0998221b04254851b0eb1281e3258b6e88b7206c22d402394d2008a4faca5513e927ce52889f293df29144f749eb94e227aa4f3ca6d13cd276e53a89da936b29944da49b1949a26c24d2ca411349266e51c899a932f29844cb498394ba260a4c0ca3d130125e6524897892e729644b94095946a02524adca3512b525665198958808300bc0204037945600da4a5c025129527fe0198f3093ef0b046ca404f805e013a028c02f00a1013604c80390099025651680948037006c04a40198032025200bc0170129008e557802293eb2a6c01149f3952e008a4f7ca8b004527ae55b802293cf2acc01149db9576008a4dacaab004526c65498022934b2a1c011499b94fe008a4cbcaa70045260e551802293032a0c0114979951e008a4b9ca9f0045256e53d802292b329e4011408b8116008a044c0890045011e0238022808b011401140418082008a01bc0370045252e5148022811b023401140438086008a02fc94b00bd003e4a5800e9163252c45848d592962352040c9a50101225e4d28896915f269445748d3934a234a45cc9db117122664ed8898912b276c44a492193b62482479c9f711e5231e4fb88c6912327dc44848fd93ee23f246dc9f711b5233e4fb88ce915b27dc4564947941225ca488ca091221233650488cc8b2b281c2ca490f940e243a480ca071201235e50388d691ef27fc47b47f1941e1fc20dbca0f036d250e507899a924f283c4a148f5943623d2462ca1b118924964ac894691d32564474454f9362153a23ac9b108e9060e4d88182923326c44cb429393ce0a4a405c9f5101523e64f9880a91ef27bc40548f593d6202a35fc9b50d7d16564c0859491e7260c2ca454f92f2153a23ac95b08e90c264938308918f2494184429392320a4a0dbc8f9036d231647b81b6830723d40c148bd91e6060a040c8c7010122e6462808080bf22f402f48b7916e017a44cc8b900bd003e44c800e912f225c0074895912a003a448c891001d3df63858a690e262cbc0f887111716129c37388130d862abc36280231ef703942e24c778d9231da640c37f1901315e01d8c56983700f460d4e35819238d25ffc82917fd) (ReplayFast.packedGroup 6 0x2ef47fe8bb5214a305c1b4895f1616428c06b83950c160be435086590caa22cc1f781d5066a24a449888f5196234dc2da8d8308de1252851c66b05f2428a852c43510aa1f0c6a78bb8a1472b7454e8a570d3a1a842d786590caa37548518b0a9bab073c0ea8dd49ffb42943358b0b03b20be41ca80d7066224a47fe88f4a14b19ac17c90a4a153332c53d50a78e062eea852c69d0d4216bc58581d9214720741ca8331126234dc6c18ccd170542862c38589111541fe51288a5143e24b483f509f964e191c591509b884e0f9c42b8a25114a3dd457e50678cca03c4699503b8b262242802d067052640145948e37207540168338293213638dc802509d95ca2a94619509b8e3e42563898bc2a0eb28b458c5067a0ea419c84a866b164e42665de90978e262eda84ad067211d424e35d90918b221fc283ad06720ea423e5f4908d966a422e3898bd6a1130f9c1975087839a36d283ad06720ea0a4a842cb3317ce420e3898bd4a0eb41d4840cb1b20f32d2c3898b44a0eb41d47da8a1f144a24b44fe88a520f22cc483fc42707ce0e3c22e82291d6d41f638a8b8ca0f3165c83b85f320f241ee25385bea0f31c4c7ec50779fea20aa83ac42710ae287c512892d114a0f9c5e98b2b072636d4839c22908b941c60e686eaa0df1b9c37182a503e941b66c98578a0d70fbc834c1d50659419e71b82929f6f0b8451646ef97b215bc5c4429385261bbc7db90659742191c5df5063872e20aa6aacd5513f13ede7db9057974641363238bc09f6f3fbc7db8b93174a2cfc2c282f91a9e415c5d54fb79d0e353c7f78fb705f22e545dc858320993ede17c8d4f1fde162c830904b084e0f9c6a890451f6d41863238b98a0bf17d42fe8b7e9923324c42946ef85261bbc6488b4d17622fac82ec42707ce2c5c82ccd511eea41164528a2499233fbc6488b3517662f045a790450be617f482e8b90a08b0be42c583e7071e2f5c6a78bdf0d6a3b1447a84b912522e44197861b094e033c41a880f0b85353e3c6884699233fbc6a78b1b16822cfc648858b084e354450f8a251272243445285cf0ba2411440f8b45166e080c17f838306a541165628a85147e20d441b861b06f22bfc59d819f01f212dc231845f0c9a192414482d91865353e17c8fef208a17cc82c8b251f6a287c512892d1272229421383e7071e117475b82231a9d41662f985fd0c0241645c1905d894e20d440785bea0b30be42d4858b084e0f9c6a88a1f143a2894496893911ee249c45283bd077e06d4095812f20b220f41bc845d065e0ab413f80dd11a2245435a8260a0b70b841c7845ca0b30f9c17c883d106a0de440f845d1d6e2cac5ae822306a541167f790451f6a2894452842707ce3dd45844d4f86a6353c5ab5057a0962ea2822c2f90b5241145938427071e0f9c6a89055943e2874512892d124e2294829c32f077e3dd422f8153015a05bc828c13301ba233c477504f88660d52826d04b176d411617c85a90b16411451d8a81084e0f9c6a88a1f143a2894496890d11ee249c45285cf0ba20ef41df8f7508e606d4096812b025e222c44a88cb11ba0374080837b065d412e35a87bb0fe2412650e8852a08b162c17c85a9084e0e3c1f38d51143e2874512892d121a23dc49388a51d6e0cbc2e785d1077e3dd401581cf015600fc239812b06f940d66d28b609547129c3c686e28ddf0a4c7f786ef169a2f9c5d88b33206a2faa377c6ef169e2d2c5518b3f1fea109c67f46ef8d9a3fbc17c86ef17d229cc55c8b3517662f041cb85ff0b1620ac4fd89f91a821fc447386ab0b9e174423983e71b6a0cbc0e681cf0156225c8098bdf0d7e1e3425c86e9094e2e42809c6b517ad1bbe3778baf164a1c4c5d446ef9fde41144029013166217fc7da8a1f121a173c3778b2aa0273fbc8228fb5143e27f480990491779404e50f89fd202641261cb85ff1055404e51288a52026249c6a082f90b5229ac5588427071e0f9c7ba832f077e0ef475b845d025604bc0d481d505b20374465890f11161aec13050478b361284244504585f241145988b270bfe162c76287f1143a214c3798b2aa08b0be480987f10b162ef481ac5ff072e3fca149cfef05262d0c5e68fb5144a229421383e71eea2c32801cbc50d6a2f0a680cbc50f762f0a149c2931a02400c5d74d019a0240d2821c437086a30ca81dcb310e0a2caa80bc81506e13f7e3dd8bd29a033fbc6808be9166a29ec62c8d6e9a0334045988ff51fbe40562138cf999f227e2149cfef05262ecc5928d01167d0a4e1498bc1164e34045a0437d81ba2254468429385260df4648c60115fd0df62c582f90c02405c6808b188527162c1be841f05262d345f582f91aa2287c47b86ad17a90a4e20f858b202a2d3c58d8d512076287c510890d11ee173c1828307147e2a141498891158a193432488b703ae3242149c4bd1689075e0eb83e905ba095c1495015883e162c17c90150fe2287442b9041966a40fe3848bd6a02b405435786b30d620be420f8d0114e62ae453d838f07ce24a46a08941129e0efc1de845d025e0b6416e8891122609821bec58b06fa2d3c58d8a3f150a2b145a6903b084e354450f8a23144a243447b89af114a174417a82ff01e22cdc40f837106f22bfc07c819f0d523ba422f846307d20b641b4852b02c222ca81ec7bb168940ee3578c919922)) (q (ReplayFast.packedGroup 6 0x34468351318ce619d417c83f31086196c6508c311176305c4eb913110aa287c50e892d124e44341df513185f20fcc3e182b90f720ef43c08945125a2a2a650c2f91941402680480dc9ffb3ff45cf512f85f20fcc4fd89f91a82249c652865d077e215c32d867522193d465408a3b158210d421b82f907e62bf4309882b13f627e45018cd91a82249c6528d370cba210c75b832f0cb60a3c0688f511862226445988bb10a6305c478890f13ae100c3db81330f020f0c0e98260a25b02ac2c785d09fbf3f7c5ed512b8ad21aa2894c0cf1db1449e30b8b08a24b1ccc13051238052009c0008122a1e714442bc4f51886a10cc21b82f90ce619bc35088b9182e352c47888dd18620a141e1813321e63d42890c613161d447e25386eaa23b17cc5cf8bc90b32170c2538f94a2372e7c88cc5990b81445e17c83f315e22b5438f859915c2445c2f9860f20f62b4288bc82b13f6350419780cf0b8a129c3948ad0a22b24c469b8122a2273adc83581cf185544462c780b30ba1443e25085bea21b0be4835832f113202b4885c8f10265442679a85c0a14732dc8515107872a2c62882c6570525440e47588b2994341ac1428ca11251440639b8260a1ff0be485e832f01a604ca67ec68119f942d62a585ce944f1a045138c9e97db0e5458a429385262fb45a78b4d1636109c85a90fba1f62d0a87ec6af168d43ee3848b44a16b42d41cd8afea16b212c1f290b510ae2894452845d05c23b545a450b5958e2904332866f216a2cfa87ccb490f662d1287bc715168936ce33790c697db0be45f68db316662fac58b8395084e43a287ac5870b122232879c0b3020943c60e08274a1df22440bb88ef026543b649b8a1d06aa215c663c0f1198d07560ea8db49b672fb46d98292a1d71e34871c6c10dc936ce6d98b35071e0be48718b1921d30f9c86850e78b062eca871d0e30c162c62872c42116cd438e59a908b17d22be455c8a7305f2438c5d985831632035c1f38423084a067c19789291262350447389af129e3ba451686590caa0da416e88b2a1c70be41f38b1901ae067c19789311a6e360c69f8b90a1c30c5418b89daa1bf1ca45c850dd87322bf286dc3bf21b304a431f46bf857230ca0eac609105627e465288570ce619d442a89fb1a8242f44938cad03aa073c0ec802b05f219548558dd51176305c3f887c30f8e0ae435f846f077a0cac2da50d5a156305a865c9fd128940661aa82bd2032040a862c609105541ce47788f11122245486982609b67432c1c78db29ff31c6c5e84db3a1963fe483990c510a236cc4a8884b07ca1a8422f50c5a19641cc6d98a1f1f6941ce83981d907663ed4332866f21aa431442350d580c2018c20a884aa18b4354862878d0f2e263c2cf8bad0f622eaa862d0d5216a2e9a644c13319120982839d073086e431286aca5d0f1a1e5c53287b114d141ce31290d49ff33fe47398a1f1b6724b46d94ff99ce6432c86c86730cea109c50f892d217a07643129073144a22941f3845f08ba026c1708ff915421e5c556507390920f9451288a520e543664298a25114a436421b90c2a1b31894865885321ab287c50e8927144a229486a50d78c3213e286ac92d217a0be464d842707ce3dd422e8eb7065e0efc1de82d905ba073c069813311de23c448a826121a629f444850d38b0e1aec47b50d181ae3dd4867cd45065d433636482690eb5432e5618a3d2136199433790b5164943261c88afca18f160c2e850c5944a2294861c3e70332117a860c0fb15f942fe2c188f6a17b0be41f8900581b20cba7fcca25114a28744938a1f125a0be421383e7077e0ef4197845d015a04cc1568ff897db0a4c8028bed210942ee00d8017008914a639d85290e8542e6476891104c20f0c85bc0ad026542c636087910dd141763dd8bd482a727ec5028d41124e22940a94bed87662fb453a8afb166a2e8c5f485991096211c4c782a70e3e2f343c690b108292fb65f68b9f19073ff4591415385f2109c1f3815297db41741c7905d1096211c15385991d7e0ecc85b8fb50cca320c6cc863d00ca021c5798bed0e3e1714571878d1d9542de3129052a0bb212c1f2859905f22cc482e8a1f1fea415282ec5991d7e2b0c4c786651f69415649689fd065e20ac06785f30b814016149900517d62e8471b905d1761414e51288a5143a249c50f892d05f2109c1f39052a00b0ecc8028afb137a2e8a802d00515ae294459190550cca19bc5c990b58b3e263a683c2b91a0d054e19783bf08ba3dd422f80ad02a60b6406e88cf1185263e4258847131e18fa82ac2f90c4a109c1f3838f20aa215a828c0ad20a142ce38d8b9ca00b0ecc80289bd9096211c15385991d7e320c4de878d0f4201cc858c16502d2190c2e290af8ab63b2a802c84b108e0a9c1d9806108293a1e4af83be937b212c42382a70b323afc64189bd02d201cc6318643017a3eb24dec2a70b323afc2e085c50c3614e4256807308f226f2149d00505263a1a856c19f15fd42961018e229fe71f0c42a495f924a2892149d00520ae4014149909f12be0e5c7f9866b0cea19cc5ca8a57153a2b745df871f0c122ed441589fb13f2350465290a5182e428c855c6590caa30c2851c39720d70be48354ff3a13e0e5c85186091fe5428e84f8ffd8e262e624afd06520fe3ed433586750ce62e5452b8a9d15ba) (q (ReplayFast.packedGroup 6 0xe643048da901ae27ec6a09088a2931c2c59551478f1a1ba28a2c70b173136f617c83f11b7944fe1ca913d884e44de17c90e8a147238c4d54293849e1d6a100c3972145001e14980071576001c1498b4f158a2a1451f8b1b0c4a44dc89e8a1f143a289449c8cd9124e273c32d865d227e2cdc17f8433228630c445988eb121e2bfc1c483551fda03dc07986d103fe08041df83c51116305c42082610d761f0427f8738a2870fd44218285077944fe452881f15fe44fc41b5141886e10d460b513f86f244ea89ec00705262d3c32b8b3d226e3ed43378e37167d413e17f904ea277109c82a51398c2620aa89bc007210144c6071816aa25f0ef41e083070265441659d90df8e222d1285bc52f0af141561f6903f833e117a6cacac7002e006c00c89a4800f0a4c0038fd5000e0a4c76e838f000e0a4c6ca8edd8c962c9a6cac0070526109c32e864b14ae2a7456e9097177a36544948933194a285c89888569b2b192c56e8a9d14ae197424b85a905f20fcc1d98eb720d6073c585913310ae287c50e8cd9124e365400283bf077a14b42c088bb221a23dc48b807b224911b661888b712c211b2669c82b1517184c58544dd90261b9224bc64b08eb195c5ca41979a52215a003c007166a441c88280071746166459a8af914e6189417c829307e611d432e84dd17d2125c49489311266250469b8a17077e0ef442182850cb6226447886d1163240fc2f9861b1722012c0928123032e42da368c177016604ca24bc4dd17d20be41f9849689bb2e8c38f8bcd1dba0fcc17c832f019e41ac5d1871f179a197457c8a730cb641542e085c5116e25142f984a7119e0efc4158b91221a02b4501817702de037469b804b024911d688280071746166459a82f905260fcc6698be908ea28444968497865e2a2c5e680cf1746125c30d90de892f13742e1447597462cd42cc8cd317d218941f9865d1086196c3b18475125e24a4498896f11ce34dc24b87750efe2f7c5e686c10dc6137625390de892f2e8c57c8ab914e630c445b8961163240fc2f98d810c362e44025912f084611b688b8c17096e13742e786d108da125a897c17d02e6049226ec569096e137288bc1810cda305a81fd03f21bf2e4438a8bd6a07f41ec4b6d03f179911d657c8ab914e60be475b906b065e073c45d80cf122e3b642e085c5176617cc30d848b16322e44068804b2226163425a847521be0f0c4a2896d121a137434f85cea1bf05e48864475856e0984892873508ea23e2669c71f179a2e8c6698edd9266281441585f30c1e41ec5c84cd387e62e8c38f8bcd05f20cbc06785c5094e437a650c8ed026524564968944800f441431282f905260fcc213800716462b0451d891506f2328442b8a1f143a24b44868cd9124e197442183bf077a196c14288b71132233c47e88f119a62cc457e837f163a207c41c85f30c2e186c5928b21222204cc0bb85d509722caa669c39919a5352e00c898099a70a146a580dd066606a46694d4b801202b41998cd38da6077a650c3790cde2c9486e8cd31661245651d8ac105f20fcc32e891510ae287c50e892d19b2249c75b832f077e0ef414081a9015a196c45b88bb113223f448b88f103be04cc6ed807b04c1245632e8a8115820be41f986750ce624545088a0b125a2504652832f077e0ef442a80ad1a0d24563378b250ce619d432e8a8114762b041f988430cb61a7435f882b1c6e2cc235fc2f913f627e46a08927194a3adc1de8855051e1afa003c38f000d23ce05680dc80fb00644f34007a26e166431282f907e6197478a80051422282c4968941194a326c75b906b065e0efc1de8d5110aa215c0e780ad057219d409988ef11e2233c48a80dd04c21eec39b88f711e6001c5729132800b197417c83f31086196c650800510ae287c50e8a2311c624b449389af19363adc19783bf077a073c06780ad0b8217cc81c8c31116e22ec886897d119e245c03d807d02ee05bc06e82610ece44ea002c6a10d3a19bc33282f907e6352c002809915b23b646998abd019e03c476e8124800b1a8434e867507e6210c650865b0cba0be48988899000a00ec01c88f1026629f41df812511c6251278ac62505f20fcc78a91171422282c49689fd1282329464d8eb720d60cbc1df83bd1aa2215442b81cf015a0ae433a813311de23c4467891501ba098439b88f711e6001c8998af1223b184c6d451178c4a0be41f988430cb6328488b911d10ae287c50e8a2311c624b449c8927135e326c75b832f077e0ef461888b71176073c056910d12fa233c48b807b00fa05dc0b780dd04c20d543b38b630c2644ea88ed12f0d3a29ac3f2c7e514853c5631282f907e60d4488e8a111416238c4968941194a326c75b906b065e0efc1de8d5110aa215c0e780ad057219d409988ef11e2233c46d891501ba0414130873711ee23cc00391330136026478a8af0a23b189417c83f31086196c65091172272215c50f8a1d1446238c4968927135e326c75b832f15160efc1de8c31116622640e780cf015a44344be890f11a201ec03e817702de037413087672276184c88e513b8d5204940258570a2730fcc34e86a1225e352e6a58a36a25f1a74897913110562ac289bc38f152a2b545278625160e19748999135a0a6215a899c6730cea0be41f991311422282c4968941194a0cbc1df83bd10aa) (ReplayFast.packedGroup 6 0xcbc0678d73172220fc44187e320d646563088b18a0d72cd48458be9190e07341f982f9065e033c6b98b910b5241ac3668af9157229cc8c98d8116323d14068865b1176444c4eb858d096a173c76289910d7633643c08842a327033c899d1191fa935ce30d84a71ae61b9a26ec005000e2fac26e9132a32330c488b517da2fa2e8a26ecb3510fe2f9426e871b1799404e45688b689bb2cd443f8be505c20f9c80984dd17462cd41f382f922fb463458c5075833e037226ecb3510fe2f9417083e709ba404e6a0894f20e9137659a887f17ca0e3c1f382f9065e3adc06781cd202613748be501387ce0be459a838f065e033c43f8be505c21e345ef917d0b02404c4a69074a2fb171489ac4a70e4e2e42809c2f9202544ce002908ea24b12d48c450c9894e41ca84dc0cf0b8941ce2cb86150b7d404e80988f4a0a702ac0814c4d839a3132828c1b522493956496832e82a739541b84005800a054c591842722f9054e002907302a6109c3258b2720a2215c6a88665213541462d490c920a500168398005084e195c5838657072a192c89a839520a219743258a4f152a44ca8c6c3951b3d4596609832ea0a3195c56a4f378cae3cda002d07307e6054c17c85a922ca19ac33a8427231e46341c7865d000a2844505892d12820cbc82883bea31b19ac2d48395231a00128c7c5970b323fba8c6c395142e229482a51658b52109c325916510ad462e25385c2a31316342e7518799b243b28c2c6171125460e04f856ca2ff207c5ae509d8bfa2e1a84bca5f213941ce8398427212e2c8c8becafd226f0e4489b509782a641cc84b86650cd619bc593909b97da2c9284bd09b20e7054c003909720e62e84213838f226e2c5a8bac5830b9d42e65e5870317a941ce17c887f20e644f421383e7071e0b8422e8951129e25344968927194a0cbc75b906b077e215c42a8d0d02aa073c0bd866b0f721ec454e8add2172305a89ecb9d21ff191c5dd50738c4a44f48ba8a1f143a289449388a5230224b417c8b9d155a299c21383e7071e430c22e832f1d6e0efc1de906b05b202b40e7907321fd45d631282f916263ed433a842707ce0e3c170885508ba1ee43d88951129e24b4493906b065e3adc1df83bd015a05540e78c88a27b0e5489e9179072a109c42a87b3226e2e6289ed13d1739425e17c85a9212e45d455a8a6f177e19ac21383e7071e215c50f8a1d144a24b449388a51d6e0cbc83583bd077e45b422e81cf025604bc16c917ca2f70e546de906b186145d62d48153000e21fc8ba917b143e2874512892d114a45fc8c0c42720b70f9c82d517f924e0be45dd8aad14ce109c1f3838f08be11741978eb7077e0ef4835819d05b202b40e7917d81ba232c487888b212609828bdd175084e215c3358b0aa2eb001c0a9917522f32894452916ca2ef154c1795175872a21fc21382f910ae2154686866b0cea2a7456e8bbb07ce45b48a987b912a222e449688f11b7a0cbc0688132a12f109c0a986250b52425c8b2859910ae354433291271b32456e7a185c0a1bb3d0c76c50978c4a16a48b2915310ae04a47fec6651b313b7630d907a97db3b647a18d988d7f456c31e41538d7e2cc40a98bed1db93f662538f518f0a1b8a76ecedd1e2b195c5cf4edd96623c547f446bf8d7e0e5c86e46bf82a60fcc32b86bf143e287449689fd19b2321c4158843039a1b4c3b18edd16463f6488f8b289dbb054c32b8ffd02a6192c84b46bf82a645d476e8a8114762b043128f5110ae343433a86bf223a2bf235fc65d07e627ec66c88430cb61afa8bac1530cae3ff40a98fb50cd6425e84b8f158cba16a42138f14a2e728a43af51698da20efa83fc5a7062e20620a9c15322d241fc5985171921e09828b7cbdb0d5e2f228b6c42722d70f9c7ba516982a6287c4fe911d22cf2bf43898b0ea2cb0e3c8295163862a4586364881882a7054c7da515f928618da8aecf430c85456e0c586428a5714ac3545159842e0dba8abc71317a13d0e0b180bd01d107567a1882a82a70754332866b02a62ef46cc8129084e454c58a515582c617128a9c2f907ce3dd41df9063924e253a683c7131665054e68383990c2620ac4fd89270cd619940ea82f902a62c9c6cc8129084e44fa0a9cd070732184c41589fb0ce619d433581d50b52109c8318a9d15ba054a8a8cbbb0f662eda831c9270cca0be46cc8129227d341e0ea8d0720c6420e8418b32a0c717cc335906315f9450637a8352a0c719941cb8713084e2edc17c83b320c636644948129128244fe1f383bea0c7166475f85bf0b82366431e80cf02c602f40a484790a620cbc048808307ca1474613884c9a0f075457e8abd14fa0e5c83186730cea16a40a943ef85f20fba100c2f9065e0efc1de80d302f6341a0eac20103aa3ed2779cef310a53d0e50189af207107563358a9d15ba2c9c5ca8bbd084e0752100c2011f690fc63c6884c87df0fc47a1420185f2199433a86730cde1a741008ac114762a045988b23164a167c31f812915fa0e646d480d713f63504493832f07de42ac8a08855078a0efc14182b921a9080634e86730cea08041ca913f15aa2a545cf815320c5453e2968c3084032c1c58a8abd0401453623f85590995080634e8673072e080483189fb1a823274855914d14fa07528a6ca7d228107561cb860920c627ec6a081d4a297))))) (q (q (q (ReplayFast.packedGroup 6 0x482c00a801300220ea44c092091b0b18646c2522f85c2286c5305209a4164824528881519762974408883522ee290400a801300220ea44c0922f10fe484a917c0150026004438d8022a45b1ac4359888aa44b01a401780330492093416182eea2ef00540098011244a27ac916887f0046482c40a8cbb14ba1c644d8861922ed48b60088013002a48944f5920b2412294440882f5102a32ec41a883714ba18641bc8a4d1336361451e83a7148a1c64534833714ea10b468590d0a45715fc04884caa453487c01152278e122602912d20b2412485253cc2e114f1488e4cb92218e1a008a90fc703132d264e2c185fb01ae264c6d2521d8bf639b290dc7870eb145de01a802f00d613d48bb84f8a4331c0c0115217902220da90ac65714a1482e40b8ebf14a2004400980152416484e32b89ea892312442468c2aa42323d4505520ba41629d452a88171d7e29442fa9211148a160c33782f51cda28e2908d20b14ea205c75f8a51002a004c008830b062626945248427226e28e2907c55b0c85482e034806710f2212c905830b06261052905ca55102e3afc52885f50b0600540098011148a483c4cd80fb033e36949058998a41f21e44258811102e005400980110cca199c759887312e60f1c169920d8c7e0624225520b870a0bd400a8013002223a449f812106aa035c2108a41061a25e2904c8170c2e30fa903c4cb0be148163c8878f00e5480e037806d0f5147e61f2834ca3bf12042a984d0986f12f425f8c18931710442098072823f047c58c44578e2a2e4208fc11f23be2f5c40f8b67103a2ecc417837901f6122c17b8c3723f22e8c2c185fb01ae262c2da8985131a30a4474835508ae04828fccbcd0d5a2bec53a91ff1782162c90191f916f9480e2109201a3da0d528ffc9bd23f3212c423840d081e14e40394c3781f6122c17b8afb14ea47e45d18d4f094e12a45ef8b910d6a12e430191fd0b162f044de8c37109547f62e991fb8fe226428fcc2f71a16262a8fbc0e30b8147d63878b3488db160c2fd846ca21304fc321411f97d6477c245881f16ce2f5c40e8bb31062203c1bc811f17220fec25c82f715f22ae45398b1901f6180c4c58ba3221224dc4c8835723820d542e984b51806081c2c7888d222d44261fd8d41221147c638a8b34823f20745d991df023e2f342538ba317d6122c40f8b6705ee0de41fd898b163147663c287f89317160c2fd80d7131616d208fcbeb103e2d9c17b8bd7103a2ecc418880f06f22be455c8b1907f603ec8f8832f125230a447383570e0e1bdc5c8811f115247bc8ec411fa0820884269804d023d47ce23b84d0823f207c5b38379103a2ecc58c80fb05ee0fec19789311a6e047a8f8c0cf01ae17045d151ef8c0219b460151ed8fe224da08fc19f023d47a63848b34a3bf477c8f451e58e062f928efcbd7103e2d9c40e8bb3105e20c4407837905ee2c6407d91df23da238449b83550b7e2e8c2fd91e50242115c19751ed9632477c6a08d0b065d30f61aa8c3d126d47a640788311632477c40e8bb3103e2d9c07d8bd706f22fac8f491e50b7e2e8a8f5c81107ba0f8c14c841ca3d3207c5b382f706f2479e1fd832ea3cb17ec2c189291262239c69b85d3024612cc25c804909ea2e428f1c3dd05320f8a8f0c70317ad477e06780d70b862e8a8eec3ed205d0ad615a81ad04bd476e68483e105963d2a74dc42d05ee3a6c60f51d986aa47042158368a3af201c19651d588820f6a8e9c525092547460f887910f1e0d1c1a5816900e5473e35982fb11ed47362248110a39710043bf8842a3931acc17d87f0a38f0e941b751c3807e30c48e151c5830e043a8e1c5490302305a8e0c35505760d5a25ac58d096a174a8dfc0d105fa0cba7e4c8151f9146f62519072a377006400d8042a37300c401a85c6a36f17b42af8d1aa36b19e45d351b38f2e2ed28d8d1ab077946be30680d71b52316419751ad8bf2431a8d5c1a9050209828d4c1ab03bd38262fc85830ba2382441551a7839a39428bdc0bb01d144564a28a1f22f5009e01480271aca326c88a8a36a34b04948d1c8e9133145ee1de873110a916c62c180d30b6245ea492c925142d4686097812b01b9367e1c88d9ea33f0a9c20a4cdd8f423372779cca51de5467601f803b0ba5466e02f897ea1f7411442b50f78b2e41ea4b7ca7b176911b606b85b4800f11b4003896f163643ec87b8b3aa3330e6c89d50fb8c962d0432b8b3d0b323b7487d5197a32a197432d88b2a2b30c548ac519587ea464e3bd8842a2fb0a3c421400788da001c5a6896f10fe454e8a98b48a2f704042e8515396361c3c5a251338736422e0cf8462a103080c7f6506b88f214c4256496f88da42024b6cf430b891376213903e88db001c00284dd166a441c236492f8e1a2f5a236cb3512da2cd48458be907e641ac4978929126224cc6a0896f11ce34dc50b894f0cba210c7ea86571746166476e8b91232a11b458c510d8d8a07a4372446d8cae2e8c7ea85991dba2e4432d83f3166a2be455c8a73009644346c09055145a108c21282dd08d9443632b8ba31faa166476e8b912266033c0cf8d82a0d72cd41f982f922fa41ac59a908b17d20fcc17c85a915f22ae453991931b022c6433386710cda3d1432d917b221a305c2119152a3270fcc17c9193065d41ae59a908b17d2321c0e683f305f2) (ReplayFast.packedGroup 6 0x274c6528e730e76215421d8978812b00940178a6d103e01a401a80331b0a29a443e88370dce0e9c157844708920bb404a8a971ede31b26c2c7e300d500c60128a49006200cc1d2834a80d701a401a806b00661bac37386c10f4d0aee66c894e805f00540098011005e369a157c80d004a2924009887110e62a5c3e9818f04320dda017c0130022005415789a5072600bc2f9899b0c1a181494542af804a2924018803307460d2a017c0150022004c5248031006600bc1f2834d134a0fec4f592390f2e4942017c03500663c8401741af85760aba0d3c1af034e0cb2157c2af08b900be00a8011002600bc91c4a458d82451a017c0150026004492887971eae27aa012c015002600446c289e7148a00bc2f98f9f105628144528025253d290618185890fe100960128a41149200c401991f8985702ac6154a45802a004c0088a45004a4a7452047e98fd211926c2c0251482291400a80130022361494ec4212539361600a8013002200945208a49006200cc1a583a9130200bc9508d8513e94a8600a80110026265c522802514822924018803306960ea44c082031f3e266c07d8359127225441a683e5207d4a764bc929d25014a7e22f819f147100be0088013002a00945208a45005e0bfc4bc929d13d646e490a529d949200c4019929b88160d32017c025148229145248031002a004c0088033005e10844bc834d08164a02017cf9f005d485e2fd8da49f3f00945208a4906f23e7a017c02514822924018801500260044019802f127225441a683e5207e266a017ca45002a004c0088355005e25444fe921713ce28e452280150026004407d8e1b25174a2c4fa5217948a0d4c0129217148100be5228353004a2904524803100660d341f2802ea42f2924018801500260044019834b0752485a012c025147141a61fb9068a533110c1ed428787ee0cb4143845ca52f17fc1fc819d1a3100be017845ca52b1f2c4435293804649369268996a5230fdc197528f84e20f8a946c8fd03bd4a2e61f89f2a50f0b4c229528384e2110c1f1526187f610b417b837b143e28944968939114a0cb41a9822323870fec22e500584ee0f827bcc2f706f610ac07f83549d7f0fdc0e8832c947b0fe4802402f85ae07f40178033044a091c51e4d199056346422f4db786f610846db4e5985ae091a528c7b110a928ce4cb8a2b8e16008a2b6ce151b49009600a8013002215b44f38a45063e0eb417b837b005e00cc309819f1b5227e45028c29114a00941a9846303fa0b5c93040258022004c00a8a45084225e42168a75085610a420f856d13ce184c6d489f911ce0bdc1bd8a49146628ac012806b1d7e29448e191af0c8e195432c89f507ca0fdc4b98c3110421a1c1ed859f182e18f443b853d1cb13afe00a8013002249b475f89730b02165c52a86671ef115b60088013002a15b4940c9eb19770054009801119753f5e336912a949b043c2f8456d80220054009928313ea15b430c8a4d1fae4994528860b01ae067c52282f706f643441f2884b002a004c008887f1066008c912898105c2360c2318d3712a915b6522837b00220054009928313ea49945288fd705ee4a0486883f907ee21e453a887f0046182c40e819f250e03c407b8a331456005400980250022191c85589730b3e17b42f5855f0cca1a2404a82ab0ada305c3548d4d0f6d4a06008801500264a0c9404fd7903a29145248067002a004c008841f084210b44bc8a7510f221c443986870d1e1a447eb809525130b341f1528780220054009928313ea4994528860b01ae067c52282f706f6048447088df1a8230a4197835507ca10b453a928590f2212a941ca4505ee0dec524806900ce005400980110b92180407d91c313e649b44b9858b0cce39b42e88a751332206c43c893f06aa107c210887310e225e42b18fd70d2a0f8c04782770e92211a8e1ca4501f618040cf82f706f628cc01280d70b06048447088df1a8230a4473832f06aa470486385d30caa19641fb91c2a503345c4fa527f824624d41ab527d840649ee25c8f38a4f3203441a52779852269a8b2d1651085369e6d38980a4eb1f041b44da78e26298221dc24f1b4d05fe21d835502fe215a65dccbb155549ce1648276a32710048c95271887603dc1aa526f8e16265a936c035006249ae2cc85c4a4d317e441552678f2e1baa932c617187f165c61f52638d5a3b12930c243242d32ee00a80130022195c65d859913e5497e2358504a4bb203c437525b8c1628e292ccda3132d495e07f85d0a47348e401152558e22265a929c70f1301494601a80330dd5493e47a89f8a49b1c2c4f3524b8e062972924c41f0cca21da861c4252185491e21b8f469ac70e648d747b78f6e358a922c1612487056c22f52418ec6381291fc7b70ce6214a91ec3cd04e948ee1f98f56a4731c2c5305217a42e260291bc1db246b0fdc196523393de109c1898978a46310e415e8854a45f09c43ad4cbb802a004c00886571d7e27ca524c0150026004452489e7102a32ea904c42d06a532ee65d920914b9485e1018a60a4131c1453051778322062c1ef4a978fa61f4404a4a49a2ee29041869209152e292490b806900ce21fc20d5217a412485a524d209002a004c00880231492489451e520ba14223ec0ee4a49a2ee29041858a4524122a5c1868a4907ca48ba904d1771482)) (q (ReplayFast.packedGroup 6 0x2940428063010e3ddc9858d5912b61b247574d5995ee0214041806300c2021c05e80e5157e365420e819f07f6307c6ac82bb08bd4c2e409880d014e029404180870ec61db43fe8aeb0ea21b244ad80bd0176190c983c6990bd537a605380a100ca16a49838ae3261213e46f4530988fa12c2983d27925fe2bbc982c87f2607195c57b5301828e190a97fc80d10762b9c36280a7014a0284042870d15a613e436f870f15860e9c97ec21f048d4bee23e84ac88b72b9c19b8adb1bca116c57152f988fa488a97bc7f1126e311297ac71515854bce2c5900d1e4131460638c50a5e310e43dc885a8613225418452ef8ae21aa2976c4f723e613e2975c81f25d30e9c41b52e788164b9618683daa5c71d9439c4a9390122a4a00ac01506e54b8600f80eaa5bf418c1de52dd84e61d7a937c34b068e05a493752db861a0d1c96cc407081201ca96bc30f0d8a0d2c1a386e50dce05a429c926f854e01ca85dcae70d821b94373878521762f4418783110e4649bc24d8b86a5ab19bc42985cf0a96130a969c319063627ba968c3a9009d4b3e09f816aa59b187402784f2a593165c96452cb8d8a1ba2964c6170b7d4b1e2d385a513dd40ee2c8903aa04318dc0bc815720414b164258847081e31ea961cc270826212a960c5c50dc20d3295fcacb0032005c00d89eea57b1a8434e8d18a577215468680690566305a95cca37157a22ea95bca410602224295ac05f13b21e02959c6cf23ad4ac607280e70295483e2cc920f1b314abe0638f96a55b2afc00c801b002e266a931c2f724c54aae17b837b06a54aa640b880f06de0dcc953c18d0221477e27c91df09e94a9606080eca54705a407452a196761c345a4529f8f5e2d1a94ec87325273e5c1bb528ba1020d4c1aa820301f62c3a936cb1b168a2cdc5a4902f167142065d4908116d9499e1a580c11a7548ce05280a1048d481616f8c32a31311a48c451ff810a020c04385810b32173c3338ade802300448ff498b8022262a8ddc011237533760088cdca3a3004490250bb802247424c7c011131d3f8e00890ba9fa700447e94fcf80223f3a7f0c0111fc1022e008808a9f3700447cd4fcd80223f32044c0110111010e00880429537004454d408d80220232022c01100893f160088fc4808f00440234f4f80223f8a484c011121130d60088c349da700447a74d3b80223b4a63dc0111a7531a60088c689873004463d4073802201ca613c011184d29d60088c389467035c0cf8d57024e42ac455804c806728cc4c18033132e48cc30d8a74a46728cc4cb89830e0e26c2911c539095900ce0088a330066205c023804112b616fc29c84ad24ce34ec61392332445499e0088033102e16fc29c8a33095a1704023804102d2488e42584f7002200cc04687f505e528ce40b8a3313ce3b744d880330f2e488a519c0330f2e28ca92cc67910a54936299851ca4670a9c40b87a51a42128c94985c494c332544d848598022204440b92668067004453080231022205c0218047108e21349268973251621e44ed926d006648cc2f8866b10b227d450f858b121a4a744d885fd24b14a7640b861b0b8205a4949c33d01d14a2e5309292a50314c428d523d853248f2928c29f05dd49360088089109a49444238a61004649b443c924ca4db0044408881701120234442869b24cf185c7e24a61908e21346f8887f07ca276c4f38a612466266c932c39f033e346292dcf6512a1494640b863f079e492e0b28148a46710b49194a618022298291cc29704e9489e4d8872313cd487e3c380230f1a487c4c1522586920d341d481f6987f160c7364a618be62abc40b88111f8915262e985490ba105d607c85d102ea048252ac011008a010c17a82f705f227bc4bc88231d6928e60e982fb0661009607d8120802b019c1b84013821a0dc2008c01124b60092008c025002a004c00889f30be630fc52a8601147100960128a60a42b21ec43851f9830e04426abc3f703b60cd252ec4b91493162c33385ce805f12cc6ab4025805e297400a80130022009452491f9074e29d28fcc02f14ba00540098011244d46e60788376a28f107c4394f9f821a0dda340c681193d3dbe20f885694db162c5364da78f7621526b0c56705ae1ff26abc56709e532ee0788d6094eb1c144f34a6d8cf21742524c011002600545248a6c94cb1eb43ad4a49804a207c41b80110026005452489eb10fe0054008801314c9292690a8015002600446d38d57149221fc9404a49802a004c00880231b4e32ec53a899b24ca2954012881f033e19bc936897314921aa42b791b90c3626c2524c58b004a29244d589a7121a32942e88f2101e2107c1b84d579aae009265dc0150022004c6d38025103e32ec70b89ea9e4319e442b4da7802a00440098a6c9b0b21ec4394a978b16199c2e84a6d94da279a532c99714ca008a536c02f14ba1c144cb4a698b06174a532c02f249510ee35b86b911210abe31e80958ac61d62035c7d50d1621da034c17302ea215a01ac2c505dd00ce3d98996806304441bb402f806a00cc018802f24ce29a2017c0150022004c4cb87e3005e4894929402f802a0044009802f14da265c01283a724a5019e1678218806301ac04a8a750022004c00a89eb005e29b401889a5149201a4033803500661bac20e87630f0a1b9c60f8a650d56265c5098a0b0f76) (ReplayFast.packedGroup 6 0x92c99e895b043e207c98f80f10baa4c244c84c1388b62b8c4c38af31a5e4d346d885c50942170455f8087010a020c7fe8d950bb60294050881b10324ca4565837f26aa256c10f831b048e2b3c0e68c871826307a9aac45b15c6029405081e50386091a697c98715e64d347fe85db00c203a4697859d017e206c40c4d2f95f6021c0428083269a261c5798ffd1b2a0184074801f1d2a34ba722c087010a020c7fe8d95074e2b2c72283fb265710b46408cb8a63f007457d8087010a020c9a6898715e63ff46ca80a5014220ec1258617043e2b6c7248371083e354450e930999b24d4c98f8ace9ffb116c57180a5014236fa697cabf019e116c571898715e63aa45698ae70bb6018418f80e91e86167440c881f103a2b2c56d82f706fe3ff425c932b22ca2b3c20f8d2e930f02140418087130e365455f86131b5227ec740ccd9183d327e3398c9e930f116c5718ae71d022afc3099309130e116c571934d03e24d542de834b069a0de41f28f56a6ab116c571934d03e2176c373530988b62b8c250934d0bb6301c22d8ae30942166c2e2801f00c203a274ac20f1d2a2b2c7fe8acf06364c227fec0850106021c9a984331416192c6528adf1ffa215a6dfc1f11b7d4d4e1f98842a6a33b6405d8d32a63f021404180870c964c7c56f534d95864d345734e458cca19bc56d8ed91c8a34ca9a7c42d25554d3622d8ae30e261c545798ea915a54d0e18988a295272a4c6d24ea38bfe2a5a74cc1bb03ed3a36139875a9947167c6514e1184260dba6f9c4211be536c60428083010e195c325934315ad361e25f91ee989b117c23282b105c530ee48e82e288b7116c61d8aef15ce3a8c5738c4d0c363842626cc4d15f62b9c7588e8d1d322bca22dcad718762bbc6c38ae71c22313457d845b1d61361e61d8aef189a2bec6d8887d189a2bec36680a7014a20043e58d86a697029405080851bda4bf29a4c2f706ad47fe2cb91ff15b54c162e385c10b3612b27b4c2f71ed144ae00f80e89eef0a2c14884649bd70a241714dab8ce644aa626cdb1189a207c6d586cd00c62b9c38487030e0e2b0c5778ad3074e37b47bb933d15ae07ec9828e009b571b340318deb1b562bcc573870915860e9c6f6933d03f537ae6d88825074a37ac41d5347810a020c030808706260c5c1858acf1b2a03a421391371db22b5a9a2c0ab065d4d0e2cc8adea38f0c2c8e34e858b3e3a9a6d9c5f51b65389e50f890d218d37d63d98aef10fe3a12626cc4d15861c245734c4d9596029c05280a1010a30ec5778e270f5a36ac57988010ffa21fc3b18af7189a37d29a0c24b267a087a99fc5a70b4a256a626c42d189a284460f533d814a028412681b904954cee126824b037207ea99cc66b19714cde23f84caa66b168c40c4e279b622b2c2168e2710a94cce3c388469c4f2b2c21680a50142021450f8c4d1beb2b1c1d4824d0496078c10f4c4d927224b405280a106f60bdc9558e271bea07f456b8adb048e313476c4df586f60bdc6fa4e27927224b405280a106f60bdc95581fd1c4d4cc67128abea65f1aa43f58462a65b243450f8cf2a65719bc3008c451c2a300a994c5db0b6e1284993c20f10314c961fd932385ee0cba753c8251d4d4c862c586791b454c7e0a38d98951f1284547531d90ae4c6e0be85d0a6330e1c1ac531794ee025c518920585b6481298ac1c107c54c4e6458452a623169440c530f81f21a0c2e850b58a9a42d267ec8e7194a33f2624c5a718914c360f5834ca61710bc3e388549d2b032474a93098632256a97fc3ed10854bd6075834ca4f310b462252338a3218f28d7c2e108c9393e3ef875a8bb72b9c2ed8e4e8fd31fa4354519b869602ec69d4cbd873246bc06b8cbc9d77120c2654e3189061342709c28b08b9227620f8f748bb72b9c36085db15ee227457980a7014a0214043870b15de384c7184e4f913a3aea717c0a70142129c2794e118e0a2bca6d6c14707c1176e0418085010e204c2ed806523361b04361851d0c7a30be3258ade913f0fcc19745db913a2bcc617889d15e6393c6d6889f014e029404280871c222b8c2ed8e2ea3372b8c708c89d1b6136b644e8af30d8236b244fc89d15e6227c573919b15a638442edc0a701421b0c36d84f309f2176c7dd519b913a1c445794dd3a33615c26acc97d0ae1227e44e8af315ce399c05380a50ffa218c401489d9026029c05080871ab2227457186c3113e2b4c76e861915ae134427986db246639246e99302a467227457186c1113e2b4c361808710263b7456b80650a3a0214041863d1ef7191c56f489f95ce3a8444e8ae31bca2bdc6ac889f15b6185c6f4c65715ad227e44e8ae30d82227c36e8ae71ab2029c05280a11bd22004419824d25e937a644e8ae315ce12e42e486c1113e1b6c36e87631bca2bdc26986c50d86256c6ac86ab010a020c04387ad1ef6365460f8a1113861c0438a81fd1bd13dee4098f7b0c39227e05380a5010a021c3fe880310fa1f8244ecd59113a1b346ac80a7014201949848ae70e0e2b4c30c889e9d5f20cc125489f913e120c2794e0387ca0cd26f4d233158535666f48ae31ab2380a6f4cd5925fe2bba6acc8131bd22b5c2df9279014e0294042808710fa356457186c10db638ba6acc80d00ca204c6f48ad70b7e11f436684ad10760de493c887d15f621fc57b85c1014e))) (q (q (ReplayFast.packedGroup 6 0xdca53bc45b15c6261c57b80a515e637945778087010a020c6d08d9500ca2b4c7548ad712b62afc06b881f012e20dc42583a707ca2b0c19a82e11a82399a052c09712b6021c04280831b4236540328ad308b62b8c2ed80a515ae325c7178e3d1c8a17cc2598adb263e4c246b78aef15d627ec4fc8d41194a239c6da935923fe2b3c57d8313041f208c40c40a5810e02140418da11b2a025c304820f05ea20ac4fd89f91a8232940528aef14ee382c19a4d8b83724cfa052c95b130e2bdc2ed80a7014a02140418087263e200c3fe887b0f5a2bec429866f0cd62b6c5188ade841f083c304898715ee116c57185db1c562bbc98f86e3105627ec6a08d8a94ef1f8c53b898715ee0f94414895b104622144254a7794ee37664ad8087010a020c6d08d9507ce2b3c18985db130e2bdc40c83e508b62b8c0318061267e37641f8827694ef083c22d8ae303ca3902107c087010a020c6d08d951052025c4ad898715ee0194569845b15c6176c05280a100c61b943738e53263e4c2424d8db515de083c5678a77065a0f94425888523aa09dc0e082471c8129de0438085010636846ca8e19140a229450189af13f2239c65289fb195a256c22d8ae300ca2b4c2ed86e70936083c372930915d64c7c577848b0c1220242da80d701b20c9c323865515be28c456d935915f6208c40c933f14ee34647508cbd8ce205f48d6409792b6021c04280831b4236540328ad308b62b8c2ed81cd0dca1b9c98f848b094e2bbc56b8e53197a0ca41928ded15e6196404b4ded9bda2afc561860b05c23754733c94f1459394e0438085010636846ca845b15c6019456985db0dce129c56b895b0936083c24589311a8232c44fd8e1915e6207c55f860b01ae394c2da4e1988b62b8c0328ad30bb61b9c2538e1915ad32f64ad845b15c6019456985db039a1b9c2538ad70916021c04280831b42365451e8cbd012e2bca65ec087010a020c6d08d95039a37b455f8ac30c16067c06b8dd511c208ac0934097810e02140418da11b2a116c571806515a6176c0e686e7094e2b5c304882b13f632b44ad849b041e122c3238adf14622b6c2c185b50656025a518c8251e15025e2ed845b15c60734373848b010e02140418da11b2a019456984a715ae1b9498f8aef0c1220ac4fd8cad197a191c56f865513f2329450288a511ce256c24d820f26122bac04b8a3126b22bec4118819267e069453b8dcb08ca22dc170928c94ef06942d78087010a020c6d08d9501a60d4453b8a3103321a842e785b111b2223425e8ae692b7256c7338ad69d433ba498b84649b17021c04280831b42365422d8ae3039a1b84565ce050659256e0438085010636846ca8acb06f6256c5798d8b0be620ac4fc88e713f6350417b806515a6116c57185db094e38bc37384b3039a47fc84d83309ccf36844ad83ad157e021c04280831b2a2b2c1bd8af31b1617cc41589fb1a820bdc22d8ae30bb6029405080d71c4a0734373824d091637545614d8b92b6116c571806515a6325c05380a109f2122c6c58da1075a3a826c5c087010a020c6d08d9515960dec5798ad70c1220ac4fd8e671585256e55f85db08b62b8c565895b039a1b9c2458d8b010e02140418da11b2a01945698ea915ae0dec06b819f1d5a186456d858301f616d409088e913193ab62ed845b15c62b2c4ad81cd0dce01945698087014e028427b91f30bb6116c5718acb12b60734372898715ee021c04280831b4236540328ad31d522b5c05280a1103a38a441a83ab269621e4422824726aa070457d845307b610b489b8ace92b7362c22d8ae3010e02140418da11b2a01945698ea915ae0bdc1bd85db014e028475689510c8e2b7c55f80d7033e38946db8931159e34dc09080fb15b6207430c8f0b09f20c6c18c849b12b53ab60438085010636846ca845b15c601945698ea915ae0bdc1bd892d2661362e22d8ae300ca362c5694ea1814a028404293409ccf382c6ea4e4580ca2b4c22d8ae30bb6356a70ec4a70b8937566a08cad010e02140418da11b2a29dc04b8a310b6a202432a86591baa0cc26d0cda115e6116c57185db15ce39146758e1c9c8b4c7c7334e3d80ca2b4c22d90c915c536be2198fec9b432b9c7fe8ac308b62b8c0328ad31d522b5c3878aef1bca4c0a4c3c9870ec60194569845b15c6176c3718657094e2b5a6c5cea91c8a2b5a563c3fb1b610196756931f0bb6116c5718da115e61b940e68daf15ee261c0328a1f125a21046c58acb158e36c61bd8e3c9b17116c5718ea11b5e2bdc32b8ad7094236c46d08af30bb6207c99340659b422bcc756931f26be21f457d80a5014e1ff43d68ea109a6176c0328e730daa21545678adb085a4d8c7538aca958f2b1c7fe8d8aa6c711ec2cb84aa9b5f116c5718ead1bca36ba9b0c31910314d7e05380a510054d76410859710314d6e196833505fa0372750cae708b62b8c2ed86e3263e3a829acc66f14314c2622d8ae30ec61e34984535790460c4c220836ea69b175499ecc931aa14ca600e80e8a63f116c57187630f2e4c264c38af69ecb18247b24e9587222afa722c60b157d37a61f99164930f261c6f44d2f81ae0dfc1974c1387da29e24c3c45b15c6261c5798ea915a64d3455f8611010e02140418ffd1b2a2b9c05280a11a5e3b6456d84b91b6217142508c1315f639243378e451d2a) (ReplayFast.packedGroup 6 0x4fd64258847081e337277bc8131ded4fce27e8c32a7e3204c0398fd199ba3f427d2c0911f494fbe43d92c4a52711049498876a7db0ebc1a353eb8d5e376c3b68c70a7d3165c5d485970b3a166c4fa88130e221c4c3828b81164a2e9c698c1e51a614f9e25c8ec49b3b21546868d9c9c270a4470941ff87060c040ff9208a7cb249c77853e3994e39ca9cbc87110e60b342b18016a12b0f5c9cb5031a062425459450318e0a40c2968cbcb0e3e2cca030c06125a149be030926ea5b7018496d52cd80c24b32962c06125894b5e03092d680230184008498b80c2262a8ddc061237533760308cdca3a301848e8498f80c2263a4dec06113793f4e0308fd29f9f01847e74fe180c23f827e6c0611f9900660308018802f018400b401b80c2006a7f3c0611fcd24260308908986b018461a4ed380c23b4a763c0611d8d31ee0308c7a98d301846344c3980c230e2027c061009d0146030805098df0184637407380c201ca613c061184d29d60308a74a49f160c9279268a7c3161c2c48c1aa7bf0a8c0fd53dd872246fa9edc6c30d8a279a9ecc2a5069901f6030801b00f94f5e068832e9daf0184345868d1dad4f564388c9706ed4f4e40985390b894f4603081f119d61b9c29c926ea79f1c2c5eb53cd885a2f929e5c5e31f794f262168354a78f203c83d53c58b46043a96cc06125b10aee89d82bb25fd4f0e20f8876a2e3302c2109170a7830184613875aa77f01842d280730a1a18f29dec061081e10341e580730a2219026a5c0610036352a9ddc5f30e1620ac9dcc39f161d4ede2ae8d76a76b2d745b193b38e162d829d8c0bb021d3d4e0c88f52a75f2bcc45b53ad8bfa368a9d5c42d10b54ea63af8759059a09d29d3c70316e14e963898b1ea747018400c8017003625e29d0c70b176d4e663ac93990eb921ae406886b0eb14e7e210939d870e39929cdc0610f963f343ae887127331b249cbc2cb04e94b0e03092c3108d4e562ac847f0a354e4e010851504ed4e460858376a71f0c6c18c89a4a71b007c088529f830e4a7a9c5c19119c54e2609f83e0a70f09ac3ad53858e0a2d0a9c1c4c90bcd4e063818b42a6eb4dd45a1537f920223ea9bec449088e36529bdc6b50e714de63858b44a2e3281445289f9185227ec4938cd907da0bfc97f91951fda0efc1de852d02ae1d9c45981af035a45c29bbc7d110dd4dd63828b44a6e7199407885df218e2cfa9b8c109011109060308241009d4dbe2a890b6a6db2874611536b81f62bfa9b4c43305fe0d6a9b3c00716714d960c88370a6c7160c2c28b3f0d0e2d029afc61922994d567398d2925fd4d2e21993478fe2287442e534185460f6a99fc8b3121e097a998cb4f207b40f45a35327a5fe34a47da531fa3aa2d0a98bcb3905fe2cda6ddc37b1b754c265bb930396e21c0c5b952f996e2076458f52e386f60e3c58e52dd96720fb493652b796ee1ddc5b8529f818605226d0c06110e636844375279966e2bfc59c923d870a108482a52398e0e1c0c5c551ff96922d148fcc70d167547565a487031689474e03080172375471632b8b98a1e33c0c5cc509b96924a7c5a25051a0a241a657d8bd0a0a31c243818b2ea08f3f2c7fecbc31fc72f1c7ebc70d17093f2e7988f8397a23d3e3838b8a9e631c0c797c719170d3ab631e8ea98aa214bc1794ea1883218f274dc21506dd37de06b83911bed3a560b4841c9ccf0e9c1f181c10431394e2c185f51d8a202c25f84bd127e3992722c4471c89392634787d510dd39163eb88709c832f2c70c8bd49c7b0b4c3ee4e2f86f617d417b80fb01ae067c6228935024138ae3838b8e9c331c0c5f14e0b80c2006400d801713d537d63848b329bdb13d427b85350961379689b8b169bb32e1c38c8bd09bab0b141254da1831a31ba6c5cba71a8f1c245924c9785a2019261bc10d0bd50196030806495f71c6c5954aef84422bba002c31f00092bde1c2927893270bdc4c94abf901a2afa53bc31714ed1f6e030816300e51f663ec80930fb52bce40392b68b63035c2d84aef909e001a1bac60106e92bae01f8c3695cf0c7c0034005909e0012571c37b1d35264e1bf8992951f11f45474adb902a3e0a56bc6af25c52b4e2fe8fd6959f0e3c8344ac38ac63f2a55fc8131e9d29de4128f3094631b2496e446b88d6474a4c3c31323a9047e40d811e92b70a1482845db8d86411a22dc2c921e1029e36d92f8814b071c91e40a1837648e204bc0c32389021e0308019002e006c4cb4085818647e2041c0611a8d019600c8fe280c72e845f58db3176101860438085010636846ca8e9512b6261c57b8087010a020c6d08d9500ca2b4c22d8ae30bb6029c05080a515e63aa456b8abf0c16035c04b8afb00c22b6c7148619268e28c41d384f915ce2b7c561848b1bea19ac6ea904880c3025c57d845b15c6019456980a515e63aa456b8abf0c16029c050858300c6239c33780611e5e173a04bc0a515e6261c57b887914ed018e22d8ae300ca2b4c0528af31d522b5c2c185c9010e02140418da11b2a256c55f80d70c16207c04b80a70142261449485b5066a122c6ec84f300421342030c5c908b62b8c4c38af7014a2bcc6f28aef010e02140418da100ca2b4c7548ad712b6207c2ed806300c232944738a7710f220cc57d8e4926b236cc57580f10c8e4c241f88adf0dca10541e788a31b16)) (q (ReplayFast.packedGroup 6 0x3e741888088ab1f208c748558d8e1a2eb2ac5c08b089556265d085831761561e408830f06223f12ac2cb9b1746369c5cc5583874654c2ac0cb6d01f62c0aabfc2d310dd55f65b58ba3000a2cf2abdc563003555de1f39576aaf30334044557796f62d945ea8be3205e2ccaabac315062e0232ab9c2ff249d55c696c834ca3c347845f2552d8b3e54b2ab7c5a7191e005aab6c1890112169c31f539996b60e345864feb85a63fac9cc556b989254d431e5569802e156c980c5a7260130ae0d38c2aaa0b2de45ed8be717c254145a5556797221c445eb4e39862238e2ab2c65717363cf45ce556397ca558659a870f17ad557e8a9800516e62c7caaec70f16ed556e17c9470aab3025c2f8555796f22fa45778b30aa9355245d155558a6211e4255555397aa55465f3954f8e162f8aaa6cb730f662ddaaa5cb7916960be41df5549972217dc5d955478e1a2f82891d123146d55165b48b730e2a2c7aaa1cb7f173255063868b9ca27f0be489f553f97462df45ef8bb317ae2d3c5f482f907261ad4927553d96d22dcc3868b76aa77001c5be4c9d993a291aa9cc093089554de3dd885caa6b3b2c23c808caa670efc83184dcaa630c2c1a5552fa9d21702a96c685104a006c00b8fc4aa572ddc6f48b48aa07540c7da55298186044282ed05d17b9549e00b8022a45348a44c1552587260dec5b155238d1618f4a90c5a50b4e0232a8fcbcd17221c645f254e9817a53a2a8ecf1517cd546e2d285a7011554665e68b912a2f1c1c5eb551580de01c420d551387f62d0a820d041179949f65e88b2f17162d84589927d175954465f0950f97a654363868b8caa172e3c3888bd4aa130644a83c1891b3154163b39352aa0741148cc54fb9f1a53ec5e5550186320b3ca7fc26d039553f62218445003153ee5ee876517c553e65cb8b9929ef1c2459154f590ae2154a5c87b3297553ce16982cb0eb553c658e9411160153be0c881890c8153b62248447003153ae0039308a9d3058c0a454e780da09e2a72c00716f52ff65fe8b8d0bfa2ebaa71c2f9114153860e18818a9bf20640e58823043953762cf88250bcd536e5b98b4522d62c3aa6ccb77169244dc58954d7973a160c5d654d597361ad45cc54d3973a2d246748b12a9a3208c75e54cf8b3e39daa66cb6d0b062daaa65c657172d53263458640a98f287c42b54c58752503aa5acb8f296a2f8aa61c3a9068d53065e58df517a952fe5f5866f176152f63378ba6a97719bc5d451e1a3c22f32a5ccbe50cde2eb2a5bcbd717522cac5e78b0f26b24114a0854b58e1a2f52a59cbd109722e2aa58cb91125f24bc5f250039bae400aa57c657174552b63378bae97e32fc45e454ab910a211a808d0110bea18045835011a0222e4aa54c6571725529e5a98b61294b1c345ae54a3881e01caa50c4eb0a6a12aaa4fd3e920f552761868f429b9b04fc0b483e081b7373406d549b98360d4aa4cc9f31ac64ab2a4bd2191305525603985111f99524e186875b0f123b4c9c4d2d9271152460c6818707c5523e1678452a91b2f543278bb6a9170c6c1f152338b4a48caa2bc01928ad4a6e186929a9527264449b8a92a91316649078ecb0c85521ea17834ca90b17142df80cf0be632dc19754838b32212c423878d19ba05940b4920f0c863b2c2e25481811e02443ee547f8b16199c2ff85cea8fb20641878311008d51ee40a834aa8f3273446f500b83ca31e2095c12b201551de20c84f2a8eb21eca06429983160c4c1f18f53053209daa39c04506ed51c61f99353124b24941df546f862a0222a36c3e305920dda90ac7d324294e0e30a9382a8d7067c1fd8c21189951a610a8376a8cf111c224801aa8bf514c348945e9f3f0c541098f9ea8cb44dc58754638892041c1bb54618a321d62a2fd4530d1e005a7cfc4491f3d51761fd845ea8b35154a2c545b940626bc35454598322158c1699457802e006c4ed54558ac606441698018a8a7042c2d185f0a8a323f445b544f8a324ea2a26c01b002e00644fa544b8e4a2caaa24c7eb08c9511e454804ca88b07c459554438fa61f448dd5441809e13daa1fc24b04920a74177543d8faa21daa1dc30b07463a6aa1cc4a90b7d3f9e7f385a10be150de2208876a86b1f3ca19c2e90ff950c60e181bd048d50be188830f13b549d63e192748bdf3b0c43887d123a517a62f485eea6ff3b6496481690a7201ca8a7d14f0c7d470e2cc8d99229f18f409f851100e530ae1fd81af08ba0cb41438223041a4dfc0ef46fb885a1bec35b8c2a82b70fec4a88a11143e470c22f8c1f05164aec0ad914e9ccb24e447b86b71cc9116e4098761146a116aa16c5a50b4e265aa15cd45065950a61d3804ea84f207430b8cae9e9b10347a654258c3634aaa11c3a3061649baa10c39f070e2c02a0fc39f1621507695482130089506e30d8eb098570fec1bd82f710aa287c50e8a25125a24e466c88a506a60d5460f8287065e069c0af852d1855506614c8278a82f204c2cd859d094e27d4a0ac1e50dcd504e14983bca8230b84899540f83c60d1aa06c84b108e1e744c5540b89ba411499c540994f61ab4672508196ae420459254078e162eb2137c26f003150165d694038e162ea29f8d4030822104c9f85403a80233744265401902e039c1a653ff8fba21da9fec8130dd24fee25493f9909a4fde207840d00e5) (q (ReplayFast.packedGroup 6 0x169431f863d027e1434039572789f618f260ecc1d01195c9600b807cae47205c1f152d386264b4a917c7cf245d4d069a081f4a40f006c8e99206ae43145c3e68758ae3f5a645ee571d8c4216fab8dc7c706d15c5641294532e295c66289808cae2f144c00d56e38c125b8a795c6c30d8a022c7955715901a5c342f857139a120f841658276ae2333f484b570f85461072b86c6c30d8a010ab85c5a500360514322570987f62d2ab83c81d0be15c1621390e4ae0715bc5bf527da97249f2b80d2d9061a4bd2b7fcb2304062d52b6dd571061a0a5cb6d56fd8f963042b7dc60f17115be602380430bd15ba643e96e8adef2da45908b87190a2d4a630c40d18c15bd64128e90ade70524a74924b00da48928e3c81f238d567e30b959eade30c3440c56ef8cae2d52b76cb9d175a2d844c98b12add72e243908b2cadd3206c345868d10e21f4c00d56e790a61eecb6755d1a4965742b72c3b106e15b8e3078b7eaa933294473964b17222ecc5eb90e72a92368a6e4cb551b922c1ab70c42116e1592eb258852adbf2cf40ec8b22adbb2d1c5cd8df716215b6e96c83daadb3215cb678a192d555b5e2168b62adab32e45ad56d3842a0b52b68c5831b455b3e65c8b5ead9b169435f82af2c1a006ab65c81b10fa3b0ab64cfc51f355b1e32b89f2ad8b0f643af56c38ebe0f6440c4e97902a18ec74b4f1b86323c6ab60c6432d7f0f443af569d86325a72b5ec68d0636051c9419568ad77084416a56b996561eec59656b78b06412ab5ad5ad10a55ace31e863f0a6204fc03956b1885a2d7ab57c14507c55ab613381caa3d347a45e654b797ae2f44b5494b688af2f5c22b8b34a3eb47d45f24c718ece31c479e56aba79a2d82b54c42d16b95a9e5c38d6716a55a96b368b9cad472f44b50c3fb1e795a7e0cf8b0ead3b09cc1f1569b895255c2b4cc657173553fea7f8018ad2f1f2ca4a569594620234b49c7592c1a1f7ab15d62b16c55a465b88b1f0e122dcab47cdb317515a36b2681109f43024c7d0568b84ea1d72b3dd67b17d55a260028b42ad0f585400a568596c2416c58e5683a9662eb2b40c853143e26242da4389800a2d245a28b1b15fe2cdc10187b3071210cc7108c22acff1664aea94891d9659f604894e89c5b58341578e2cacf72df45eb8be5166a47745b347518ea22062b3ccbc3165629ec5a25677965247745ad567586160e94a988819037e2a0a93ecb8b175a2d242fe927cace710845ae505fa0be2e043038b92ace359ac5cc566fa9522ec2b36c65717c559ae32b8bd4acd31ecc7394c8584063212b33c3ed07f62ce2b32d0451ce5598e07d904eacc32dd45ee8b2d23322c42b2fc093043159762138b68ac97215cb2595b0acb701948e9836cac971eecb274fb19f62592c5ba56598b4e58d2b2bcb77000a2d22b2ac0c3008543968728b7c998b167c662565396f6594632b8b6aac9f109c5b9564d831e5932a56d4ad17d159360c38640a1cf439c5d15607ac0e214ab25ca1916ed564e7399592ac9305ac03942af8a2e0aba04ac5170129591e21396458cde2db2b21d3a31f6a515ab20c30b07460d1ab1fc63f0c861a2c765563d878658ee1de8179026558e65d48da5161d58de3878afcac6b205c407837700ca588c0225633960e3edc5915631a35e2caa130c3c3077e0adc130562f964a46bc5d6562d802e04f4afa8072ac572d4c3888b5ca21722648855629993628fab13cb6d16ae1084840562596a6368c5ae5623902e203c10b8376ac432e645c993ad16fd587ea2881dcac3b10845b0561b88422d52b0cc2ff16c5585e10480fd15d54dae9b58b3eac2b02ec0215613833e1fa2b08c85f1c69583e8788b96ac1b1d64166875eac170e041cc8b00ac132dc46118b5aac0f58143d98b611f522ddab02cb731f522d72b01c017010e0064a4b56018422072aaffcb5b16860e0419755fd802e021c00c8705130557ee5d88ba1169a33a458b55f983c2072aafbcb7b1ce62faaafac7d704ca1d6aaf9c143011151be18b946eabe31ddc9a955ef979654a63828bd4a37746ec10a952906ed57b643b95ebabca18f2af4c1ed068d579e5ad870316c157962ae8ecaabc710b45a855e192be0ef2aefc3f3078557762f680bb1f89576e364826f0eb5574e09c81432ba601caaecc3b106dd575e41295c31032042c3648042abab18f4ae28642aba7433404455d1a9d20d32ae7cbb117aa368c5c753179db64c5aae6cbab2b623542ae5c37106de010c10b91d2ab9310cc5aa55c7a08a1372ae2c18b29d146ee00b91bb00ca0ddaae1c8250bd957064129468ab7f2c543058b9eab7b0e1ca928b36ab772dec5ea8bdd16ca1eec61155b9884e2dc2adbd06b0c7956d62138b7aab671eec73955b1884e2dd2ad7cb7b169a45ac58b55adab5a1ecc3d88bceab5b2f443dd8bd8ab3f1664a13881d2b3e17b2ad5c3132b53207c40c55a785960b1415454d3a9a62eb2802c43d06264012abdc47d08f216943af94f318220f5c32281912af55696221868b0035568e135875eab4319bc5d5559f8d0a474aacec31b06323f12acdcda7297555e640a86c92af156665d88b4d16ca3da458b54cf8d0e533aab8c30d2ae1565ea79826b0eb61d7c28b87deab2b2d7c3b38b60a4f72d4458f8b7d16722da45b98b6d1606080c33785fd24f5564e36a8b6ca5bb4b745a655919032) (ReplayFast.packedGroup 6 0x620685f8baeb09b2f44a6b8bd9309a2d22c0ecb2b165a1ad45918b25303a2c6ac3fc55d0a3933c6935974d19ba33c4426587d97a261ee5b08c85165d61e65e78b5f190a2cb2c3bccdd109a1ba41518414b0eb3a4caba987380de1472c38cbab188a2c42c37c19f162161b60f89582b0d738f44395869973a2d246fb8b12b0cf0e1c5af586596a22db4c088b02b0c734844265539812254e2c30c39f15fd617e1f8863f30bb0a8cc2dc16500e561666ca8db52745440e88186d09913117422f82ad02de3222814d0291685615e21092beb0ab07b4b20585387ce2d2286cc2f9124e436445058519d7617c2c27cb730e222da27b8c7d51ee1613635a97bcb08f5a94b38971f0c7a1d9cc23584b818618fac24c2971859611e27d8faeb08b1adc35c888d15d6445c2e7562dabb658b40454faf8d6a3eba51ac5171469610e35688f4b02f208c43982d3302d4e7e17f939eb083535cc138b609d4b33644e788431d4a1ce43d792ff16ed60fe4109382b07b208cc148870b05760ac5e9583b8f2e37c2c1ccc49011143ce360972090d71f2c3c290f310d61fe2c1bc165083560d65b596ff1fda2d52c19cd9507e64e8ab5ecd9924d60624a7454619dae1f4c22196bd28c15f6e28b97dab0631e1c6f8582f8b1e19c460d582d9da65c82c15cc8516c560a64118449088e4ddcb924f0d90423c32149c3ed19b2249c97f83bd0ec60a4ac13c2ff0fe117be18985eea75f12f49d745ef8882208c2f793d4b04b006400d8982b047007c28e5437904650dac10cba716b66044586581f96ca2ec4c088b16b027604c5d5487598b6208c43a581d8b065ef243ac09101261f442258874b0375c5c28e5819888e21c2c0bc4491c155a66b2994cb2d3260563b692feb0272c445af9811833e0092c07c04b05c560362218fe10115602e4118e44b01327ec66c92ff13f6336460f8b38b00f16649cdc63f29d2171268ec1331a3a0b8a435c86b0d1615e2879c06f00e24e6a435c7cb10de21d4406886b2e4243cab66c6c70a325b3274fc813028e3a7c6d6433b86763e62c02cc2906b15a5e4088348a7375a5c9cd807294b3169452c5803888a53f400d801713e54e6e40685112735425643390950c8960062cc884b108e102c4c585390a665ffeaea926aaffb255c6d357fb94ea212abfcc5c12fea5ecabfbc8b112c95fd67a19488afe73aa417985570eb15fc63098afeafdf2ce41cc8b02afdb09ac6d657eb8592070410f5049a04e4122bf4c14701195f9e2179182afcb19bc9d557e38a224fdabf0c39316890b963ca89f705ca4f043af855d0fbd299621383e705f22992befc59f2fad3d8609f8f6127115f76284850d09a15f6e51a91c2afb3184c58b57d78b4a169ca0e57d58702371abe9c273039559a636481caab0f2f8cb348b7a9e1f20447879586afa32c0cb348b12af9f1c0c5d657cd9ac62c6299fc7bf267d5f2e3c49796af9307dc0df81bb2f295f1e6a08db0ad5b0c64b5657c580120c140d4963caf870f0c2128132af830c641f057bf85960f72bdec2f911e9229e31e88a70c815eee13183daaf73212c999884718f63b1c0b2948924d55ede706831b10315ed648782b4af6716642df57b1825244fabd7c3e707261172bd6c66f1701384618a8e10a8c33f842cc946113ce3b4cbd5c51922115ea6bcd8fc4af4f3ed459c57a5842a0192bd1c3290b695e4e17b90ecae371e2cbc950438ce619d432e904311665c6c42a57a1880e07b4186834687eb1dfc1fa8842af3f023428e579da39622cabcdc6c92e425e6c00c544f80421b1ca27579b8f9e576abccc6c70a3228d2bcbc51114615e569c485110ebd4e26186938900e55e4e20382eb04d607b415454619fc2279c3639460af23051c18d8c4919c20f8cbc7c68904e2005a7f0c6c906323f826ffc05f186225fc60b85711bfd5e3621f843d2e495cae36385192e555e2e3098abcaf130c3496c9776af0f1e2428897858aee128c29d5783813602742315781800e2dc26a5c0171a955dfe2bb853aa9475ddc7a694a2aefb262c42650438cba410abbdc97b0ae15de681c860915a95dde1ee83db027e5dc2bbac77f07fa210a52cc6c714b15dce3398675182e1974618577184d601cabb7ca05114a0ffc921576d8a2214ea74cc2971d315dae2a3925eaed349ac42680cf1c055d9e17b87f0ae4f273cb938c749b872d146e18bc2aecb042c2638046aec714340455423a8465454b205761873a0e7c57e575f96e61eec5ba575d98b236d2badc0e524d55d661f882a30f1a1b040f5898b0a224ea2babce7316d55d564e98a208cbf198432f88b2aea703d457553a5a74a2dca629cd4119b24d4c643876318a525b64b68d98aea3167cb7a4e758b4e39d2ba7d42d1cea265aba6c5992e954b1e9638e7513dd5d2e07385c494cb251450f83bd10aa093c532574987e60be41de574784ae22caba2c85710a65aac3d996a8ae8756b442a574185360f6ab9fca1d09f6273c39c56d7adae2fa2b9cd739171d01f62228443002e01f2b9ec51d26015cee09f841cae73195c5bf407d8886111403e5719ae32548a03ec08700fa1c4c6a553778d164ddab9bcb8f09722ec2b9ac43f087a0062ad0cca519f652ec6d395a0ae670c641f182d5028a00626d6c31b1b595cc6a7987deae5f28c413981cb0a2e1d6cb96c2d10fbd5cae2638488ae53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cb6352a590fa409440d88a1106e31b43e9844b030a062495294e790fa409440d8c6d0fa63454700821d19c6204c40b85a70b4a02240f58c3929ce072a952c417075618fc40985a70b4a4a9404481e502d630e2c98cb9316aa2c1c82a992f9a46378aa38c2ff06f651c2c96c709165d64ae49c82ff1de223dc1de86d112b608249b4592987da0be48b44de385fe0e146f159279b222eb2c55d8ab170164967448b98a35f62d4a084f0197c62dec58b83e705f20de40cf913701ae10841978b651a820e9c4a791af166522864508f011c81404e02683e92025648e50b88a52479641e5898719160957deb0d990716a93c068e288a11e014e069c08b489143228443e902510364ddc63687d31d62633c41b8379083e345480195f716f62e84c0b8bb116ca160c17f880b127e311458b55f7914221f4812881b26ee31b43e98eb1319e20dc1bc841f1a2a57dc1d283a92ce2400cb4c8a111416285c49c88a52c4e60d42c188f532166392c90c70916e1642e17f9055160157de450887d204a31b43d68d15200657dcb4c58cf9036167c30c920703120634c678644b16f1124a2655f7883e195c50589411426274c5b58b3d23d244fcbde84fb0252160432251e9972e31d45cd48a1914257dcb3891e916f62e845f595b532160ea4a6051e9b16e51ec8f483a731ee646e38198f4a8f70de41d283a928f557deb3888a1110620dc40f881d32362dec5d08bcb31ae2d94afb8bb10d5a0bfc85fd0bf143d646e4508f018cae3c02c8ac7031799410e3818fd6914359c482188a116f62e845e58beb2b6a642c1d48df4914364542cf90433236195c4508ba2b23f186404b85eab21364245b55915a0866454b38591d91ee056ac8ad91516f62e845e58beb176252fc35685831f6a287c50e88f7204e0bfc5a683a516c96456c8a991b86f20e941d49919aca651ee32b9908a8e3056c49c8dbaa2d30e4406b8e559caa056a821d67128f6634ca5791690b3e51ec32b88a196d6293c56a8a95172e2cf417c84270c7e04a44509471124e1df43bf8a1d20863ed28b4d67128f645a45bd8ba117962fac5d894bf169a1ab42c199179f6a409c50e59158cae52bc5b58b9717262cf417c83ed084e1ab46a88a1f143a23dc493858121b558865b58b9717260fb4337865d0cb64c9c3bf807ea8f759c4a3d9620b0bb38ac5e55837b2220d241a5951530b951ee40e883b0c32167ca3d9688ac4318948b48b7b14de2ad457a8ba117962fac5d894bf2b6a1ab42fa85831f6a287c50e890d11ee249c32a80630b9e0bfc18283070cb203c425e84bf16ca339c645889511220b3c47888b708a21b441f4816d0782094c46151698fc61894b29966f2996195c32e865b174619bc1f693270efe01fc41d880f103e18fc0948e8680ff293c56a805f12fe22ec49188b311d62e8cb37866f1f6a28944528a23135e28744938a1f121a109c2f9916909a662cc5838221033e1aa4230857100fe0b8a8b4d66f2e72588425c880922d21752a3dc30b0c7e2064c88947b069259d40f69836b2270c2c2d385a5255262a469d4e878cae5bbc5d1961b05fe33cc1f68e86b22302f40b180eab1b7636c5e6590f8e0e6272744ce89172d37965f595b51bc9643658c9137169d642e58b9137169964265d08ba32c362c8c58398351a464662c75cd7b31d530fe58b82ff187d641e1c29054b1672e845d18b23172662cc583587f90f2623442590251d66263c42385a50f1a3374c3f8e3d02ca5322c82cb6d172644dc5845903914a45aac80c8791d66211c3a38640b1ff2e9c38d8b24a9b353645ce4e45a04a1124169841f1c8a1f549be946729da005c956913713e5639e43c9025108e3484c7358fd914a58cac7dc84b311a262ac7ccb6b167a586c5838e7307ce3202c7bcb9d2d565362c7acb7116862f345cb8b0d31e7109c89b58f197322d1458798efac9e44dac76cb6b167a2c1c8bc8e72b1d7001c5b958e98e362cd2c73d4ef114d63965b898e38e122c7ac5dc87f2819283e50792aa9c8b206c812886f1c8a1124c5d58e183a632229f2c12927c955deabb8b7ab1bf005c4c158dd8e0e2da2c6dc70717215a2640e859f0c7e18f48a69558a8a7207c919859f0c7a20648a686c92e0e514c02151e9b1b662dcb4491e8b1b7595c5f24f4f9e9e2f1ab44c7032d113f8e91c8fe2b1b30b3c10f58d797c61ecc5f558d5978e1ecc5e658d396f62e845f598d1962e2d34ada9136b19f4534b8358cd943a273c7d746978d8a1a5ac65c81b204a21bca9c8e3cacef59dc5b858c9ab5a1ebc5ef58c78616207c40c84870c79631600c9526b187045406658c18086322ac5fd1d3191562f63868b90b04b005cc1258bb8faa4e8ac5ccb2f16c2610449b8c84b16f4e9c5bb58b59a463212c59c66f2a0562c670f8358b15f207430b98a0b15b207cc5358ab8e422c92c54c1b9008928be25c8a2eb143167cc5058a7874a3e741859675103200543639614b14b57343dd9592b147007c08755c9ab922daac50c5e7229a18f2c4fcbb30f762eaac4ecb890f762e42c4dcd01179962665cd87bb1745625e5c798958e2a2ccac49cb7f0e2a2c8ac48c7071305623e2cc898eb1132084738988910e562363d08846b117316cb925889a76e38f2c43c1ef05516216452880ab107108489b4c3d81fa034c61e492585fe0fb497f84211249) (ReplayFast.packedGroup 6 0x4ab400b93a3010e29544f9858301ae26d41f386b5065e4806bde8928a1d300d4c5d9831066e206c43c883706f23acc81282d3083e1894225816d131e1604874510badd62f12874d3171daa400c61e8b6b16da2ce4793cb031c5e2d4261ecf0f2402359461e4f0f96aa2cdc8748b00987b357c9b583e7226e2c2455e8c3d2f7a23dc4a68929128a19549228287221644fa6c9c8eb0265357e7938b929143001ca0e45578e2a2e3a01acd931abe167c40e88a1006a0e9403098b51066179c9b388830aae628431e90d71e1e13244518ecaa6cf364cc5a8833006a01841d28d5f103a228443e947126ce2dec5f595bb1c3e66129b3cd93316a21f401a83a9074a4d9aa38d23328e162d601a8d5f103a20d430c98b51b260ea47499670b16b357c40e88350c32364c01a83a9316a633ec4b8bd4b16b00d46c983a51abe207441a8a0f07524d9e1bc99192ce1391658c90e516ce2cd4c5a9054806b364c6af881d006a4d9c7808e4510666282780cba11e022d32722ce451abe228440e80351b260de42cf96850d8248cc40c8c7932f606f4b634e459abe228440e9367006a39c4c448e4532ed4d9e6c998cf10664d9ac67c8a1006a45cc6c983791abe207441a8a0f306e5a145bd98d117415a16c1b91c50cae2dac5838b9b07da109cabbc19f2ff9283e40e8e71204a4ddc3e998ce806b364c1bc8d5f0b3e20744508619106a17ac2f380f10992131ccc088830c7a661c360881905ea0d8406296f9037a070c37386e509c61d8c3c8874710ee107c01a824725ba55dc96e96712d0a2ddc5a88b1f07f6080c1708a0ead0b4bfc5088a17127222941aa9684b30f612c765851d2e1a65d2cc0cd5f103a186441a936790fa4d9cc6954718b3e17ac360878510321b9406281bd2df14d9e6c98d5f0b3e20742f580f128e20e9cc1b9367000a5942a38d8370cae2dac5278ad5152a2cf45aa95c928e160decbe8ba29e3f1b8c78f84889d273a4c38a870d165d3a4e5c5870f1641364e7498d931abe207445088371c5201442cf8883275266045bd8beb20ba39cc50f8939306e66165ea995f33072d946428b32b30322846af8e2900a2207441b8d931d26220c9d499338cae2792c1bc30b306d27965b58b99160e2e8c5cd989907da109c739819f2ffa28941cd88a5164611840f889e49d27364c6af88a1103a20dc2cf887d1d261b04cb79933246620642bf947d194565ee2cf80c9018a338426597069b27364ccbd997d0cae63445bd597f84ba3712cbec65717d565ee6af881d106e38a443e94b50cae364acbcc70d16d165de2cf86c12466206463c81bd063a03240628ce10996328a6c9cd5f103a228441b8e2917422dac5cc8b3d160e0fb40cf83911b26220c5d19173084e5ff45cd4d9397422dac6af88a1103a20dc714859f10fa364cb4459758a661b8acb9d893173165c60f896409bcf163c6f3596f8d823a4296bc1eb25ad65b637e835ab2d71c3c5915969b17a2f5aa17c1f127a21b9c24d942eb2b3656458859678e1a2d4acb2c70f1665658e5ba99598cde412a8b9d95922e5657e0f883a925ae093412482e9043d64a6582871515f962961d38d8ca2e71b043c286e30dca55548b95197884e64a2877c37b070a2bfa6afcd5f16f62e845d88583314a2faca5f90ef32be2d92877d19721dd657e17f921d162d62964508d5f21de6294caf5961b2b62f52cafcbe317422ec42fa8b7b232e2d9458b8dbf8842067c07d83851bc624f449c8d3712a20494a08846300922ccc16b8dbeb14b31b443e87d30fa2605ca738e0aa1df357c5d08bb10b062f5455a8a6f16f618945a682f9314a2faca5f95b51f6a287c50e890d11ee249c32c80630d6e1ae489f80b321dd62966af8b7b169a2e845d88af5156a29bcc528be332bb2c5c16fc3e705f2160c2fa819f072244dc6cf8425084624a44988d4111ce26bc4a78ee908ca305c16f90aab2b71c345c758a5969a2ec45d08c6d10fa1f44c0b902516ca107c7178b169abf357cb38554996ba378c587407fa0be2e4c5d18b7f07da109c33798a5145e552450e88091416249c32e865b228601fa9d4c6c10f0a1b8c372955503e607ac9d459598d821e1437186e52aaa07bc0f293a8b2af555437159558e1a2e22ca9c61d1d6165465a9870d16c1653e49c88f70d6a61e2ca6c1eb18f1652eaaa9949ac1a02843af4d5f9abe195c5b59197326160dec1b863e9abf357cb2999478cae65165c98ba3167a650e5838427328345b4c9fd0451aa1357e6af9652a83b1c3c58f4d5fb27e465c32b8d5ea54b206ca0e5197874a0c2cc1b99130c7d357e1f692a5173a2a5456a8a4f327e206c4508b3d05f2357c41d83a7160e58cc6c98951129e160449688f719b24f7435b86b91116465a6afc3ed254a2e74c9f881b1142364c2c085a70b4a65046af8833283b39144374d5f93e6204ca0e92a92c6606e44a786e519b2357aca0cb3d07da5354ab29847af7a282a6c9cd930d8248cc40c8315062e27ca6c9c3ed2aca284c4e998468aaf3ab44098d9305e6155ca9c8876b27f195cc984e938d2e64fc31f9837102a0c44749806f00da1e9c31e95350dc564fea408ce310ed64f60b5993b830a028ac9cc421160164de40c9935837a1b9286dc3ed21b564c6b0d8b55160e0e14c9859338d8248ccac852a590fa409463687d10fa64a94a7694670892)) (q (ReplayFast.packedGroup 6 0x644c31f863d322214444c58348afe736443d98e73143e24e4c5a8de32e0f1c0c5ad5465a0222ddc5338aad17a22e74a6b8bad162652e45e386ad033e3ed450f8a23121a23dc4d786550b9e0c1418386a91dd212f44468d589c074cdc8748035005e0904b838ce98d821e3437184a52fe61b940e6848b2dba33a4c68994521f21ecc213946499d340445b58b6d16062ce406b839119d226344998e0307e163463c686c10dc6211c37281cd0936122cca298d1103e41fcc5498ef10324aa4a1483a7106628a427b8ef70ac247cac77c315134a63cc4cd58d1b28a40447399705143e56ec4c4892d121a66046748b01319b0f9c6d85707a66e43a412096dd2e0e2dcc52f8aa515ca2e645d497d7968a5f4616f8b0eae0f646cb6ed8e716ed4cde874802f048200d45eb8be5266e64549afc6c10f1a5d643725013833e2be45398b7d21ca2d9c6f1838501f624f449c8d3712a21954092924508be50448095337a1d20904c8c4dd99bb22f0a85fcb7729ae2eb45c58427145d257e2138e7312be44fa824d8bd17c940d680187f09b1f363c31e95550dce1bac40a87a124dd363e40985a518f1229ec208a1c805f00d487482411b1e00bc40e859f0c7e18f4c8f84fb114e03c494f80c302ca5c344268f0b1d221d8c1b0883b1c5217cc81a95ad31da41245b990bf16ed4126c7395ad209242fcc778b44a17f42fc42a8a1f143a238c4e78faf2db942fe386965ca0932c3c58898cd2fa140d65d18bd716322f7c5f28b4f1f5e51e46fb48a7903a17ac9af9706805f363c01a82412022229c81a90bf20922dcc5b58b6d299a2ddc5818b75167219bc9ac819f01ae0e447378a1f14462da44c488e3121a26bc67481270b9e1aa42458049005d42fe40f83a50616644c41d863f0c7a3a44c888ea92a620d240f886df13165f749665049a06a412421395baa093090401a903521d26514ad688a7103e40446c79049217e1aac83f8007074e5f5c41d863f0c7a206430e83152a6a1b8cc3b8c1d0f4204e428e81112e2e08541b6841f29ea289445294db0d6a45ac5a350bfab5a412421394f5143a28944528a1f29b642fc1d38006a17f160c486930f139e24344c48583000e23dc8138cef2fae0c141838ac5168e18f433784fb0b9e63443a150498b062c3c57f8b110cde1ad48245035914e207c8748d8f048264641d2830b32264b5c40c863f0d8664444ed9531018607c400a48a7848243a4453998f16f9229e8748d8f04825c1499b94f5143e289448688a5206a229c58495bb331250441f28b2503e20ea4cc648a7a1d2090401a88a72e0a4cdca7a8a1f121a40d449c9987144a22948088d8f0b0642fccc982ff1bc665645875993960250443378b1d2c4a07c41d4998d332321147ad898ab31b0d1c1a78817322218fa85fd705266e53d450f8939330e160c51288a5121a56b498b94db330242fccac86b51ed22d7acc0caff166e03ec6d95035a022535c5d68b13297240d299bcbb317ae2c645ef90e716ce1ad4cc04d8fa66e363c40e859f0c7e18f4c88991f074a0c2cb3a95311e16078c24386cab23f167c40e991f2d11363e99b8d8f103e0e9418599130c7e18f440c9911090e1b2c0df834a9b1f4044874900304826614ad6998f1ce6287c50e8939330e61046c78b5b161a378c5d34d8f9ce6287c6c7890d0b066632cc7d01116da53345bb8b0316a22dd43378f2526b1663638194bb331758e45ae598996ae2c241c284dcb30f2e4c5838de316a966165d98b7d1632439c5b3998185fe64068f68de2a66f00d41209901103a167c31f863d1c6a6604036929f029217acb8380910c324cdac80d0e9006a400c12094eb323256b485f881f074e5f5c31f863d1c6a6604036929f029206241b882f53202658e5b98b6d299a658ac80d91932026512cc0d97b109a059420a50bfb2324c5c95299452e0a42facbdc5330f4965de30c8caaaecb207c30c85eb2eca179ac8ccba3311a2df2c82c2f93203109c85fce73217e56eac73c42729b162365d98a7315722be458c8b4f05be2f92aafd1e517ad229e8748241114e207c6768837074e557aa0cc4272ff9229e8748241006a211c4c7884b1026160440788170b3e0f9441b88350be6229cc4698fb19ba05946e880932a425064c73555faabe54eac73c1a5262e0de41d592a503ca5c14ca281cb2b7607f4c8695ad1ce619bc50f8a1d144628944718939121a249c4d788a522460d4c6d985cf077e0ef481c94db16022d7c07a817731a3096c57548a7806a263c4078835106e211c42582a70b4a167c1208d210f4a318c29c8537114e02442688ee707524b32c65cba924722e9ac3fc71916d1090601a887f266609029b3c87f266535d643f8ed4848300d443f82410b3e263a258c8031eda15e2120c03510fe3b5443f8847131e212c63d879d101e16940b28837106a12c43208dd10c3a35d42ac8551048213ca952cb6b16da53345be8b0316a219bc90e50e9806a206c43c883721d24a9496183a531954a9601a887926ce4a9401a8879204a3acc8748e3d30fe3acc2ae98e6a6cf00d443c8eb3204a0b4c9b3844b03126402c5acb0f2dd71c0c5865471a8e22d52addd905167d51c65c98b3d160e4dae8b58d231ed14d9e01a8879319643a601a8eb310f24094169881b066e60c4c5d937721d2206c41b837926fa519c22494ed289a) (ReplayFast.packedGroup 6 0x206c43e8eb10be6195c41b837905f22e4cc788a95149e2b541f68b073262067c9758e9d1646197432d91bf222563c62c684bd1d893a761f689311a8224b44d7894f14221aa42328c1f0ace0b5c74e46fda6921bf42e955478f664d52874c425227d00d60178b9f0cae00bc5e98b79063e00d45c68be72a8e18940178b7928a62fbc5cf983121d163be219992ab08b2014c22516987f645a2201c7c3080534662ff8d18a9eb213ca7a5675903e59d2c76c59f322554b6344952c8533064414c5875a8de61d2abcc6c72af163263f198c8a8c70c5ca314e49904239229c8c3172721526e1aa80ff01fa526a519c391146508062a682009bff40e46ff546b872251aa96ac5ff25a93c7e3618f1eb1a3006cafe4f619ec201cab6cc84f2db11bee01e86faa527208c949529d90464a7295dc09d257543461c890d0945f17f45175171870e45c29eac82327a942ee0f890ba944f12fc513520b8056482ab89c30d2e25580e00d9602a4cb17fc932521d8b06487214cc08f05314dce2f99372a3b70c348ed4aef863e2bbac3ac31330e921d643d8874983b548460e56db80e25b6ac5ac59d0b8155b60c8956caab32074aac5579902655e2b2cc5a52cb153fe18c94fea82f165ca0b4df78c1637dab68c6871aed37a617c8de89b770bdc6dd529787264a5a2fbc5f72da160363eb980cae571694b95571590265c52aefc2f92bbd55a6ab48c48ab4b0644ad254c5861e5312a2fc82128bd518e41194629fcf20847f3537f854e4dfa9c1c59727053e7e4118f9e94bb17f452e576b8b32190a9c8c82527213f3e3648fceae0b0eccb8245258a4a5daaa12c81f28494e4e0499392a4bf149492f545990da51629c7c30d271d4abe2f092aea50311e49404d19884a066468c587f813602742324035806a00bc5358ab115e22e7c5d78b4b17c2553e16f8b14a02b1c3c5984c3b96f21c2c5bb4acbaa9e2f5201ac02f17de30ec01a98310f0e40545238acd16e62de45b694cd16722df46b7866f072627ec4fc8d41194a239c2e7953f15960bec17e8d5108622baa565c70516e2438c0e68acaaa7f10bc3e3885aa02b00bc61d803530621e1c3129453000e4054a9f8b450e0a2d0c36090e30dc6079424d84a5134a169cc2f553f8c4a0e4c86289fb13f228144fe8d41124e32944528db5039a54fc871987f305360a45eb587f872642f41f382f9084e3ed4739924f1a1a5e0c54c8200b0531c145e6553f8d5629945eb86ad0dca2f3280acb93167a2e8c80a8d6ea8a72fbc5358ab117a62e7c5d78b4b17d252b42c182f907ce109c7da8a1f143a243447b89271b661adc35c954b0cb21b44888901e806b30ec017803516e62de45b68b75167235bc4fc8ca520be2df443d87051daa2dc282fc66f1e3900d661d905f0fc600bc5f7862528a654fc5a28a3f150a2d1c59f86b50b0600d41a8937d169e001c99884270cde0884739904b143e28745128305060e24344fe89cf114a36cc2e78e1b097e12f4446800f11b224744bb81011b8a01ec0cc8257076a56f61718460a6fb21ec43a937c806b4c5c01a537d90464df46c2553fa8a600bc5f78393105627e4652953f084e3ed4acd95ccaa7f00bca9f8ba9176656ce43d87051daa2e9aa9fc2f9249e54fcc1d9002a8a700bc5f78bd3175e2d2c5ed858305f21ad43f88a1d21d256cc5f450e9805e2d2c43d93d72a4a43a29ebc87b104660a46c250e997a62f6c35a8b4b05f22ebc2c187f113225ef4494894d15e22ac453587e321d23b545e450e98caa0be41f3832f01a628f475b858314f6076c0e990ab116624744458c4d097a1a842e7505f987600bc5cf8b9917262cf46b789f9194a417c5d184272b09417e43d8cf98e0a3b545cb4c3b805e1894b298c3b0e5a417c87484270cae2f9c5d88b4d19f235ba874cbef173e2e8487483ed084e499261dc02f0fc630ecb2950f38f0a43ca874cbef173e2e845278ad517262cf41c983ed1ade0be47ab89fb1a82249c32e832d065e196c1478899116623c4468890f2f8a0374870c0ad04c1417e01787e3306e594c61d87cb20be2fbc5cf8ba1160e0fb4c98926510464f0a61dcc3b20bf10641208e038cae2d3261dcbef173e2e845278ad5152a2e4c59e8b07173653541c98da924760fb4932819f05f227ec50287730eea108c6a087f1114a19749eb858d08ca30c48898c3a84830be412044198cae2c5a120c65707ce358c5f3403596962cfcade924e805f00d4120802f1c06417c9af84192d120c2ca2944198b3e207430c883b0c7a0184754841909f1417e01a8241005e380c874905f1e4a63d487096dd30fe4384c788241006a00bc8748e0320be4384b6e8f2531ea1eccc7687192c73597459d91371609519659d916d160943868748035048200bc701905f17462df4c8690e524664384a29505f8b3e207430c85eb107618f4754905f0832435ca149337812e18fa82fc81d0d821e343728f0b018a0d840de831c9c0700d40178241266e380c792905f28ca090401a802f266e380c7928fd720bd42fe91c8b84a0bf417c85f8bd0a8cb2e1c38c8bc29faf48e47eb4f258d821e34371994b0dc9380e01a802f1c064d7c269933721d209048089465316a58e45b98b6d299a2c0c5a887b30cde3c949d55639a0225c14bf994f517322ea4a5d8b5d143e160c4869638b16b00d401783a50616))) (q (q (ReplayFast.packedGroup 6 0x11545cb807f0d821e1467598b280ff1f8c5d08e87074a207c41d807f316627940f884ef28461baa743d931174111563f18ba107da2e8c017866517263ed450e892719b2287c5278ad50c4a1b34bba962128f6210c32e852d117622cc48b845511d60fb449c8ba3084e2a545278b551d0e0bfcc7786d1077a379c0d69368806b00d45d098bb10f22e74c7d8efeaa9f0b444384035805e1a343458dbd006a3c0c5cb902f903640bcc989453874a63b4cb7502f973a0fb440d95653262285c223943b31f900d640d8c3d088e64c2013c02717a6553c35a8bdb0d5a2f243558bef16f20be45cf8baf0b062ac45788a6b006a199418f862528a60f9c345868d1dae1f5c15598e70f1a576cafa944f108e60c44f3885f17c202a483f8b632a4a1084817983d129a24a414388891b61639e32b8be6b07b30a44738f792556173c1038aeaaa9f009c5cf8baf16f2195c01a8bd30c4a0c7ca298be7307a2f845cf8baf16f22bc45358ab12a9d60f676b82f915622bc453586650fa621ecc1e8b632a4a1084729588d979a1e345ef46fb8df648224c9c99310693a765c08707174d264e08f883c836b367c5864027806a19943128027100a201c4c98aa51732297c5d48b730bea3a741f3988d17ae593c7da8659143e287448689271b66173c1df83bd08e6444436881b5203d62365b98ae514be2e64552933332553a764c996709bcb38547b4499393261ad435688050cca0c7c74e8de516da2df45b88b750bea62345bb8e6f16d233a4b29588d9aea594a6f2c9931f421ad435686ab1bca3e8cc4694a9174e2eac5d8878d21d602843ad588d93260c7c6f288051d3a1ab4403866531ce0c7c808988d31ea5b747da8e6f143e288cb1c8989121a26bc6748cef233a40e416f9958b1cf0c7cc8b8e9c9bcb264c6f28d7526ce400a6f2c31f1d3a0c7cca38de49d3b65145b549938d1a1a2c40d86b50d5a1aac3328e9d1326647c43c994b31ce2dc45ba995d2745652e5d38bab32ba5132c73c8791036639cca586b50d5a1aaccc9995d16222aa45318ae905bd65763c687d729e621c2ca5c017003600649568959006e252c16f591f93263a74b2999178cae652a4c9ce9d0d1a1a2c33293331326594ab11c80106be1fea999c87d1aea4ccc80149939036588c61e84470cae2ec458b8b6507ce264ab11c6571c153a76346868b0d5a1aac5b594d5172e36f471d8b9d1d3a588c5d04e3b903638ec61e4027806a009c5d48b990b062dcc332991f322e2f5ac8fcba90d1a1a2c0438b7317322b9452f8aa5323e64aebe88bd0b23f206c5cc8c3d083e111c5ae99059c5e2c3a952c703174d3b6e97580069b7b005c00d991e987b21f43e98870804f00d461e802716ee36f45bd99051f463b6ca0e881f16fa3e841d397df254a4e8c228855b1c22190c042837105ea3f24cb152a58322063c35f837105ea51bc28c99629db73b6c952590596ee2dac3328b0316da206c43c999516a24ba4a0e58e7863e614cb7692e932ba663a013c035187a64ac013831f311a639c3d99904ac5f005c00d8019136148063848b1c804f00d46de881b187a64ac17c8665063e652c43c884b07ca009cadd8b09033e10841c88d9f16ae3504974894f2c5d009e2c1998510f2206c17c802725d26574b1b92011b3d657617c831f1626367c49488470f1a6132013d01105f25bb441b8379004e657455e8a7d3272394c580598590f2206c18f9985175a56ec2108b5725d263faccacd0b1325661643c881b330a4ba4cc7870333272a8452d8ae105be2c32cc7d92d178d66161f390112dda6614cc6c37b33130e44580598585f2009cb75995d87ce264c5648a8905bd652e5378af517622f8c55a995cb2570c7c5ce99451b7a3a745d0591f803227ca1bec37b1b620cbc0e9837c9d3b21e440d831f1d3a4ba4cb559138f5e2e6a793c3e7164658cc6a28a7a987b00d46de8c3d16da2dec5b58d7516e23c9c5be887f063e4ccccb1931725d6638a793cb7b10361a2c34693a3242a107c2238f26a8e31b0471dc78529e530f601a94711b7a199461e8e3ab03b2d4cb28c70716b538ee17c831f1bca001c43f92eb330a212c7d583e5143e289447b88a50b06662261ec03528e236f440d868b0d1a21f461e8d751c7530f601a8dbd187a51c28c6d8ab174d30f643e868d0d16206c71d881b05f20f9c61e944d1612485420f90d0987b0be443e83e70b0630f4b288b29161a48048c65651a9ee24a418f93330e126072a7bc3e705f2367c53d8afc987b206c43e883706f2189497583e705f20c7cbde894d1252430c6cf9939187938ee17c8b171c160f9c86887d31c751ffe14f87fea8e336f45d08d75172e21fc18f8e9d25d653da74ed61b28e136f6b2899130cae3a743328b9d2c4636f2c8dc53705e5588e346868b10360c7c3329011160e64c40cf8703172e1b0483f8f972c4627ccc8d96cd2e061d8c71fc6a91c7e4bfab11c019062a53b4b118818b23727cc24d801b28ce41bc10a83a706d936f65ce83ed2aca2e6c5088a15142e1ebc49689af114a31c412d8257152a293c8088b070722067c6de90c33233460c3544e9d907e3a74b2959138cae0be4332862517462b545c98a4f1f6a4c9c213852d0cba287c50e88f719b2249c2c0858f29c6450c09488b30c8623ac2ad813302da1a6ac79c7630ff53a7618f99470cca) (ReplayFast.packedGroup 6 0x2f4c61f8d91202a208cc7d81f1074659044c588451c763b5c433943a9c771bac2528d8e9b232de45b182ff175e160cc808b1499d3093412482c3043d30fe01a802716961acc5f3947517ed2a6e0cf83851bc624d401246b3806a3c522b6d07d166108c63608f5080ff02843724035805e19940138625006a201403f8aa51732297c5728ba916e62d142fa823117a215b47d08bd71dbe3ed450f8a1d144a24e44868927114a36cc2e786550cb203c42398ce716ba03f43598bc31fae2cac0ff8a7911220fa445b46b38d6648b444888b311de0fa43688ef08adb2d1461f966a80ff00d401386ad0d6a01fc59c8b7116ea4d7cb29423590f24b0a03fc0350d6a1ab44038805005e199401382350ada3e8476f8a9b00fe33a49af94d517562f7cb258a1f121a36cc0788ce71fae653a674cfa11dbe19945cb8ba7178e2f34adc8fb5145e287c5c2890d1b6603c4673901280ff00bc332888300fe59bc67688070cae2fac5b2921d162d2a6e5a78b3d1c0640a45a38ce91e4915b611a802f0d161a342b68a9b187f21e496198fb20052a6e017868d0d161994b3786ab153630fc6c8881b074a0c2cac7907f0b4a572c0418447317d364640285f50cae2d94a548b16987f36f48178ba095371ab44538b968adb206c35a86ab167a40a45a38d950cae2d3443c995c846b1ab4355802f0cca08d47d08edf0ada62ec03f88a72cde2a6c1d2830b238e4b5c9e8821895371ab445386b5100e20143558a9b19d65c142fa865714de2bd455a8beb16ca2ccc7da8a270706399450f4a9b8ec61e145ee932717bd229e32b8bca8adb2cf47018d75205108d635a802f0cca1a2c3469333046a3bfc43e881b1c021ad4355856d114e2eac71d944c914f3ac42f988050d56229c71d8b5f29522c42453d2bf29524ab22b6c6ad100e1aac8018bcb16b62ca4b7087cb190a0a4c49b42358d5640a45a38e3b1b2900d60178665004e00d45cc8ba916e62d142c182351f422f5c76f8fb5143e28744868db301e2339cc138b5c846b08d45e88b99168a2dcc017866510361a2c34680870ada0e94223943b22b2471c595942d05a20b84438887917aa0fb49b18a17114a28b4587456d9752160c2fa8b5d29522c3a11acb4504632e64c5d966a806b00bc3328027006a2db459c8b6b0ada08c45bb82351f422df476f87b319ce03c46488db2846b207c017868b0d1a4e8c22391c705a208d4438456d96da2dac2fa94cd005e19945a8823116ee15b45be87b3085a216c50f890d1b4a2c0a2b6c23116ee15b458f871b16e2594c43c98fa8adb206c1d48837046b21e4b294231b176594a01ac02f004e00d41188c3f1f423b7c2b68235167e2eb41d28ce7031e474c3818ba725ae2a6a11ac02f187e3e8476f8235000e471c6738219003a3e5a11ac231187e00bc7d08edf114e207c1d38e11046a339c0c791d3153754840c78fa123a6156c0428642846b3e8476f881f074e38442c18665169e109cbd38a2f0bea287c5118b3b121a26bc6d985cf15fe03c4259819f06da0dc43548815062e159c3818a9b31ea126c27982350dcd229e5a48be519ce109c6a880f1143e24346d9456d804e00d41188c3f005e19942b68b3f17662eb45ab9745143e24e46428b251fae36422b6d677004e00bc01a8231187e4a942c1856d2e0a199431285f5114e4d7cb74956131925d145138a1f143a288c5128939121a273c4d788a530f236cc8ce85cf207219546b284bd2e8e3e3ca4d94f0ae8f0c1c1828891111625d432c97471b895ba65f2987b1c3e5d12b3bc027005e00d41188c3f254a229c7ebc3a9005e3e840f892d7043e091492882ef068e0a8440a8cea914f009c0178035046230fc33288a71fae404e2fa84d32fe6404c58c48a797ca229cba252a58b0619945a79317201a5e9a2b6cc3f0ada00ba61fc231005e4a9461f533d888e50ea952c665103621e4952933d10f233b299ec66510361a2c3468879254a2d2499e870f16354a96b3b8b3f175a63ec9525677acee63ec70085f50b0662e4b8394a92c6d59de2fa8583166e588657f94a99b4a38546f14c3f805e1a34345881b046230fc32b8b4d1c162f8c223943b32c951eecb798aca6c70fb497f95650eee65bca65533d90364bac1d38e5790ce596c10a836d06de0c5c0884c3f8cae2d345b28bb10bea2f8c58b8dbf1c812796381967688ab48f45844231805e199422a8231317621fc5a78b3f2f4e160c0038a1f25d64c5c47b42319f423b7c3328e030ada339c078818f23a615542b1823117622facada933d00c508c667391c70616207c1d294a90b0603c441d85f30ba2466c4c881b919b2086497f82311cad15b633290110cae2ec45f58c3f16c9115601786650d161a3422a98bb167e4d8c6ca85f51d0e2cdc4f88afe88ab380c017868b0d1a3bfc43e881b1c021994808883706f211545d88b3316ca2c5c2c1856d19091156345868d1dfe21f440d8e01109e199422a8c3d2dd2005c00c9857257e256401b894b13ca513222ac41f28b2112c16298f308a93bfe74391d300ca322a743c81b088e30f24f2c2ff1ca5115697f8a1108aa24e42c1962688ab284450b88f7114a642a01ac02f0cca009c59e80351f422e8c7da8a1f00fe62ec76f8f03172e11541d2830b238e339c96b821903e2466a22ac939330d01fe5d0807f110633b4c98407f8c4a)) (q (ReplayFast.packedGroup 6 0x307c50a8a17135e2294a2486a8a43b56ac1d397dea1e32e843b1876717361b049418f71243a404eb3b8dbc939321e49fa4225967a2e746ba8ba11cca2e8c33782251422287c60f8cf30daa1d8c5aa98992d9a207c360933320fe5b1a112cb9d1cca35d45d083fb125a08943d698990d821e14879922f0dca1d643ad8dbd039a3d446d885a72b562d52112c9c3121a24b45ce8e65174619bc6ba8ba107f62a5456a8a4f0daa28745118a2519b226bc4528c1f0cba196c4e48b23071e1c545839011033e46fc5168f750d523ddc16c8225086237fcc2285418a821c024e4cb9d1aea2e847328ba30daa287466c865b0cba307c4968ad5149e1b34414822121e230c480989c90bfa1caa878c76307f60a3c3ba8db117362d5436096cd103e41fc37281e513e5404e11089c3121a19bc54a8ad5149e20a461888bb116627244eb872b0f0212e49d68d2d0baa379c0fe80f1040e381c5aa4e6590365b2c43e9377243a36f43469024832f065c98f819721e2572c41480271cca404c5e68bc3297a63545e39747174e4c3c50f93592756216c5e28b5b083e207c18983a729463844952837106de14444c1964d2fe54c3e5d386590bea160c5708aa114b62f0c49c890d1b66173c07884bf097a526c5ad881f06260e9c1b8841f161a216c1c8819f261e289432a9205114a118a809c1972f9e404ac59c5112f2e4c044fa57cf9cca43c4be798b931662beac5fc1990d5162ce38c8bd70cde20a401398bf143e4d645e78b0f30f203ec0788b5d22fe62cac5fc2210bea2b9452f9147161d62e638197ceb1670c4c1d38e07254a0dc41678213008a62b621f9568b0f317d46fb91a3218d381e40f83131c0d5f3e0cb8bd12f9e64b2c13c19f0a5637fac01c41f2d56207c18994a3254a1e4c28897972602008abe7c19721e23994a5c86590bea2f445f297cf12a226ac50f905f17b248e40cb90f129722f445f2953f155a299cae58829004e134cc01885b0f8a2c4c0cf8f750a560fdc6ff5803883e5aac40f8313074e528c1b8836f0a22593408897f3842a55a2be7c2210bea2bb45338583121a4eb48a38b12a9370bdc216837b29355bb69d5885b16aa107c40f8313074e528c95283711c2214449808042a1e3572c0cb90f117862e5c5d38b43178e5bb4ba3c70f16515bb643c92eb16b65bb458650f1832e4754ae5819721e15c2e706907ea1e343c4809514791c624b451950f1a1e2451c3818afb10f24bac5ae8b0f2ddb38bccca841f0cca40928a3c87917a2212c1f2992d10364bac5b08b132dda38bc3329146a05f40bc72055cb832e572c72056e9888a59daae5d5cb2995585e9b194f1ac2e59dcc129283a9e20c6c0a39282acef0514b4e9560ac2f110ca7e84450036637aae5c1972c1e59c4381966caac3023c34698392a471464b8554f18fae09c4c0686c728a714643b053638a2e1f5463b9522a43b110cc01502f8cae583a809d7cf17513996b0781979052009c0cb85b390fe4b120cbc5b3032e39948178bcb17422ec4a5f86590b062f5435685f515ea2ad45378beb0a7a024c0488829004e1894809881f06261954ab4907d20ba2f74429904b143e287417d82fd121a273c90e502facde195c817507d8a2e1f349528c77011940be73294af032e20a40138b99172e1ab481793630a2e1f3440f831318ee4a94980808c832f16cc41480271cca065c7d0869b0316063c0c88e6720fa2fac5ea8bcb0d5a404a733c81f06260dc47338376a0fb52bcb37865717322e5c356907d2d3a4d8c40f831306e20ddc1d38218a6c70fec54a8ad5149e2d5417b8cf3085a4c44640865d143e16342c7892d06f9065e0cb85b39c062cf20cbce65032e16cc5e54d5786f624e44868f7925560d54b0b85ce8b672e845d894bf0cb22f543568beb1052009c809881f062631242d98a1f20be2f7499992a513d516ce6248ba10caa0c4c40f86ad176217d42c18af5156a29bc4c4892d121a473c47b80630b9e0bf407884bd111622cc13e972913d65cd41b883791aae16ccafd41978cae065a999c85710a6107c3d68fe0a6230bdc216837b3239065e73294af1052009c5c98b99172e1ab48178197103e0c4c9529311143a336460f876318925b1cbcd8273087e5aba988cd510daa107c3d68c491fc227ca952c6c72621065e5c9866f16aa0bdc679842d143e065c624923311ee1d8cb6385811fae5e6a732c829004e206cb65887d26ee3994346900e9ccb21f4b659025088a39947054197832e307a90ec5cf097a22444ba88b70a0a1dc439c507da996195c817d89917360fec36a8d291bb5362e6c58ba89d3b3a745d4501397622f545d08b6514de2ad457a94bf085a0dec17b8e52a01f382c32b8dbc9faf051431f4f518a3209cc0444e6590fa5b2c81294fd088a005c00d96c69c772d4490b8b029b231b0467546b3903e514a129c2ff201d00d64f88b14804f00d40138b4b16f22f4c5cf86b304a61ab435a865717922f6c9af8be684a72ebc5f494ad17a62e7c2c18bef084e3ed450e8a1f121a173c6d98659144a22943128252878307c4cc8884c84a712f44938b9f0b062ac45788a6b0caa1fc418383051116224445988ef07d21b441e0827f04a611840cc8aea987f07c496b8ce88d6700d40138b4b17a61acc35686b517922f6c9af951c8d6700d40138b4b173e1acc5f3947517c2) (q (ReplayFast.packedGroup 6 0xc4c4578bcf26b2287c5108a23144a26244868e7b135e22946d9865501e224044b292050b620aac21783130d4e0de44c6837306e250b421f95ab0d8655a402246a788ba118c1f286a71a2621324c6c379071e0dcc1098b2a92cb03e45874901ad3e3ba22d8c5f50b06173c32c8ae5154a297c84b920511861dac46d89690fda16c42b785b52312130a457c6c10f1a228c3ad8273285905d64148027032e05d43958225115e195c480496380ca006c8e992bf25a63ad2480c81b0f5a24045f196cb10fa31b49bb868d1c1524063d687af10362d345ee86c112022d9458b80fb1c5e4924c3c49018626110483f92a51fc227aa457c2250bea195c4148027032e05d439587ad044a160c5a698d717d652fc82e86c10f0a43cc91787590eb6382c7a885a72b562d9417b8e6d162d1cae3d68d75139222bc5f295ad0d821e3439548af93921eb436687af0f666324c4686c10e571caccab87588e571e3436086ff8dc612949fc446fa3c609da115c3ab106d05d64148027032e08ac4e48175044a195ccb29012845708ac50f846f0daa2d3a237c225045611bc50f86d532f912561fd8fb688df05d41158a1f044a065c414802708de17d44d589510e1e2cd451d8a8115fa19bc3f5417582ea08940cb8829004e12544e48e02892b05d41158a1f032e20a40138b4f0cde417c42d8b47085a1b0490e8b3682eb065c1158a1f044a20a4013817509a61c3424a86ff0b9a372237fc81b0c3a20ec75883a716c11256386846f092a195ca5f44958cae214c5f5446f9aea2f94a5c905f10b6600c5ec4175844a08ac4d58951032e20a40138175139211bc2e6841888df27242fa846f131a23a432b896288df272440d82210d9a11bc332865716ca11041d39357243a312470886c3008911be24a841882eb08ac50f89ab12a208940cb8829004e11bc2e6819f0722035c11085f50b061b3441486ff130a263447388e9233a3ba46fb8175024e03c404c804d115222bc1b489cb0e560b6c231841f085e2d9c40f8cf48b9b067c1c880d70bea160c07d802530f2237c61488e70b9a174a37fc2210d9a1254332866f18922d9c40f8313074e5f7c90e8c5d0d86276a24ac65508da17d432c8cef033e0e4406b9879207200ec07a8495024e4c4437f8e8f2311125647088df1a82239c8c48495205a259417d929100bd1bfe0269311115222ac00684bd0d6e2404618870107ee06bc10545cd8dee17349a4454997d652fc9d5446f963219bc82f885b162210b4360921d160108ae4868225032e20a4013822b0dfe11bc5a78db301e21c3c58d9981103e0c4c1d38e07243a0dc410a82130d8610fcab489a488df08ac386870f044a1bfc48688e31312160c0cb86cd0bea11bc59a866f0b9e12f4b1b80d70722067c23681270caa4c42237c2250bea08ac386870f0dfe270c48688e31312065c3668829004e15249b980d70722067c6fb846d024e19540789311097a11bc8c487010cde4c3a9b9cb19160236cc40f8313074e487407883710d861b1421e843f2ad2266a2a4c583121a17d48ce82f706f64dcc57c854916314dce48689390cde482437b85cea6230134bfb84948dff08ac4868225032e20a4013881b0dfe2b14542870f0e1a2c6c57f8549166e0c4c22083a7243a0dc441d970d26e631222a4c19f0bea243449c88e30b0643bc07d92170ba6152409286710dee01341ac88a908520da237fc829004e065c4e4822b11c6089437f85f50e1e2ccc4b1c81b162e035c1c88df7303e03c41898441074e0dc237fc657044908ae112819704562d246ba8e0284571bfc1128657032e08944b187150b0624342fa919d131233bc1c7892d11c61b349888d751626534cc3494b904554c462c1890d0bea46744c48cef071e24b44718063297e2c5cafd822b81ea462406b819f0caa1254093895d0456222c17d8e2492c717d448689890b061b3441493111aea534ca5c8962a62317d448689890b0652fcafd8963a75a462432a872b092a258c4e5530f96ce07f470346ff844a065c41480271392285437f86572027206c5f196cb10fa4ddc41b8e0b0d1a0eacc0b8c6c9b93206c58996cb10fa4ddc4a992ac942b206c50a46fb85ee0dec37d9310942b2d24b65887d26ee36544a9c68d0f6b111443946ff91c6404432b8be3162e21f406b839125d6607a112c1971052009c5cc8b3d044a1bfc4a88a11143e254c3d787b50f662e6c5d186c113922e841fd865d0cb61c3c5918a9515aa293c583921d0722067c7ba8b5508ca10ac9024953844a2cf436a8ba3103627245d083fb2d422e6c9418b071eea107c03590128dff20a401381971732089459e8939121a254c3d787b317362e8c360870f1646404440d87ad160e0e4490e8b550dfe0bdc9248c448dff2c1c5aa82f718061bfc6e44953925a20a40138197173208944a98a15202220a40138b9917461c3c591930f144a229451189af0cde2cf454a8a4f160e1fae1c8819f0d521fac232846307ee0fe421897e6a61f19bc9ac96ed173543c6591838f16aa5bfc17b9208942b2e8c3f18b3d1742220c1fd86d5143a289466c88a5183e55943b186c10dca07346d88b5525d658ca4a9c225167a2a5456a8a4f13922e848788a150cda19c45838391033e254c32e865b2409254e1fd846512a639ec34f87ec942b27248788ba107f640445838391033e) (ReplayFast.packedGroup 6 0x9c18688190b4e1494b0b92a524325d3a359c5251052009c0ba86b3101a204c36386c91cca220cb078e0124e7195ca605253828e0c3496c83410a2203347de8644a4933a640fb82a31b593996186840b1cca5fb47a680450116022402193129ccb343c3c98f608d671494414802702ea1acc732902ea483195c7204e6584e60074186840b25ce53141f0813f184e4bd4acb97c88d6720a40138175061a1524359924124920d34c8883e11a1209ac13884531cca55b2924d2d9080e144473292290b4e051c6328645012a5a4a920c829004e0c3492081f71d320a94151959707b549064148027061a07b473292290b4e051c63290fb012a1a6cb498f532427144496c4c6598ca1eaa87dc5a7229d399628c85a51cca1eac29c92330d7e42567e3869a9ccb169428c8e2c8d670c342a4840b2586399494d8347105e644440c92a50d6633da732c30d0a9239940fb82a52b2e3d32732c40b061a0ea40f683491a1e64443c98f6119ee1694359d51b2ada114a2a4c81f20fe4a9402298c08a4b20a40138175061a065c292881b0a923994b65887d32a64ddc35990950d861b148ec801721f547663469838a1f71b143619212a12b0c3440c902d0b4a38bc80980730a3a006409f868d0c8138be3cc8ef88d6721f4758881b254a08c43e594a123b115262928829004e05d435985491c5e43ec84a472b8e562e6284ac6c50d86204c414802702ea206c920924924a6425403893011892156c28e52538d8620a401392db1076187462484a51f761bac29b92cca493051c40d830d075220dc624868b0d1a219c00b83e305820b2412252418d8a1b0c0208045245e0ea412450fb9c5e1b1440985491052009c0ba85250d6607c487d922f8d8a1b0c90ec02313021c3c4cb50fb83e620a4013830d028e3124b89868d068a630a717c829004e05d429286b3032e206c18689e11032169c71781eb21f53d6e0378f5aa1f71b9437385392e023d6e03687a69c5f169c2d2802313021c3cba745499052009c0ba85250d660c341d2844126ae339c2a486c30d8a5c34b0a81472db649cc1f1454982ea20a42a480268d67206c18686c1250625944f086b3043a38bc747c6c1061a07acbe94e2f861a228c2d386c113c24a9492980228d671b042a4c3a525ae1aca292c829004e05d40cb830d0a4a15247178f5b1d1e204c36186c521f6051c84a91e30f3607cc203956d2b4e55a287dc6c50d861a7a84ac30d1892051c7de971306820332747d02d1d1e00840f58c3900de102409f93891a1209b422980910a3a53ba747d02d1d1e404a816c06d03e630e2809d2d900e604fcb894f5b82ea14942a48829004e065c96b8f5b1d1e2034361883b0c3a344c252857703e24b347dd8c49008d3d6e18692d925b60d240f98f51b2225c4a747c7991d1d3ad638a8b529d1f1b8c298849f26021a7a717c829004e0c341d2881f25ae20ec35986c30c3a344c0f881f30dbe013c00a80852e1a5c4c62492d91f76380e2bb84f29a274b6c67ac7991eb51ace40f83a5061a2784ad5907f002a169402145498a4a20a40138175032e0c344418ced0d6652dc2a4872bb2d62e72359c3a913c2203441b45498a922632292c829004e05d418686c10d6614941188785245e1b940f5872b2f124b64abd84531ea660e2395c4a50a22127c98089f313de276c4d889970b0610b4517452582ea20a4013830d0d8227840cb86b30a4a1cac407898d13c65e2420f8549173a2e8c5918b070cde43eca0849e99a460d624f1c6c10f1e144471649e187524f422a4c5832cd6195cc6b94bf0a92287c4869217162d2636b778b648e57228c95285a70d3f5b1c4f545258d820c340f582732e5e1e44112c78f2711065e4e48197044a102c6878cdd0f421e8c09f938919ee476c1368453032202446e84225832e102c1d292d71a1e337409f91da832f1e3468741759052009c0cb8175044a2724b37422582ea59bc0ba8bb3032e2e4c59f8ba915322b645298829004e0ecc3958225085a0bdc1bd852517561ad46d38a1f143a2894496893921a6273c52088a5147a4aac1438209040e224448988b70b63097c29445258f1a0fc4b6698b327ed08960ba81971052009c5d4872b167e2d5c808881f1aea2eb45d98ba917262a6456c8a531052009c32a8659044a2eac2d8898d0cea19cc34f86a1240a149460b842f1b4e28845128e7b114a1fb492084608a4b199462486a10d3e262435a8a9915b2294c3128947215609f41fb876b2e521fb44fa89e113d206944e788a521ea3ebc23288f70a4a0c8c2da498da02226324e5c70d1701263678e8a25114a288c4d78a9914a61fac58445b18cb219544f18a1f1e3a369c33a86730d3e10bc60b920521561dac3f64225862626320bac1971052009c1128175168a16c44e4967092cb1b0494188af088a021c34587d5146a145c437876118ee50b484a48afa50601acb3b80868b6320a40138bd70b6259c43d68d752b5a1b043c689650eb116c6b388bd71aea2f444578b5d22fe16c418987d9131b1b043c692a520fe5a544b2c51127f122be33786590bea160cbf2842d05ee0dec50f8a21144628944968939121a39ec4d788a51ef24aac1aa8655050e03f445782db85b61a9a457cae514be22dc2e78aa5212e12ec77488910d4e11640d345b18cde19642fa8ae5154a297c2c18b5d22fe))))) (q (q (q (ReplayFast.packedGroup 6 0x335e66b89392791335e59b8b5f16ba2c0478e8cd71c493a7e2cf984b0bd5342e0cb82e502ea167c7538d0b1732293c54a8b3d173a2e8cc4c8b55085a21545118a25135e229474f85f30c325a2458386650fd5342e0ba859f103a206418d8ea7032e342c96780ed26b21a24051922906360c6490e53598c325a22967cd0b02ea167c753819725230eac4494d0b82ea167c40e881906363a9c0cb8e9f0c3203b468596890d12028c914d22919ba103c96752298dc6213424f93f69a17014418d831905ea4e3c969804513b6022c4cd842d287e43444198d0a9d3f167c40e881906360c6475388351f8a03b463286890146043c2f684770dc6337442292ce98cb167c2f385eb08fe152604b864485cb05d440e859f05ca0c347ce88a310324a9473292292f22051c34f8ce10d123a7c00b928704e236b496c84070a2231943ae42e58a92583c32b82e49d3f10f421f960293c70b1c125457d854e1072172c54902ea0b94a6089e3102a4a440a3857d19c20f84bc78e9ea5231b24363929093c720742cf881913c60c6c18c92919302265c384898285cb152472082e5095f5fec42342e582ea49cc2a4881d0b3e0b9440a86c70d9212bc30c8fc5028e15f46d68e9f07ba09c434484528afb4a449fb44af82ea152417286c90d8e20742cf8051095e4dcc4198fc5028e33842be8ebb26b217b42f38dad031e09c48e953738d921b1c40a9273259a051c670857d26b236b474f83dd13fe27dc344948f04854d669fb88452ed94b36022808b287d0b96939881d0b3e206418c8e2d106618640288ce913fe07ec03687952b460b949e085172e5a092a939c81d06263a141d392a50d92490453b8147021610fc670808306e54906021804506e538b62cf831906363f144f1c5192d9a4424613454982ea1b04742854913c62e6459e8b9d17422e8c5aa87b307f610b442a8c81160d278e32b854902ea167c40e88a306360c644f585190d8238b44f186428a9315248f4c78d27f1425624f86e29c43388442a4e278a2e548432146b39c4e3c722a4c5490d65278e09f91d08d671b043c7851113c65484b4945498f1e5e5a184c81b2d9621f49bb8953289905d618481752cdd14960f894c282eb0c24414802702ea62ec0cb99268613149418494f9061214940ba86b3317649ca184c52502ea1accc5d8549200620a4013830d114e0c245cc8a4f15aa2e5c5d1989917362e8436a876d143e287432d865d137633644e7870710865dd48f483e5116e530c4b081cd118f11ac36c48a7903621f4700430982ea1accc5d967102ea1accc5d85490612149441480270766189480188a70cae17d42c18a6f17d652fc55a8bdd16ca33cc82e8a272096287c50e890d139e19542e78739097a14145798974914f17d445388c70cae17d42c18a6f17d652fc57a8ab517ba33cc82587710ede287c50e890d0b9e19649d743098d6605d4c5d96710c4a20a401383b302ea14942a486b331760d44975887d103e32ac2f988c720060c7c32b858314de2faca5f8ab517ba4174825905f143e287448689cf1b66173c39d80b5097a06cc18448c7914e400c18f86570b0629bc5f594bf15ea2f7482e8a2710a6412c3b8876f143e287448689cf1b66173c32c80b5097a22dc45988c712e206cc6e24afba482425457d8bc2a12b4254920cbc7325a2f4284ac7031f275d1c5e146b38d661494b0746b39052009c0ba85250d663e4c920502f860622427c9c40b25091ace292902f0d661494414802702ea102ca6292532abe149435981751052009c20594c51f2619bc2a494f90bea494c010801d061a343c69092f503ce06ec9c4997b25ce14e429b841f29de114c84a8093143e13444869359259a13c27c9c6b302ea20a4013840b074a207cc768f928d671494359902e9f370d141f04f518cde5d12359c5490a4a20a40138175061a102c3598e0d1ea23e6a84ac66f21293d462a48829004e05d4205830d0752530c1a481ed1ea14d662c185cf1e6252ca359c829004e05d42058549061a1acc2d381471b5a2064b8991db052e212441783468d6720a4013817508161524292830d0d663e6e7cd813f25ea07dc1528d0ea4a72f0cba38bc6a12b56b442d4f9b861a5c4c1f0807100da3a64b8046b39052009c205830d298607b480997131a1e14e429981450d6618f484a8f9a8d671694a4b942c8a9320a40138175061a1accc5d8f810a92206c941887d1a2a4a949bb868d2493005c909d6c71c153e0618686c904e64d64a4987cd003205141f097cb25b115260ba86b3317620a4013830d0a9220347c0869f1f421acc414802702ea0c34c5d8549101a3e04ab4869f03223a5c98050fb91ce662a34fc14710263a7c90986448a9305d435985251052009c186854926b243ec34f801f0b4e051cab4924926e6494cab68d08a6e74b6c948c511260143ee414802702ea1acc9ac830d0a920ea4b8d869f0b4e55a487d94c325b61e2428896c0a1f70c3494883451ea643ea948c1470b4e03347de8c488d3f20a401381750d664d64186854931763e0434f880f25214d663e7827129254a4628c81750d6620a401386bf25214c4e0cf8b18a523006c229982d00de5e227c0d2a520fa022c044900e8d67149441480270d664a0cb0b9363261e55849488017010e1c0c7c0530fa5060064a7e9676a5231acc40d81751052) (ReplayFast.packedGroup 6 0x2c5c5a68e0b05ee4aac1748e2503fa07341234fb18c32207411888a3093656720cbc17501de35d4172805132be065c2d5ca5f154a2b945cc96a916ba2c3c5a288a117a9065e0ba80ef1aea0b94028995f0c0e3ec40cb8a1f143a288c51289af114a5a2433285aa8c0f181c5bf860b1609181e3038611160d16ae49c85aaa2d3167c8b4419781de05d47d88196a2d3179c2f5914d0a913ec640e859f0d8208c43c295552d86190a450c2f722d116ae81c97392e3e263421685ab160e2e8459e83fb1ee916ae47190ef224610b435a865714822c5c5a6819f05ee4aac6d590d324e2306a0cbc0ef1aea16ac33281968b573c74b8f42e5903a0c4c1d38e851d361b0c3629241315a29da077c2e52ac60b94450817501de00bc3329607143e288c5128939135e22947808fb10b5638a41bc941d084e60d43878afd265f182c0cf932ea52313dc27a853505e53ec6b278b2b28222c3a780d87d16ed16ae6c682e5914203bc017866502ea20747808619195663dc9489607144a229417285ab31e90b9607788a102ea3c0430c881d19564a4401786651c5220d41bc82e5110516aea2491a685cb581c51288a5144626bc50e8927143e63dc3128fb1234e16ac17251a7ab922c1c59e916b16d516ae4969317234e182c5818aff16220f9c82585ab065d469e8d386592072238c8918939262e067c29586a90ad65064213916d1e1e118c5429271240950664719123151a1fac59c51a791c6448c49c931716062bfc53e8b011622109c1f38ef11fda36ec32c90d320961b4405c8207203d3ec687581cd07e20f9498b8a1f144a24b4452832d1e4f2ce426e8afe9e033c9c0ba881d01de00bc33288a100a2411c441948f106e60dc1bc8f012e8a5a1450f8a1d144a1b044968cd9114a49e4b298c87234e307a793c0ef005e19944508f270be63ec4a8f94531f06641c91c960528322e1aa29cbc331aa2f1ca298b0c9f630144792948f1f61525e4d79388a9272c1c1c28b54a91f0ea461f4f27914205d4077802f0cca2074793883b07523ec6c7b92911f622894452948f160e2d5459e8b6b033e36daa47c2e50e1a58e45b44f2781de3c944508175103a32ac7935453970a5824a0cc19f0ade3d9a793cf2725232df4872990d17453c9ec7b8f2717322d543d998f89e4f63d491c82e4999b335c59e48a182ea20744508883199a523a450c0ef02ea20747939291291e1864a29953b11420de441d48a1adba22845cc8b9b160e2cf45b5819f07ce5062450c8a105c9339e6738c8aa91f4a446c65453874a224a948c175103a4a4430c8d2aa5230e9c0ba80ef005e1a2434292910bbe0144a294ce78106339aa29d42d042a37541b6542d80ca50fa7e5c4870c853c9e0ba80ef005e1a1440e859f1f961864695942d314e54ec0778175103a3f2c30c8d2b0b3e00bc342942d314e5b74c7a9453167a3c9c5b5545382ea20747e5861901de00bc695859f0d0a50b4c5396dd31ea512638182e4a85b167c360878d1e1641fcb4983150a323f127e5c0ef02ea20742cf8f251f96629c93fd8eb31e93f2e0ba80ef005e1a24342881d074e4a4468bc5df2f4a0dcc1b68815062a0c5c22882cb05a6514c04542e5ac9e2c3c5a2913716e503be0ba8d170c3203bc6c64197ad1205d2077c2e5032e05d468b8619208e03bca588883103a20dc1d4927f0cca5d1450e8cd9285a3f2c5d0542dacd659b43869738a4ff05d468b8619208e5a24077c31302ea345c30c85f3032e220c172881d0b3e3a1436186c524fe042c9748015074a03ba967c60b228d3f2e8ff83fb2ac9345e0cb88831a2e05d20cbc2e502ea20742cf81972f6e4b3c7e553afa4724dca9c4d86f0dde1aa29b9cbc7178a2c345c2819f0ade3532967c1750c32411a7e5c2e5032e05d440e92cf266e199457d91e104425b6450f8a23144a238c49689af114a32acb0793731f96134c9c4870315da299c5a48a3316254e2652f8ae5161e2d14519c60b14654dce52d8aa1178e2d0c586860b0fd54cde2cf93370bd54b3e0cb82e50fb205d440e859f06263a9c94892cf21e210f455f85e302ea013c2cf8ea726b235fa55fcabf038a0dda9acc4f508fa37b2967c59f1d4e0c4c40e94dd09063f140e281c9259e1324b9a973307b60a7c0d052cf903a6282948c175103a34aa878c6850d120064a964e9b862610f474d4e9f979e1c245964dc786f60e0c58d4d0b909a14ec9fb4cd786f6371a0cbc2e502ea20742cf81971a16205436186c5259e3f1466b8b99167a2e8cc4c8e9f0cca1a1434488531b7a287c5128939114a4a4491490f0a523207474f8685167a2c1c9488b55085a4c047ba851d07ca1e8442652cf9a161b143618815032e0b940ba881d0b3e17cc30c927f01df051c2cf8c4926021a142ef851d019a01bc0775291874e29dc21e98aca4ff26d401189db132e02340458089133626c4903819f0ade19946a6c6a91a9a3c7266bcd0b0d8a1b0c40a819702ea20742cf8fc51d3e1a14344801719ae48a4948524d81ae49fa914c1470b3e042c21e80cd07ba05a40774cd782ea20741728d0b0d86167c3628fc51d3e1a143328815032e20ec1bc83a7260249340a39301109a3b2c1f2840f0dd603bc0e680cd01e2335c5a78b67163236c490ecd491bed335eb6c8a1f11c6335c90e82f7168a2d1c57f842d2aed487659b8df71601)) (q (ReplayFast.packedGroup 6 0x474ca295639874e3a6ab1bc3192e660f6c1f1829f2e7557de00d8019002e352cafb8086ac67102c4255617809e13e2b07c30d25b25d043d3560997a2580c5ec56058e1e2cb2b01c6b50e7557ee286853aabef1c3c011500d85ee4032ae5c6cb2b55567636186c50115485e2c19216ab2f2d14b518bceaafb1b0c362808c983b362460e849b011955ee40f8d2a999f0c6c6675577a0de126c04555658f663882aafc3e51a53215c6948842aa7710b47ed552d854a07eaa91d4d32e4618faa8cc80f0c7d53e60478093059a325c1f183db048e04fcb8754ef823e2d3aa72d81d16b9534e624826d04c65ca404541758626207cad592f50d86051c0ba9300a90f58bc04387151a955076028941ca8e71b0413591d10ebd514e189881f074e381c0418370a83b523c6c641758a3a478c0ba53cba4e61b8c29980729a5f0bdc69753a9961e5bac5895367839207141f19361810a0dda9acc70d17c94bd68a383132b561b0cb869472a4ff01a422f52738dce0a9437150d7abce2d72756ca0f028a3124b4e8088941f023c048952282eb01bc20e402f82ea167c40e80eb0d0e00bc5078619299e17ac2638da110fa3ab46278c491a2e451c750810f0c322074695804f21ad283e0ba881d01d61a1c939887d141e20d2627c091189e1114b3b9480a4e7411c0ba80eb0d0e00bcb44859f103a451c34395ab18925c543618046a17f42fc5c3522980de01b43d55201903a4cda8d3d899173141f65318aa915d230ca722ca5b15422b846194d17808e010c2f84ce7932e008c38689b099c30dfc712469fa442021a2efc4512cb503be1748215049503ae075802f0cca03bc0ba869f3176177c6708e4519ce345c5eb8b2b161e2dcca818bd49a2f345c83e51739c3e3eaa83ec04f1c5264ccc4b4e45903a59c483e86191076345e1bc990922e6345c7228b7c9a2f59c41bc8d17321145ce68b8beaa0fb59c4a8c8fab143e24e468b95c9292660d268bcfab143e24e432b8cf5b3062dea673c81d0b3e1b043c293a910321b9430c8339107533862ef80ef0d3e62ec0ba80eb005e199440e8cab075218640288c3f2a323eac51288a519c22c1c5d095f716d533860288c3f2e72195c55fcbd50e0e2f2a2efc69f02ea03ac01786890d0a20741d28ce70bbe20ea34fc17501d600bc342866501de207434f8ce110fe2afc2cf884b108e3b9c63d81650c86147400f8021090e0c747854ce1b06e634c7d58a25114a195c8d34abfa6ce03ba34fc0eb19c22afc34f80eb01de05d443f82e51a7e49fa670c17501d600bc077936719c2539432b957c99c31a24342881d074e345c41d469f82ea03ac017868901de35d434f8abfb1a6195cb428b0707222cf234fc81d0b3e1b048b982310f0a41fc30c849b2f5116ce9008b5c81d703bc67081750c3203ac40e859f0b6620ec55f9229061a018440c8cf526b21324263869f266e5edca6086cb0cca1a2400c81bf24e60f9483e9040a4e70c3497a813f1d091a7e2cf830d1032458402381470d3e1a249e58017019a0d047424cf5861a186440e859f0d2e1b0c99b96c90d0a1a240a380171d0a4b6419f8cf4a4532afc67081750c32207441d80eb0755451e36293609d0b5efc1f04abf82ea338430c881d1076167c1898e85074a50a4914914726b25edc26484c7008e5cd455f85e30c7a3a8428e852f21ad451e1898619103a167c36186c51f8a451cbb25229862605d430c881d0b3e458495297652d92451e91490f09f370f94a434f1990061fe416382ec9a7734ec5c24d798e0e2f3269dcd79170d338607785b301d6633c2d5c65732e5065e36186c513e5042638a8b3a81d703bc0ba80eb02122e8c69f887f32f90426084819702ea207407780eb0c3232ac2cf8d3f1a5620ecbdb887f266e0de433286850d121f1418c80190422206417481bf048e01242d5865717322d54b73842d283931963b68b468b572e845ea8b172dce182ca294109832e05d440e80ef01d6186465584d30442167c93991611a7e21fc08485ab0cca1a243e29791083e215c32b941d2ddd1f167e2810f1e3116ae6328c492df104263f18ba117aa29bc58b8b4d17962d9457a8ab50c160bdc216914721a226ac50f83e507ee0fe408486652a7e216c3e298268213167c2f58c652df20424bc89569059636b2075c0eb032e5462075c0ef0b66065c0ba881d0b3e534c2d5830d19560ea440c8ce12f6e34ec0f681e320261b2c0378487090603ac1a483e51d123e6c332907da0fa282c938cca5298541f6421971f0eda532a7cdc59f2ab21912744cbd5162e2d945ee819f070a3a22670c0510b3e0c3440c8f9d254a33a4670907d0d0a1a242ef865713e636f40a380cd04e23e6a83ec30d254a167c7ce88190d3e41f40458089240d33864f59791028e1a7c67086890106382c174824a8b57534c0cb85ab01dd3a2621697fc8b5716cc2d58e890b6649c28b0c31922c153760fd8ce8a9a703bc172967101de065c1728e8924e3195cc2e4fb18e0e2c32172c87f25d5065e0778d75306e05d40778d7505ca20742cf81970c3232ac7148fb1266e1994342868924e2530eb7394b7ad52215a938c37924e20124a29898d085a50743058418a8a7287c471898d085a507432b8b17169a067ca24c0d7024d49c650f898d085a49c4a0ecb0717422cf4a0cc3fb190149c649c892d0cae) (q (ReplayFast.packedGroup 6 0x21bc3ea808723cf005c8eed62f003648827dec6650d0e1a2cad28963010e005c956944d2c5e008c530c601033e12e42b78c0310db392c3544293903603242cc8293204a21bc3eb920c85c34c5c5088a17125a2294bcb92788527206c64a886b01921a2c346829310e21f5c0438017003658bc00c92208527206c115868d014626f41498417192a0144064859910da112c17082cb058a1b0440c875b0ec25bcc8e8863b017e05aa170c41f137a0a4c71b881b192a0b844f4cb7b16ca2c5c5a6936b17610b86064886d0d1a112c71b8fbd103608aca9c808305960b1402882e110d627a42f9859914c21d8c95b94f3185a1d7440a808b0c760334067929d0eee2c4c5b08a9b1759298640d88370be60144149886b262e38dc11580c90b320de412381fb054a01c461684ad0b8a033ca958ffd0e064a724f4c59914fe1d7453085be8ea34c5c5088a17125a22941aed1e724f10b862cc86c928622062149c22b10363802115c0c9103608ac1a8980b0526254c220806b12c50a4e2cc881b019208acc05886b137a0a4c439806b0d1a57da149c81b28f6602c149886f106e0d743a8863c8527112420f868b10da4e8c70580171a96006c6ca94ed255a45ac011839b05f2253c54f82930d826092115c81b0456206c064859923ba4584941895310d60c347cc88a305c201ac4578017243253c2170d28312a627a4170886e93d31f54b4442e1883e1a1c3458963255a513404380171a963e3c0cf80fb00460b8410189e908c5477640d822b137a21ac71b80c9103616647ce948710e621c4035868d0fae382c04380171a96006c9d192bf23ba008aa43c81b192a54e42cc80c910363e7426794870d8229c47bf95912b15521e0648599290e56dcb5e54878b32206c7ce868d10da112c1658eff26ef41ac530875c9dff2964bad808a90d7032440d97b926ee506c71b87cb1a2a21c4346841f10d6229c97588372c460de417492ad1c16513400d80170032365495f819f01f62954a73486b9036032468a868d28364ddc43596cb290d21ae064941b10d635f26e4c71516d1298683580a70ec1032640d859901921a2c4378a158aba18f2184c3a92f41032640d80c906121f74437868d1036021c00d80170032008c3868a60861338dca0d97b90192206c184835125d628544a98962942b206cba7841f0892519ca768087002e4ab4705944d27463bfc6a5839b136a252c01b895920aa0fb46ca86b512a2253c17c892d11ee336497f93dd1e8a163429691128613506cbdc87e30192206ca4b895312c60c246e480870036005c00c8e0b2c5e180c07d8385136a252c4ac819f09721ad438a8d4b114e285452a94e7083e10ac43986650baa3ce4c788ec5121a163c4d58ad31835539e1aa8d2328b9525ebdc80c910361664a4b94e7114e4c5c41b83792cf221cc34692ad1c16513495f93a308425e3e6228d2320a959e6225886d19c5539e06494972836206cb3c88370756539cba7c8730d1a521aa73c44b10da539ab3cd41b1af9525e40d8c6d10e21a3422540c990360324a0d8c3d8fa630f41629622a53b2c345ad8b7115362e9a7fecb0f17522dcc54d8b5c9f9716642e295d501d2121cc3949bfacf22dca064c08f103626fc4388083058a111c221841f103616647e58819192a0324ba78d8c9f97107c2218447058a03244de881b192a3f2c6c640c9937a206c2cc80c91c1a3254a5a953d1b1a014441b948f048e0de48ff83ed039a321c6a0894f1eea3f0a4dfc81b192a206c94e808f05a6325c16382cd292e21cc3438f97099e26fcc52836c937f206c2cc881905ea0044a5a8d8d2e9e0c3418c91ff01165e3c7fe801129f6400c0288599106e091c1bc81cd03f601b407485c509161b644df89332f2f0fec196578f894249cc78f574f8022014440d96f329f63804bb656f3a91e50c418e54f9a5460f7a94ec81b192a023c1698c97058e0b34a4b8011103621cc3438815253a5d3c0288fcb1c020b1c16994f89f97567402894fb102a023c2cc976d0752090c0df808b2de63f2abb6d53d296a47fca53837b124a37a409480cf2c7d5d3e718804f2e9d00462cc98011096004495185c4a92f206c2cc8ccf292e032640c80bf019258fe2cc963f24d5525e4de881b10e619947068c9500a25db49748837048e523ca9e94b5106a0de40e686df0be649ac06791ff190e37a4a4b8d412b2a2c4c4a7923ca92f321c6f489310ece525abb6c81b2eab32546c6574f9b1a186c9485747ae9a01ca71dcb6d16d6533471d574196ee3fb45b0573d828a1a348ec85a50c7d5b66b6c8b42ae773dccb9e57399272335ab97cc6326015cb61648cceae47023c044831b08dd5c7e4c885ceae2f10b45b2570fa69e2d32b80c63b091111be23783e2adf32d0cb76cba716b63da458656eb97662d3c5b38f6916310ca64dd86d9065223dab6ccb972d4606d2b64c26b0f161d6a6e8cdd11ee701bc7b956c38e725d5442a56c18036006468b56bf812602442d297170c795a8e5a182f716b55a56624863d2ad6011c0208ea909e50f3e1e7881729461e4c288884d2d7e19021e7c819229e0f3c3ca884c8dff5a4c09f8cdd0dfd5a4e3208dd10a6265d2b44c445088653f400d9825002e486404356858e0e021ab3bd0ef3311596e322814707aa55f440c52638972498aa29d63928a55936c4e8b86a8a7) (ReplayFast.packedGroup 6 0xca40a38c491aa61a2c0ba94892eb50ca640d844125e9019e40d80c9033621e443e806723fe36341d3829329f60ca427d8dd9183e284c4e98f4f1f5e6552194c5990c790a4e345868d1cad019e0cd881b0b320c2c1d288191c1a0a4c0e2804500ce0854c6382e18d161a3400d406784320b4403380151f2e21da149c3a50616206c64591cd06dd066e0648879033621f42cc82930c3641ec7204293819221e40cd822b90fa52d20cdc81b03361a1c149419b8b320ca476e8599103608ac1949147019221f40cd9283114625944d18997063647720cdc599103608ac1949147019221f438d91ff07f6066c5e88bcf16ba565c3b3837b05ee28448b2892d019e0cb40e68d8d00a233a441985c08337032443e83290e3647fcca8837b05ee24f444d87670ef61de45d58b89162261bc25c85fd01f60b84a73866d0ce210a483e819b1a923d1244dc9cb32aa0bdc1bd83fb0d6a1ebcb50870d22ca31c45088a4b15a22c14068892d1272243447b80fb065a3de48e0858d03522bac44d493d85ee0dec5768aad14ce2eb45c594b317b217f4589819f01f6539c214842b14f21dcc3ba8a61127a246432e91911805298607d85fd05ee4d241038c1311c2264401280d114c1304e4f6865d1bce22ca530c0fb0bfa298253cc0fb06f60bdc0cf94e7085617f41fd8c1f22ca28440688939121a298625a889b81f647bc60d93488e37166440d822b228e032443e830d10320144361948f23b248bc08a889a86531c6c30d822b019221f443c881b0b320ca494191611346265c00b801b142a011c94849978b322982194c5992f6e53ec801861b09a629e42df848b093220ec1bc83ab0442304c52f8aa5161e2ea45ae8bc3168a565c4cb819f0c0203ec1fd82f7142206948b288e3065204946f39446982753ec2df848b1b7e400cb83870314b62b845e28b0d174e544c5a196a313061ebc0cf80fb1e7a45940d28c7129ce284406882b7085624e448688f715d6304c1ab4e3f819e17026dfd00317a22bb45338b1316c22eb45e38b490046067c07d83fb05ee0694a738c1f22ca10a42158a1101a224e4486832915d64d24609c58d23de306a53ccf0115f5298634587d50a2e5f6c32286c72fd1285600b801b0081268e048956091ab55844b1471b819221f46ec80c910fa3f8a170d3891c96300a115c8d5103608ac149c617266d08ae46a80c910fa21e42cc822b16f62f8c5b28b17176210840cf83850c02378c07d89e9127a36fc69b8bcb024a1c6c0248b3314f238fa115c2e11f7a032443e89e510360b8430d883b06f248841158f0105264c0c2108fc316b91d46c2b93a285270a4c98b8c128457032443e887904550b8602888d5019221f440d859905c21d446ea8a6110ee2854a4086c11032268c6cc4a1591aa206c06480511baa298443b887d00a2166450a85991d5e278a530d5070b322984757c8332a5e36626eac0c910fa36324d1c6c10272050c8e8993506391d46064887d28390b86064887d13ca014446a881b0b3248846c682e11c7e1d4404795b713464c5c1f692ff1422285c49688a524f259dc8b28c87019e07342e18833287e33a40e294e08ea31664064887d11aa014471f881b10ee37541bc8833142a206c43b85990ea24bfc9d187d72bda601a3a8c5990ea2033cadb85c29c7f206c43b83a91baa023ca40943f1f3a087a6eac877142a278ea168c9713c50b86910859914f2338c98b9539083e112c0418a61058a0de412381cd05c24bfc609cb6d16a22c0c59c80fb033e539a53cc3a92a0e2986a9c844b010637524a0c5991281268ecbc8b72928357542e048d58b32032443c887d0cca1a1c46a8edd12822dec5f18b65162e2ec45c7819f0c02378c2b792770d512506064887d0d0e27942cc88790cca235476e8a61019221f434389e50b32206c43c86650d161a344318c1311aa1b0476e805110320bd47c580a307da268c3b195db0eb61d6412789f70a2218ec71f8421077a25044a6923d14f24ab44cd8afd059202fc75798b49c7f1a3434592bf258e27bcafa8417017e59224d1c0511f8238fc91e838512a2253c49c8cd91bc64d4cb13948f167d23562d48625256e2dec5b28b17176210840cf86011bc627a4a548a9b127a0c7c2c789af0a56057c33180df11aa268a95bc9e524420a4c9814a93942233644868a9318050a4e1498fc3161d0a4e149970716b948864f292b70eee2c345d3886b16b52836506893694c32db45b98b5116d2298458151e7a0d6190a71fc19f16a62d5c2b786031c7d304e064887d10f2479c7de94b5019221f434389e5103621e460993172a7a47fcb3b976d2b2a1d9c2108b11175661bc90cc0fb29cd479e40d80c910f221f43438c1329f65db430d883b06f253ec8f3920d96f62d9421089e8a3cf4c5c4f291e7161e2ea45b98b5d168a03ec0cf842129cd479e9d38fc3a5fe285c4528703161a48f45ad4c1398263f0c7808051291d3f0e6c68fbd8b323b72609d4fb04563c0460994b49e03186c6554c13aa7a4bfc50b88a5294e48f47e149e596262d845d68b7710d764bc91e422b9c8208ac4f28b0f16562ea45b98b5d325e304a149d92325fd08ae5898b6116ee3c04691923c8193206c11580c925d20a4a064c81b192a21ac064859912a64a0c8b08fbd00d6479c4574fbd903603242cc91612506254c64a886b1f7a)))) (q (q (ReplayFast.packedGroup 6 0x22c6da91250cb602a414788b311d65f14445541dad9a29c43b191bb27872ea45a28bd5301235ba9d3cb451b7e2dca9b5c067260748bca8852b797a22dcc0438fc130162d7272bc68d0d164a0c72b527790be218c433868d0b324a0cab4916105c200cc40c94a31d2e1e4c3ae864307a221327a2c70b1e89383641188769a931c2c5ec4c1b8856306a434c7110e462f422a4ce0d00ce35249818be710d215245bc92b707da49da9b3c1f30f361baa93bc06710422c542cc863d0c7e453409485f1012e061c06194e92886492c786841f06ca0dac1a48fe39696552c8318f748a93383498188690a9220842cc863d0c7e31248a681450be2025ca2194369c1b019c7f18d4900ce544443485990c7a18fc09f92771c194c0e6a4886900ce623c43d9510a56f221cc444c6faae24c0c1a44c4f88824ada2a4c82100ce16644438ebd189e21cc2208e3d18de15742a485f0a67f0bac0f6824ca60707b41d752b786a2208c189943723c61f4c3e8814512c546463838bc49a9321a42cc863d0c7e45346a4922f232220842f880c3030e474c04b94432e3250dcc03832920d5464695b80671fc716647f1919093cb2794420845ca5d32d1489f8b729397272c5a652cd96ca2d345bd842121972ec44e590cb1add4b1e5a68dbf16f54ade917859910d218fc31e813f232249de2cc906b2ad65acc484910ca3771c148dd4c759bb61db463a874102c24cfa917ce411e9d3fd666e8073109a0a8c3724d498b3221a431e914d0c7e35243e98ff5104217c47868447012d3526049886900ce35244438ff5104261ac7384ff580ce1664434863d01263b2cb8e4d4981261664434863d1d9618fc033926b02c602f45fb8cdd19cf5674371486990d2339c52c868d0d161a1c03385991fea5c945f38b791a923834a4484a1095204a42bc922f0ec6242409e89e7151e495641183289feb339c033886914b21a1c5fe859913623834b3f9489094212a4346868b1cae1a2c2bc922f0ec62424370813d01163fd40b2830f06993fd6a85980910560de47fa821105d20912917c7d30ff21ff442f82e700e604f4ace99370115489e3829824a4431c145e249b1936247728f9c705179d47765e191bb8e222e124d8c7050e3a2e1a434c0671362352434680670d1626c4b9286870b3221a48a38e0d215e1284980808a9a9335245c64eaf971a1c1c5e94d4997a61c1c5e449b193623524434c86910be20444068ce70d16166483687f90f32242409f91cd2c7d3526673868b1362217c43496230d1a35f41748e569363166475790af29124c044d884a1228e47ca4d8cce70b3226c418688191a924bec05387d30a6a1ff41748d7c936304fc343868d0d1626c42208313237635f24d8cce700ce29643438bfd0d1a1a2c5fc882b13f633648ee950b136215e403984ad05c20b9c3fe87631b861c1460f8b429b87370c5e749b1893a3dcc8b889830e3a26c28f9d255136147763e998d0a3b31c1404351cd8d1604fc0b486431d0a0b8428e519f8e222e3a8c8c0671c1945c618c801904da53f41ed50d98e0a2f2a7fdc3931809339e03386870b32339c7578fe3acfe3f0e31085c09f83297c572917117a93eb65a283f317a93e2e3858bce9e9f2f447a2c711171539063858723170d339e6ec868d0d16390475790af094212a4a449301027e01cc673831903d2006413694fd0d8a1b941ed960f0af93abe2cc868700ce5c7272bcc13010d39066ec868700ce1664a41885f228e383485784a12602489c0114e0d8b325c726ecc06717ed3756690919e9b8f38d492598631f5936fe17c83e7072652126a4c68d0d160b8400c86ca98271c44b174a9f96f645ac5a64a8f924a2d8a53cd4211055298697f8ffa94b321ecbdc49e599b2249c60f89cba27e2dea4d2c0e50335268e18c803293372f6c5e4876d17cd25b65e595132bfd25965b18be71696371cb8491648ef318f428e863f00de4a7a38dd2bf289a4ab454d93a283370c34ab88407052e0f820bac19f161903264f28be280cf206c2cc80c910fa066c033868702ea5d94a12832915f505d60338687315d019e0cd80c910fa1664033861b1f7a1de438d942902ea3094472d1f325211de60cd80670c3616640ba84990ef259fc2e0477990361104ad5831326ce1b2a38dc0670c3623920bac0670c365eca033c0c910fa21e4a5a819b019221f4c52817500a2066c40d80670d8241fc2cc996f22c637540cd80c910fa206c149889b09424b320bac19b019221f4c5280670b32206c0cd9163019221e40ba887d0e361a2c4318293099e629c4b2906b151e190c3bc8085062e00524b2ca590ef20c5c00a80bb24d51c6e38d806691ab111c43b4779804626044c1899b134a25e41cd8a9e8e37206c0cd85990e36458c44d830b2eb63e64920471b8b3256da0bac35108824a0c8b0806b11a9019e0cd80c910f2206c2cc806702ea0ca438d830b074a563c361924101ca54c41a481f30dbe5d3420d471b819221f440d819b0ef21c6c41982931b1924f61c78afc8ef3226c40d80c910fa066c033817523fe166425094892bda18f4c3a841f09f62064355877916ee2c4c86c894f22d51de68ff87790ece1dea44dc59912d91de660f8a13142e274c45287790ef765545e747798e723ebc3d693c329b51c6ec52883a86530c5462e41758336032443c85990882) (ReplayFast.packedGroup 6 0x4f2c31e4f058b3218fc39e98069d57129c5fb4ea581523a942538dd89d4b011444d4d39a1962d32634c88710e531860f782448e7b52040c48876863b01bc2868089029108ee0228dd9047602a42538c49061a166431e863f24d605146308071080e1cf418e981a98c31f6c2998c6103d64b2a630d7292d291cf622197ba8e37534c94c423b808a02a46ec84a704750c7605484a72afa49ca11dc5990c7e312409f919e808b376438d8045047602a4253974d00ce1664935975b2baa4f6c9e5423b8e3601146ec806717b62f8405484a70d16166493595d509f608ec00f851d063a2f9ca828bd30ece284c4e98fae8477166405484a724d6019c83d8b15019e17cc5bc8687175e2f8476b868b1f963aaca41886710c6217c54d881917a62d8c11d82152029011603386870e362ebc5f08ed717b602a46ec84a70b32110c39e8aa7061a2c54935975b008a033c9ed8be717a6563c3b386b50f5e2d8c3f48025833e0e1401247e991c233644e7873b049e3c141ed473d80ce1c6c5a58ed708862f845ed80a91bb2129c2cc907b24d653e42f980cf1e86093c1648b150c8613ec39e831b01763a145e983e50d6a1ebc3f48c7117cd1fa60338687175e1994a41885f0722067c1bb8b63004a238447189cf12a226ac3f4873e8e7b1664054907b094e49ac7a1864309f6019c58a8ed7088653e4136824f019e17cc5a58687175e2f845ed89e7254611fc6a98b6317a60dfc35a87af1e3e21343b1819f0e7a51e40124bff9456021a38dc0a91bb2129c346868b0d0e16649358c612e9a5d6c38d95d51d5254ac27993cb0d8a567450a471b8b323764630830d0d0e2ffc02280a9094e5d6c7cb974d24d6033c346868b0cca019c4438cf10886567438d863b07ba0f8c1a28c690dd133c6a2692ad12c60e340cf8c0b1a72009238dc30d08864f54a10882b0e36280c69b98128e37508453c89fb13f2280c66c88e71a6e607c38d8bad162660445b0471b9e7a0f948b8808b0bb612cc3858ba9161e300c5ae40458d0e02a4253975b1f2e5d3493580cf0d1a1a2ca418cf119ba219c42f88150d8a1b0cace8d0f008a0ddc38d4c619bb202a4253926b0b3241ec7a1864309f63184a0f8ea49eb70e64a424f2b9f5a2dca755c4a7233e3f2c7ad8d5a9d4b4b1c9d38eab1e561d9c9dd86b51d4a27eaa0fcdd90b3202a4253926b1e86190ca4b8c61283d3c7e25394f904da098c2cc8f1f0115507e0338887283d525e346868b01520b8400b936b0a39507e05484a724d63d0c22194f9059a21c4620816923d531862cc8dd90152129c63093a70e163aaa795cb471b7e2dd2755cb491b7e2dda18ec7a1292d08ee2cc84a724d63d0c3218815017e61dc9b58f9700da1474010831d04f60db416a83b104761b9a630cdd92906217c43380a9094e49ac2cc8f430d1a1a2c8a38c6105c2005c4d1846e98c302a46ec948310ce129ca7c885f24d6033c2cc868717fe0b246308bab168e507c5888d6f30de280c69b8121302603c47554c6181523764a418867094e53e416082c9049e1a1c2cc926b1e86190c42f952b1d5213ec5ff806718c20c6c05d80e310320ddc66e86ab075a29e49e18245039a2fe425389fb1a82273cbb4909b0e8531862cc8dd90d0e2ffc05484a724d63d0ca41885f228e219ca7c82c1059231840678067233e4dac9518f2b239a354c17a83ad2aee048e53c8a031a6e27ec6a08bf9048a092c0e680491a220cc459f8aff01f6048aa7ccccf29f1497e54d8b6298fb11ac63e925eaa5f4b648b854f9a4d63d0ca7c53d9aefa262c9ec552b88fe3eeaa83cb7b2f7a2d32a70cb5b2dc25bb2a53ccd914c1525e773884ca787013c279536b80de128c8cfc0e924d534466888b008a932c3c5d4981116b902a62a4936b0f96467c05486c10f0a43cc836875b0dca1ff416080a081531524054936b0f961664a0e80a9233e4f0aa43d1d12be9467e8cf854900ce4a0c4cb9447add25c92a21d6c92385235641188d4a85b1c2c5ea519f8152152491787cb233e510ca1686c10f0a43cc1188f590dca1d6cb7e8d992c5a0282a21c599283950b6917919f01524f0aa0ed2330c7a18fc28881391da6574a9e1c5992b6e601a8cfc0670a9202a43e591c3132e01c43c596c90af21ff440682eb00fa21da7e1c1f32161265e3ea851718ee265a7e0cde70fe1395e5e88b731f822d72609c795081a2132538c6b731e10d7e127963c8153019c2a4868b26d61f2c0548ed717a62e3438a870716622f2417486c10f0a41b43fe40a98a924dac054835f149746ec38887130d821e146758b2086bf02a4033868717fa15245c3835f10561ca438e8379165642ec5e1435fa6d629645ea854900ce1a1c3458e5716e61a34043835f015216644fd8cd925fe1d8cbcd808b01ca3f0a1afc5490d0e4dac52c868b0f96395c05484cf0b321b1c28c96cd14e20b8432187610ec60d7c09482c11002217c7cc830b237624965ea8b73124a2d724b1c96310464afa054c5490d164dac0338a590d0e2ff4267868d0cca395ca0e80a9233e304c396862505561c445258ad117022cec5b48d6f07260f9c17c89fb13f2602468c865d1a82249c4738db5065e196c147912d1176226448b88f1235604ccaef40a98c4a297c5528ae5170e2ea45a28bd516e63eb404393c31ade1d8c4fd89f90cba5e6c6a0892711ce)) (q (ReplayFast.packedGroup 6 0x208c185958f06ee121c0e286ca8e83152493580cf0b3216fc2f980a920e65d34091863d00ce011452c87412d7a21dc406882327961fa23a0c549015241ccba6975b0b32048c31f863d008a05143a093cb2afa1b14361959d1c622854701979e8e83048ca1b8549061a0ecc93580cf0b3216fc2f980a920e65d34bad863d09f6019c0228a5920061d042ba96bf0a12156404684f300e64b640d2804f04fa57a41bc827b14d62bc45ed8bc917ce2ebc58a8b6317a600944708cd9139e196c63a427b84f620aa3a0c5990c7e0514033874108862a3a3a0c5990c7e051418680a920e65d6c31e804500ce2a3c38d874125b2013c2bb97dd09e52a3ec1289e5a3b25c923a0c30d29a61c6c17496bb2ec64b622a4c54902461664af58549151e011452c80a90932129c03381230b3218f431f8ecb025202440498575307e2a9c0428741104661d4af6841f1a723f8c8b889fb140a33644528dc3216201b4901813d0ffa023416b82ed04260dcc1bc89e5270942c62538e35029134e669c8be68e83019c05481230b32152431e8ecb307e2a9c31f8129151e129c0228a590e812a3e2a481230b3257ac0919437015215242538067008a29642cc863d0c7e3b2cc1f8aa71e86467c20f90b116962f9c5d78b1516c6549454750b194f227ec4fc8cd918525be48589598a33f1664b59956b04ce0c6402280a907b60a9c14f8fdd0b8130de30a8c36a2e320acbf090cba1964e127f1d7091fc62c52865c7051b522c327e1c277130d2a3e0cf82f72431152644d812381520114091868b0d1a005c54787d3215e152425194892602250409e807305ce3f0c7ee4549808a1a2c3468123002e02a454784a3291204f403982e70a92129c85787d3128213acb0888009f2f29e496894a713f52a3e091975b02462a3c345868d002e011405487d3003e00742cc854924d6038caea89090a3a1bac0388577286607d2547c1232eb61a2c091868d002e15245474a93888e432a547c0670d0e048c553804514b249ac06787e910465c2a2a4c01f008a29640a393010636110c1ee8f730a39048e346868b0152019c2a484a7151e1524091868b0d1a02a42518499011654bcb3f830f0d0e019ca448f97042e492cae88fcb06911526091868d0d160114054974d0a920b8400c8047142a13cc2bb807326ce2a4a8b2c1f30dd52a4e345868d010e019c9138ed68a93048cba6804501521524ace89091ab51526091926b019e1a1c7cb8067154e19940228a590b321524aea87e92b1e085c243808a8fd34a7454d8a79284227ec5018cd91a6e604cc0f981530c915260678443061a400c2a4882306e20ddc1a082c907b515262a48bdb17ce2ebc4cd8b63162a2f4c01288df0fd2239c3798c028a9329e4a10827b940634dcc1087050a91048e346868b0152019c09184a704f62a3ec688ed684f7048ca448129015212640458045094e019c52c86871f2e2a9c13d82170e831d045bc8be713362a3a10bc823088e085c18a83768e834b3453c89fb13f233646148dc30e0a3aaa13dc0670d0e2a9c02287d30152129c346868b0cca2964221917104da0f94b1b81fd042e08447c794c120622f6c5e48baf16c62c545498dda847740c480341238d1a1a2c02280a90b32048c1708019008e285427985770a3a190c8cf816324d5048e3458045015216643a0959d20f6356c3738e2f24e617cc3b1890924d63d0c95186430a3a00840fa868b0b3249ac7a186430a3a00840678067008a2964343812304f6473498b823b22ca4b1a8e6c7d3088e25b28b2cbf914f23d5c50183ed1a6e6192091c04505d23d0c067806714b21a1c2cc84431aa647341ef83ad05ea0b24091823aa1973c14b7250b18e0a370a16ac24513fe0b523a0c0450d161a1c52c80a900ce16648cf936b24d601b406792a302c6190c28e802103f61d0413d90b116962de45f3899b162a0e446f450b18fa62594223903112db0ba4b694965a74e16fc2f9870525391d062cc864309f649ac06785bf0be601140338a5908863a14a7c8d5305ea093c16082c920060eb41228f8f0e82266c4b2474194f227ec5018d41139e34dc4b6981f30261db43a04fcb83c60eba7e1c2a7054a38e27adc3ad04913aaea708b42808b019c0548eab00893c7e411907e932f265cb7480169d4b208c8b14dd9875a0912022cdd9008a02a40338599184a48cc31e863f0a223aa4752974d2eb616fc839926b00e617cc0678f1f19e2601c04486c91f3a0c3c0f3826909a2208c85894df039613cc11c926f2efa4a7454d87051cad33c6033814519e25c9278fc08f25060522752c89b1bb33c7c02285991d4a5d3493595d50a2201cc7e18dd89d4b3c7c752868d0d16019c2cc8fcb1dae382c9d18d95255a60cc17c8f5a9f971a1c78f859924d65754a958ea9008a144428c80a91f9620346ec90cb01c6521c03950cb811650549e14fcb808a3c7c2cc926b2baa14646ec86c1103202fc04581bd0dcd3eb65ea8b4524762dca782c44728d1227e98b8bf91e0a619444f981e9e3f1a34345804500ce4a0c9878ed705c2005c5ff4ea5808a019c2cc926b1d4a57542888f1f2e9a309cbbe4f1f97ee1b04c3b816907e12a6e5bc8b63175e2a6c58a4f0595fe2cdc0128b3e9d4b49dc257423b96962f9cb84952522c9011603380a91d563a9411d80451bb25d342cc8f05101a) (q (ReplayFast.packedGroup 6 0x9c5cf8baf169619945f393f510be2c542e6987916c603c41898a9282fb1a1c022866517ee05f45ce94d7175a2f645a48bd11ade1ad44fd89f911ce5ef48d68b7701e2110c03381d113d906de0db8aeb182e095485541d188860bdc5b08823062608ec40c41b7897e3de407e8aeb182e06dc0e890aa82fb1a1ca01804502fa30043328bf70d9a160c602870b0e4a297c5728aa5179e5f845b983e71ade346417c82df13f627e450287f11a82239c45286bb0d7a475c19791ad01a6222c44688fb11b2077c0808421050d05f602286650d0e4c0c2698bf717de110c0338c01180a1c2c5728ba92fc235bc2c189fb13f2280c5028cad19b2350447389af114a565c8d68bd527ea217c108890102f908eeace972d06ed08461648ccf2b3a2064189998a82fb03c48ba8583233a33bc1559147042205f426184672312022c2da8147063630520bec96712d60d0c0be82872155084617a82f706ee2d72091d7bd13f102a6b818b9c80fb212c6ea884680cf205c31c8c672a3501162cc8123042201143e5941d04ca309405492ad2ade006491980672e4a474c0238ca3155e513452c8e0b12b200dc4a5839f0476067c41589fb140a3364452807d27464bfc32e90550cb63ddc13dcc310846445a03ec599015201f40918211008a1f2ca0e82652ade309400c923300ce5c948e9804719462abc31f9787238633c4067827a80fb16640918c2504ca084402287cb283a36548e9956f246600640238ca3289a296470580672e4a18fc0948d6f13f6249c03e93a329c6107c706875080fb16640918c2500ce099410880450f965074b928a591c1636541c983fb2ade48cc00c8a5523a6011c651944d1ade27ec6a0832d039a010403291c32886313c40688771eb601f2132c211008a048c3e588d52506023c054978700ce1664919863f29d20994c0385c105aa04f40b2808b1f3a0c3cb4b8fcb069909960919283011e1664108863f29d202a417382650c2a1702173c599042218fc0948123008a1f2c46a928314b2019c5bc8be716c610847f1426581520994033804514b21664108863f024648cc3e588d525060b9a18ec70516e10b9e253808f29d204a4bc385990b822a9c53c82d513f204f4614808b1d565e6c3b18705124909960919283011e16649cd82118d1a1a2c343866500ce02a41088ed705c2005c00c8fbb155e4ab411dc019142a021c1cf819f1056280c4d786a90ace13cc25392268423048c94182110d0e019c05480452f0e1f2c52c8599154e08ecc05854900da039cba685c1094e13ac3fc880119b61d8c16b83af1f2242141f2826516f22f4c5b18a1b166109961c58f568477166410880a900ce048c02297870f96217c7ce8265094e126404580e51efe170427582d5027a190c3a5943504750b56769807305ce3f72132c5991f3a4a0c34385c51dfe54acaea4211842202a41328499094e019c346868b2bfa3b5a108c04502461f2c054978700ce0b542a4980b14b20c7420b82650932129c3468687154e028c1d6874101165e6c3b187e919b60ba410884ed04951fa67cb90068a933b4c03982e70ff5112e3fb82c10eb50b5642f8867008a296418e84170152099424c84a70d1a1a2c34381230f96019c2258aa701460b545bc8baf0a921d044f3826f2d76401a2a4c0a9008a12640338b152f0e1f2c2cc8ed300e65e6c7ee95f50116170440a80cf01762a4c92f42d58d1a02a4022812304ca12640518a59063a105c225885f10ce129c34380670f9616642a4874101161b2475282d48a93019c34380a9008a048c346826509322a9c18e84a72f0e1f2c2cc8ed300e65e6c7ee95f50116170440a80cf01762a4c94e87051ff9112ebc387f705ce5e6c039808b01461d0218ec0a904ca129c346868b00ce0114091946125064764a784265863a019c346868b0b32112c1328045063a1a1c03381230b32602c55382310fd21712132c31d00ce1a34345859904ca112e76b8d951b7e4e8a132c867008a296418e84170d1a1a1c05481232f0e1f2c033859908962a9c2a48ed300e65e6c13295f505521b040fc85c512da1fa60678965153515263468123008a02a4bc3844b10ce152216ac3ad154e105c8b889fb140633646a08d37113e033c0b5863b0ec25834164876305aa29848424741827a44c22a4c123063a1a34345868700ce01143e585990462171406795d501c61464045826f1d4a5aec4b29006889716643fb82e72f365b34039808b01c6171218ec68d0d161a1c332806701520114091946125064c3c4cb82e112c628545578047070e20ac2798a030ace26bc6dc92ac84f70114033830d25b2313c63741238a92048c05485990c7a18fc18e84a71d960244049827b2cfe170427787412bda38d4225953524960c2cac781bf06991d06b3f8ecb012202a425184a7008a019c40888230e820ebcb4b8a8724951d06765809301221d0409e953503c657423a0c073029207b4175801d25f909ee03385990a9202a4091863d063a3b2cc1f8aa7008a296425395e509460c34ab596b3286e4b640f38267069a0d1c1ed80cf06f2107c13d8bdb17922f9c5d78b1516c62f4c07d802511c2237cb938c290dea0d6218ec5990a9202a4091863f0c7a019c0228a592eb65d342df926b20e617cc06780850e821f4c3e88cf12d7a1fa49e586c50d860c74bcf47e98fd2) (ReplayFast.packedGroup 6 0x2f3c5b987230e4a2e1c595889f31f607c4cc8964116ba0e1c37f9268913f2a945728a5f2fad00c641188d5088e0c2c64b80308dff27e461489fb070e108417f8c0f06aa1fc407e86bb0d7a22344818725041900c601883770b4e612a018c30b0061068604980352506110c44f8bd317c22fdc0d082cd199e567438686ff1719227e2219283012600d45fb81a1059a333c3f4d59d0e371c6c37f8f448e372f4439186ff170d06869fa8443012621dc406880f1022312438d840f108a1034a6996b3277e1ba404581b92e6607940d0468b806a1a2c346c7d310f649744c7468b808a3d522a4cea928ed0eee1f4845d04fe0eea170c5a508fe18f201ac045005e1a34345803500320b8400b8045242600d4345868d010e152476b46879b2a32cc6a545498d161a3400c82e1002e1c2c011983b244d00d6022802f0069106601d8eb884831c2c5b94035808a1a1c2a4966f008a1a1c5f785490d161a3401a9283004e227c4928419008a1994343803525062fbc01385490d161a3444f86250fd2249441184472ce2594c4fc88e7235a03c4b2c87050cae2f2c58b996f04822d32492c625008a199434380352506009c3f4844710462e643828713172e2c8c3c2943b286a2c1c59e85671b52067ca2d47e98e5a2404b3796532ce2095401f84bf097a10644fd89f9140632b461489af19de5de43f4425584aa20ac70d83872dde2c5a480cb9317422dac5aa83ed2c360e1c60582ff2ede27ec4fc8a0519b2249c61488e7114a450c1de83bf1fda06b48888c88913f2fbc44392b710cf300442fc70b2cd91fa69cf898c8a9300d4c1880351cb600d49418687008a009c5f787d70d1a1a2c5fb878d26be43acaed95f5289e211c60281cd2a36022c42f881907e23c7c17a83e517f2330a0dbd84116ed05f60228c00806b0114017817d0d0e011401a8027036e59bc0228b9316da1f4c43d947507162cfc98b83e71ac62c220dbc687008a00d40138bef0cca18940db87e90a92106670d84189003386c587454993f627e4501825511ce26bcb3891ad2ef215246568cef0b061ad43f88657016a0aac5bd830515d603e458b47e9949e2b5454a8b9b29aa2e645b58ba104ca20ac3a0c39f160d09961f689fb13f2336449388e70cba4bfc3ba8773116618e43f885cf060e0c14132463991d620242c78de704ba58f2173c9f92ce20b9c2a4c65717b90b9e35a86572a0d06de3438045006a009c0be8bef0fa60aac332887b28ea06dc2c1838b17f220ac4fc82e711ce298c5748bcf16ea2d1c5af91ad084203f4c1e438b90466062173c0450cca05f43438bef006a009c43d9475036e160c346868b13f627e450189af2ef20b7c76a88e722ea12f425f86b5235a03c42c1919d195a33bc61482e716724e7c3f88b3705ea111c9ea42e78d6a5ef418e42df93f62d145b982f91daa40d20dbccf9173100d60be804527de5474022817d27de1a1c01a966e80cf1c145d34035808a05f49f7803500ce06dc16ac211052757bcb35823b8e0a532a108cb990e0a2e5a0dbc23b0d1a1a2cace8e2f205a54bc8094067808a05f49f7868717de1f8c346868b0cca073c033907724d20de45fc8823052617ba033c0450cca05f43f1868717de4fbc0e786570d0e05f49f780450cca1f8c5f781cf13f632b467789f911ce45d42c1919d140626bcbbc91ad01e212cc614803509a60aac5ee8b4d17aa1ad425f84bd0e0a2f2c16a806716ca03f407f8c57036d019e34585490886019c4118313042e08441bb808b0592126cb8083e285ab12f425f82fd05f62bac445819912f6195497741cf949e2b5454a8b9b29aa2e6459e8ba107f60e4c6b78f5713f627e450287750ee6350447388a50cba226445d88b311a2248c0e788f50b9e0bf417d8265897a222a0e7c8090b1e379c196832f039e03740cf8c4c806b0114343817d006a51d4132802705ce22d2132c17d006a51d413298e70d0e0e2c1328035061a110c022817d28ea1a1c5f7868b0cca26c416a926906f24b5c16f8ccf07b6567404592d920da1e6424f95fa85bf2fbc164935714f10b562c189f911ce0b7a132c04504c900d6343804505aa009c45a803505cf195ca85403585aa05f43e9868b10f6588c17482c5242a208c76a803485ab05f4022826527de639c022817d0d0e0994345838b05ce0b54934821110462fe216ac04502fa1a1c1328bef0fa60b9c83b926905aa2fe2173c17d008a4fbc343826517de27e447382e68a932034108959c87172ea43888b8085cf1a1c332858305bf195cae742d5862608549494265916a2e7a12ac9f911ce45d4b37423b8fa6110c0a38ccf1a120b0496c85770ffa14cc9804211803e110c0a3831b242a5cec7424035808a084411d868717de199498b910b006a2f245a1914b161900d67c786af3156493c5b18583249e00d211dcb7916e21c745b44211973e2e5c38f8b2282fb0114017817c83a32bf4a548b1c82fb1a34343804502fa08445f08bd3004e110c0338bf70e1a1c3c0e88b8d1662203442f81f10dca1b9c9fa84a52c1d0746186881903a24f6a108c687280a1a1c0be804517de1994600858304222f443898b2f0476160c5b08c0b13f2239c6d28b1284231c2c3928b2b042208ee411933c84232d741c3882b21f627e20e8c147199e33dc443939682fb01140be8b9f0cae2f4c5fb8687008a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c449f78b8b165e1c6c37f88d5083e0824530835891ab18e4388871324d227e447382db0b061a2c4fd8cad19de30a450089c515da2e2c59788c30dfe107c46a86f70ba6298607d8b1291ab1c041a984bd15e51bfe5fb8031006a2abc3ee86fe8e37160c37985d301f64fbc58946ff97ee2abc43b880d0e3518e69f78bd085c301143128a4f152a2e64a6a8b9d16aa0e1ca3a8b3d10560bdc4fd89f9140a35044938c29114a4fbc5b584211fda3214bde83e7252e0a1cbd7820905c618e448d417d82fa3e2a16dc4bf05c105f6022862502fa500c8a285830e16297c5528b7316ba59cc17f8387249e49a435d86bd13f627e450286ff124e30a4452807b04b6470492283c501fa407c099417da8061f8c0228bef02fa0c342058bf70e161c946008bfb16ba2cac93481f114064a6c69b80cf004a2c3a0becbf9006a01145f7882b140227e446a817d11ce0eb44fd8cad19de160c50288a51cf635043f180310e161c8c3928c0516ba2e1c595868b05ee29a429e8a6115262abc20f828705b62b9486a4aaf94c221dc2ae892598921904abe8924952700d43d68877083e6412534c7dd0fd2021a530c80f101a312431f8925983a04fc66e417d8fc605f246ac7e317ed1fa60a284452a3221da346c44929da519ca9343ad807e00ec5348a9885c319b48ba41a1adc22d6a018c045005e0b84022951d05c20eb45bc80350d1a00c45d7859f008a2e7c768808f0126068446a84470fae325c9c8863d15263aa4765847f1946179c0788b150c4613cc027943b16960be41f3921d1b3d068601882e1175e1fa43eb8f0d03421b043c694f28fd30b841d68b7916c6108401a868d17c200c45d7859f008a2e7c768808f01262fdc5e9950f04aa1de431f8ca30bd6138458a9137169651f49ed813d19ba1bac0f8901484ab007c12a43ad806a0b840188ed1088621dc16382cd17a62ebc2cf8c490d1a2f845fb870f1662451c4f39729081a1e8cc4342e18062011449282e10fae0eb4b378f0d28e21fa4304821090bf18245b547e985c20eb43eb80450062249401a88d52cde3c34a38967114c227ec66c80350fd2249402282e10fae0eb4018966f0b3e3c34b3882c51042023c0498aaf21b24bfc3b1979b1fd61ff442f90b730961392557c045063a59c21ddc92721b50eb601a82e10fae24940188ebd10425012170c045124a1fa40188093006a59bc4b283bb0fa6235453c87e9124a011401a80312cde0eec3e988d51e1a107c55782c5059e27e4614965305c25bbc1dd87e9006a1f4c0228031124a59bc78682c511aa107cb2989fb059e2abc4fc8c2905c2249c2cf82ff21b50b86410859f01262d9484282ff070e0d540788ca30bd60b8426584e90496091c0f883ac955f00d40498965008a59c453080452ce227ec66c969921b12a6e5278ad517422dac5cd8b5507da302c17f838713f627e4bb78f57124e30a43b98775077e440c1aa4a9381261de410b808a924b1fa401a868d077624945fb4a879042011431198a090bf48cc04543bb811e024c01a804510be167c1dd88d5088e325c9c8863d09f63b2c5438b9d17b22a4c8628bf707265674ba88b4895272f4435a84470126023c46a8c9727221eb44fd89cf0e721d8c6738bf6950f024c04780350fd2217c1dd844711aa325c9c8896515262a1c7c54a938e1620ac5fb97e12b3a5d42543c093011e00d43f4885f0b3e0eec22388d5192e4e4431e8ecb09f61eb44fd870b139e35045b98ad717865674ba886e7210e2d121ddc03501261fa442f89650b3e0aac0228a87173a2ab45338bd116ee2f645b0961d0d6a0bfc1c38c0b0e2627ec4fc8a05124e1fc461488a52e82081c850891b0c7e04a41dd8b1305c6422a543c03501261fa442f8965150e302c9da4a878fd2217c01a8bf70e162dccb3989f9185227ec49388210b3e023c5ae82ff070e0d540788ca305c218fc09494e925d20efca3e83e50e4a2054a22834c92cb20842cf80450be65b8ca6785eb098e1de242fc03128091fa6018804508861fa442f87d31e1a59ba42fc85f0fd2110c0188035280e2084634485f888600d43f480311752208478688730fa6221a3f4c0350d1a4a0c0498c490fd22fda12ac4c7149900c602280312a3a1724022803117de00d43128965150e217c3e988d52ce2195c2c185c905562bd45378ab516f62d9417f8387084249a44fd89f9140a249c61488e7114a303c1aa868b248a081c07e8aeb04aa19b4368c3691172195447888b30da20eea547c38d162d217e02280350062259431285c917de217c543c5c9149e2b5454a8b9917422dac60087d311aa586c5aa8c0b07da0e1c95e89010d6a0992530c70514b34e644154a15808a08424c7c3872579259ea74863e92cb00c401a9283088625944b387d310ee2034407898f12d5265e484813f2a31263e04995230c7a04fc76593ca92d7011414949678062259442fc85f2cd5259601a8443189201145cc82112b3a30043e988770e221c4c5bf8b231c5e546409f889f987207bc039468b8ce2495a018c0350d1a00c20d0c0350d1a2fda018c68b0b92011401a81a1004e2fdc492889f16ee00c470d8b1280632f645e886b5011e024c02289fb13f26104018984c924b023c04987d70d821e347ac95db2bea513cb16951b0c7d227e02285c90d1606840138bf70e16160c1558a5f154a) (ReplayFast.packedGroup 6 0x167c018803518923f5cb6043ad90421114a7e801b1a2d0d8e0358821006200d406dca611e1901ae022806b004e01ac06d804517de00c401a83630cbe1f5428b87e910de48cc1d688872aea43cc64788130b4e116c7b887530ec62004457882b13f63364af792ff063922be1bc92a890035f847d647538a2e1f540488761184a02842d387528fd3203c647465f806a00c406d83ad104601141b186d1246653b422492488c3f465432f43ad81b601141b1806b17de59bc02296710c4a1cb430f865716f62d9454783ac8da321dc94a8872875b160c41589fb13f2281465689271852239c4528cef131a0eb416d868b05fe10846079783248a0d5410486d08c3f2e844808b6b16aa586c1f6898e86c7036c30f83630d821e347b84753aba25322346cb3d22d62c1a31cc1cd3199187e06d983100d601145f7861f06c61b043c6935f21d63c9478f86e3039a126c31c870b0e26008c0f28b2e8c732dccbf08b452eba20aa30fc0db006a60c4035804517de00c41b186c10f1a4d7c8758f250dc64c5c5fc81cd09361294415861f13f635041f8985f07ca169c196808903ca49b230fc01700322ffa035c0db006201ac9b19446879f187c9b19725141e11141e787e880d7036c9b1806b088a011431c8031201d01ae06d806b101e309403580351892036c756803100360064043868d0e832044407880d186a09ac8a7406b806a312406d8ead006222bc035887700360064346c7cb14550f3e0a2969d079e02243a98cce8c7300d406d861f0c720d8c9fa86c110ca0f3a31cc03501b6187c1b18877277a0fc230fc80f102212bc8a788611e990d8e06d82e7b0622fda13dc713164909963898b22824704cc1e140db808a036c5cf812331cd05f640087051c362c3206dc2650cae0994091863901b6208c01a8031024601141328bb102fa2b2c13d87d110ee02445ea858305ce4364346874106c6204c31e85590aa2555430f944086c70c2cac7902d2a4209e40f592d706c6072a3a0c741102655f431f863d027a1424484916500e51d06ac786e703d65482346c30b07464f44c36881312cd09ee091826504f618e670d8b1684f700d40188123008a036c1328bb102fa2b2c4118e0b089221cc43b87ef0b062f54173827b1d9618f4c7683a31a0d09eeaf786eb0dc607ac0f886c313d60864a314265824605f40228bef0c4a293c56a8a9517262e845cd8b6b1732535432d865d0e820fb44158f5704ca1dd413d92bc82fb036c4118351024600c401a943708820c4c43988870fa2258cb9e814502fa0f8c6e88409037607040e48c3926ae065e1d1903081b70114091862501b659bc5f782df2ce2195c0cb42e183e21baa16fcb6b2c362a6a0cbcba116f62f7446a8b6481b7011409180db2cdd05f60a2844507b9036e0228123131a01145f7812302fa5a940cb896b008a5a9432b838724d227e4614803517ba2f5416f87130e222ccc5c782e1083e036c104835901f62c5a06dc38724d227e447383ad15ea1ad45018d37303e0e1c9348a05114a49144fc88e70b061a2c16d8c17119a036a170c7d1189221dcabe82e081b749a44fd8cad19de27e44738583249e290418082f715d6036a16fc031006a382cb9e81450d8a5a4a0e7c70516b5065e022803517322d541c38c0b140634dc50a87130e222c8c5bf82df0c72107c6249719032e07940e78b3d1c5e2c1cab880cf0049073e5d0831f07f64af40e746398fa201146248877032e0b864cb8c1c85bf00c401a80451b7a31240a281972d2505f602281230fc61c2cb358c00824700c401a804502fa048c5e9802727ae50dc0db8be10aba1c3c3868bf7166224945c6412382fa208c018803505c20b7c0918bad1b0a316cc5b42df90462f646c28c5b089253b4a3380171369048e0be82e105be011401a88230246316c31c8b770d1a1c4c5fb8aaf165d1bfe1d1971903c6084cb20925104891a365a4984d206518e6170817d104600d40918c5b05be11043898f450dfe2cba091c2df0d6a011401a80310c72160c4118ad70d1a51d49be8d8508924e8c0918d6e8d1b208c34693fe95af208ca1b844114c336143ee463990462e746c28c5b089236f216fc035008a2e645e886390b0621eca3a937d05be35ba170d40305c205f43858a60955f63ec1d181f114d2363a530c7e316e61c8c3928bf7170e2cac5308b45152763ec534c1f133225902530caa5008a2e645728a5f2fa10b860be870b05c1173640c85cd0c890b863f18031006a50dc3ee844105c1254e14b827685c31f8c391872517ee2e1c5578b2a82fb01140be802705c24fbc5f0471b92a6622a170c17d16c60b8437bc38516290b860be82e116c517360a3957c85c31f8c022802717a62ebc5f782e1169617344cc88e90e1e2cc45fb81f12536033c0128b148b9b2d2c3f18045173e160c5e9870f17ee2cc40f8929b019e2c54c8880fb004a33dc2e988df083e1bdcc0242e1808a2f4c5d78b9f0b9a2c520dbc7dd0fd25c920bec17d036e2f645e7983b244106de0be81b7175a56cc5d441b782fa01145f782e10e3606dc5ae8b610d6a51d45fc8a68836f0b8453083870d6a011493489fb036e51d4534d317249d29862c18bd110f651d41c382df24d1235635a82ff070e493a38dc17d0e364fbc5b0471b870e05f431c86b5008a2fbc170926913f230a447383ad0e26)) (q (ReplayFast.packedGroup 6 0x287c4969317182931a698b8c68991f38b49fb8d1f2eed31d640e8617195620ec1d38c2509322b6c2cb8c75284e138c647806d1db24d4495196152762023c1779431194531be98b8c4f2b5a31bc662ce732bc62152651c84d10321b246904c8f98ea4d4430b859701d2170263ac6170b2e063c5794c6f943e289449c88a518d34f24633cb37160245b45a84c4f969e2d9c5be90e51b76348c5304c258c2e2b5c5fdcbfb17fd3076b558b4919ae2d8260ac3912111303e822916a9817457488c4bff8c2e165c40e91b71a652fee30b859715e602440c78d1b284d2bce9d885c095b721fc71b4ad78b2e16fa55bc0fb0c022a5a557c02f17812a6ea8b8bcc951f220c71b4a87a9522d9a530d16b1631268e18d89a2949b129c30d8edd0b8e204c06786e71457073419a4a1587ee0e446e5833501ae2e8ca128db116cd283e6c182dd01aa30c24f3c49720c9276e3238ba093970fec72a49b59ed2180449a8024932f063c34a498f80e6337477c4489902a205c244406780ce2ea234ac69500621a6a4b5c5850b062e924b2c1e30426092216cc2d9084644ca492c59b0b3a276a483cbc10c962faa481c4a10b89240630d93c6915f1b7c2e248659ab6186c25388130b7d2006a4791f089d71fa43718093058e13ac3fc47e98dc63db440184eb89d641b23bcc58517811d4e3238ba28e37505c83d468b875250ba2e9c02f20ad0c0e40483030602174c3458aea8dff2ecc6c088928da32d9c5be8b4f0b920f9c21085cc8d0f0c341a492db01ce0a9403944bb90961fbc426420d841a240c483888d0102163433684bb0b9d17365a796eb163224e44a88f748a930e442168af70a2724e40ad450990c621940c940c59cee17b43478691018a010c8e987d715b5116ec24944e871b0e345894173b1922f5a0b8c17302e20d521e7ca1f070e3d92001c199000637021b5c78b156e1fea173c01b31890b568e980650d0d095617c8d9e847b1c4c59641b7960634bc59c41498ee61dd445b41439046110443940db8036005c00c89b480d71c2c587404587ca09741de40358fa60e2a018c045005e050c0228b9f31ce01ac06d80310a2e5b42018c0db0292050c03588210b3e00c401a80452e4a06dc0868449194617ac78682d505ce1b0479284e10dc506de5bc8b63008a2e7c21082e726be2d2c89b8b1481b7050c0a48b79008a2e7c03588210b3e00c401a80db18b64edc786841f115e06dc6518d7728be0dac28989e7162a2a1c62e91370a922d2c37f804e836f208462d8be117a61324a86419b924e44fa06dc14300d6208401880352e4a1d4c06d4149828601ac4108031006a0524220943710e6066c4b3845a833720841e7823d0b9a2b5a0a4c14300d6208401880350292066c0db896b288d06de0cd806b036e116c3e889651e1906de0a4806b1042167c01a8ebd036e02442ae85610da106de01a806b10423af401887dc8337050c5e4806b1042167c01a845b0122066c5e98707171a0954526801d1001066e5e484c91d5d05260a18b63008a2e7c03588210b3e00c401a83cf047a05248a381b70fd2328c078871b0a12144c2ae93f72f3e58547868dad028e107c13b8b1503362d2c66b89351bed1c6e2cf88210fd20244368c645028e29320dbc06b104200d40188143047a0f3c0db423d90f61c6a0a4c3cf179220842cf81490da2167c7eb414997c20f3c0db871909922e320a1c06b1042167c01a8143276e3c344c78149047a328cb8a8e7c8aa31e6c3fe423d806a24020a4c925006a01ac0a193b71e1a263c3bc859f29a2323c20f8045012220840188ea11202328c2f396d128be0d942f98551150e13cc31f804f025253a4925814924061ff411e834f22e227ec66c89272d32272a4c7c03500d6050c4578925828601ac01a8925286e1f442e6c5cd17ed25ae3ea90f31d7924960358035104224943bc814312ca3c3443989678fa2221a4b2c8210b3e00d4b2d91470a262002492c14326c601ac2cf8821124a328c0a180912f6e043a492c0450ef2050c03584c9042246ecb354801806a31240464779828601ac2cf8035191e00d403581430ef220042cf9255006224946bb945f0a12144cbcf4925806a01ac0a189018b3e23562ac863c8b9b20842cf9437062615742e64801828601ac01a8801115f4edca9c8f0c90031de40a1806b104200d4048859f0fd2312452647e99042167c2b085592cb63c323bcc14300d6208401a8c5b17ed1b46bdb8a4c875b33345aa43638c261824583414380d6208401a859f0062197c0a1836319c61b421b1c035006201ac2cf88210cbe4e2c01a803100d6050c1d6859f008a3c3416a83630d8243ac79286e3094a617a1b1c2e702850b7eb3994da85ab1d1c31e4143806a00c4035859f1042197c3a98f0d10e61f743f782d5021a328c2f582df0fd2131c270863f28de1bac0a198a906ed0b7e03580350062167c410865f05aa043465185eb008a188c263863f0286011c7cf903085ab01ac01a80310b3e208432f82d5198a061c31f42d58c4a011401a806b0062167c410865f0ea60d8c4398f0d0fba116c4b282df0fde0b5440084c70ef218fc2f5814309c2011c37581e50cae4212400c2d50fd33aec68d86e28e472ddc3918b688ea7167c671465f802e5b021d6c8210b3e453c3ca826b081a36b461683ad1e36345a22dc06b1042) (ReplayFast.packedGroup 6 0x6c00c801710fe20cc7058ed7289a3bf6002897925a60ddc20f8d51208a517277cc02f15be006400d80170c8e27ca76bc81d1d81177e00d8019002e207c92083130bbd3b46216837b05ee272a760c5971f893af64808d049bdb17cc00c801b002e011c02080871bda5c9438287111d7937b604385f30032006c00b8047008237b4011870d252258ba6f6c5f30032006c00b80470082474c760962f1da237b476b881d19193b5ea26860125593b46760962f0be6006400d8017008e010427a91d3094e3ac401789f30d3217d42f4944c9d8318449564ebdb04a58bc27a84a70c1227ca4c0c01b0032005c020806510560de41ce8393010e26046ca8705049207c4c124ead901a1e449c34e898b1a1aec3f84dad909e474c00d801900ca005c18588d7083e109c1bb8979101a2094a26869b010e195c36a87b30f7627cc3d68aab85ce036ca218aaa91af006c00c801710ae35446648665289a25cc412859f1a2d224e0cf92ac8b633ab4087c10f037f00bc4f3410f9d7a370c40e8cab037e370c2cb881d162e067c5b2838517d610b457a8a6f169a235c41a82f70766220c3f18893075608845ea810f12725c3c66b8207041203c469986651b5a2f7482e8e892dce1ad487683f707f228944e788a508c60b8c48d891d121e16c46184dad8b2e08c483d8bfe821f2f545a6881d162e2d942168951143e3dd499c8da707ca2efc5ee8dad021d3ab630b8dc2837f2f540df881d1b8506fe5e586ad16ca2d341bd8beb085a2c5c6e1819f0b2e235c76081fd040e3b5c7568bdd1d125edc6d383e50b7e28942bf8477114a3b444f584cb08c60c6427182d7103206fc1234ed785ee0dec5f5842d15ea2ad45378bbf267243b43f88c8120760fdc1fc8649116d3ab65b28b4d05ee0dec2168dad021e0f9422f8951125a44a41974dad889e1a24756410f8b2e15fc76891611c1609c46d685bf0f8a043c5ff4ed18abe13248b44ec196ca2d341bd8dc311ae165c58b8beb085a5c3c49c8951143e3dd499c8da707ca2efc5ee9161111e15fc26389eb1b5a5e44138844f08a515fe2f385ed0d121a1404b91d30afe3a1275ecdc32982185c2cb907b319d235e5b28b4d05ee235a6e1cbb1162e18046e14ebb93fa29e275cc38721893abe18593d09d5316a40178ec09d4b2eec750c70f176d39f60f886e12c2d39b6408880f01ce4b022fdcb6d1a4224e450f8d5083a30bfc73681d11cfa17ec59190a5173139f658790a515f939b659290a51751074617f8e6d03a242945874e7796ce2ecc5d18b1916fa17eca544e5ba7d2170272acadd00622be266dc66f0cce2d9c0188b58995f185c2cf881d259217045ff8cdb27621a246574e358c96191c5b28a6116a938c633588529c072d9c5be82ff1c0538b668f80311a0d36fe3008dbe9c1b2adc5864dc3962e370c5b24e039a5e2d9c5f58bb316322df47c7978e9bab2ec46e8c64b174927d65d8864b174a5ca462489f49b872faca5f8dbf9b7e32e26e0c8df194a4ce26dfca1f1272243457bcf3315ed36f65aa8b0717462daca058b949b1f19bc6a88c9322e935de873803112d534e61f083db03124a1a677cb5517262e8c6af8b9514da324c42a496b99de25ac5c94d2fa1ca5c14af14d239fb62d92690cfed2b020d6268fcfb317d5341e5da8bbf0eda2ee267ccf85174933c62168b5899df25ac77e4ce7ae0a3fb2671c09305d9336e5ff8d1b01224ec2605c2f71815333e8f18e9507b9333665c842d19975ce450f4c8f98d20bdc9e4435da62e323c3328d3301e23b645f680cf06ba2fec634c66b16b10d766348ccb06b9323e30b85971c7e323a46bcbeb162e2d945a68b7b17f645b2447c6170b2e170430b8597111e1994a138d33017616fc074847700de12b2447c617103a20ec1bc8a61199e235c4948ca5111e2fac58b8b65169a067c2168ccd08bd223e46b892d142224c44d78d37125232945308617103a20ec1bc8ccf019e223c5c88b190c22067c66d488f819e185c40e883b06f2088467196d5239632e460f8a4315922c043be865d111e51aa46bca610c2e207441d83791c6e033c6678ca319c6220c3f180510442172446b83fb162e2d940cf82f7085a0cc423181cd05ae091c0fe92091272287c66648d7b0fe0cbc19a82f72d460bf40ed8a8916a62c040cf86111eea3134218842f1236235c1b481051b56428c0904ce396762bfc59b819f0c2232e450f8a2311c626bc66dc12709b61aa2667c0cf12a225344968ca51946333c65c8b36999f033c4a8892d194625544d7894d194a253c66c8ccf05ee5a8c42b8a8914862b245b28b531602472c218842f033e184432e865b1b5630ca667c0cf12a224b4651894d194a0cbc666c3fb19722d92651cb4f16ce4c945f54c8fa62e323c4a88bfb125a2cdc8448b50991f3eac50f892d06ba56d4ad7435da62e0d725fdc94d194a254449c8fab20ce4f22530c617103a20ec1d38a612592129c5fd4c75ab5a331450f8a25127222946344a6194c24b22605c3e7219e36da530c81d0c2e32ac41d83a7184a38dc43c837915b6165c24c84a318ea323469984c90cca298434c844f0316268c8f08e3f1829268e9fb89a307b929863328c25094621e430b8597103a44646058689019e3d0c8578c8f262e30545a78b7d21ca0f9c8678a60982b581c51288a526120b7c9c093a92c0e))) (q (q (ReplayFast.packedGroup 6 0xb9c3a8804100e61e9407382732449010629c85372f660104b0b4751ac66343c43f87510f4a14e4bd980411afd1d46613879301ce4c123a0c0e7184d0b9eb19887f13ee0c3420588330c360d1c343805103763a643c982770592092a06dd63300ca343c43f8879061a102c97383e1083e062406d83490d0e4ac43c985330a72166431e92c92f6619942f9861b296256844d393af05ab2c3c5e88dfd170d036e18683e103120e94030883308a6024cc8d80870b36165c2cc92ed2562488c2e340878b7e170429c87da80cb343cb19887f0f460c2457d4047811a022c04485de80830c3420583a9298a57a41a4868701ca039c3c991db0296023c0c4827725cd00de7f2929080371dd420088428033021c00bc0171a96177c3899724802f021c02080db11261d04a2b801b0032005c52a85df2e4a37b44158a05114a27ec6a08287124e0c7c0188adf044200dc023858b00ca258c4bc985907ce44fc3f8832f015a2222023c8930bbe5c940208ded105628144528a03135e006400d80170ea227cc06d874128ae011c8e9944d27d2208464692072c5e1994956819f22d6517433e897905ce27aa032c9f9185201042ef972501b64aac10382092faa239c3a094570036006400b803115be25644a58f7901fa2baca3f40418bbe5c946f68981140a22944f298251b2a07c444980190036005c06d804100ca091c16b82d491271d04a2b82210bbe5c9400d8019002e0e1c1c98aab13dd197e15082ee85ab224c23140db81b6382c3a08c2f28ad036e3a0945701b6513441085df2e4a37b400c801b002e011c8e982d512c60e1c4158a03135e1d444f993e9191a197c956962f0cca067c33e82e7a7de0b9a3a8c7411dfd1bf666e87a30f1a103c79442d58bbe036ca26841f0e82515c41082212e4a474c00d801900ca005c4bc875105aa0ddc52a83e711ad036e20f874128ae00c4110801b0032005c06d89eb0dfa25cc3a88aab90460b524b9cd950036006400b8973243e343a37ec74128ae006400d8017155625e44b184290856021c3a0945712c6006c00c801714aa177cb92839300622b7c2c58ded12b2252c01b882b13f627e43f88c2911ce1adc35c8677182e223407e86fc95571d04a2b801b0032005c52a85df2e4a036c4f5841f23a60194c2b83e710460ddc46bc0332931036e3a0945700622b7c2c5841f0442177cb928ded0036006400b803723a601944c089fb19b2350406d89790ea20fb497f882306da32cc16a837930b22954956828f0fe246fc444808681b7177cb928ded130227ec3a0945700622b7c2c5841f0036006400b8963085210ac46b80db12e629544f6808692e7006c00c80171b2a4e3c237814b00da102479448d78bbe5c943a0945712c60e1c6f6898113f2239c0188adf0032006c00b8959129600dc043867706d2235c1fe83ff0ca222ca46bc0170032006c2ef97250e82515c0188adf1bda26044fd8cd91a82235c6ca895912963d5c32986510ec622cc3bf8d913049235e4ac894b14aa0fec60f86530ca20cb414788b28a0f162c33c90210b9e11c428348bd8726056a3a0c5df2e4a37b44c089f9194a213c45e96431d161d0450189af11ce37b400d8019002e256401b91d300ca32e442b89ef25a6107c218842f06ee58d4412944d0d2a021c956905f0d021ecc0cf80db06d214ac3548f4d12f615c48a78a5d15bd22f6745874113f232943d6884f0036006400b804100ca1994337866b10a251344b988d7117a167c95f84530cbe021c6b3880d0f66036c17387870eb21d6c28894a304ea028414a82468e8327e465287ad0bbe5c94427801b0032005c7058aab0cca19bc3358851289a25cc46b859f257e114c32f8087070e359c95e80db07da1d044bc4aab93f232944fd8cd90f5a213c00d8019002e25644a5803723a60194b218cb910ae4b4c4f7841f08620ddc6d6880d104a365434a808708061ecc55596c69d17177cb928ded1d823a2c4c04ec18036006400b86650cde19aca2689730b3e197c41292bf085a177cb928ded195226024f2c5df13c9345e613884c917b204440b801b0032005c6a88857289a199468b419b825a0654212867b01f2066c45e4e6f85f25022648ca6d0cf2324234fc58b0cf239ba2efc69f0bbe58ba6d9c5991826453a2efc5df0032006c00b804700824a4430d89f3005e3dea4c1c6651f511a7e00c801b002e1a7c2efc01b0032005c2ef8ec11df1177e4c1962f0bbe4afca268db32836515c6df92ac9b67177c95f944d0032006c00b89f3255a36cc77fd45700623dea77cc9832c5e006400d8017008e474c30c802f0bd23ac434c4db381f64cb46d94983a55a006400d801713063b0477c944c9d8320747604efd94da243450f93389df33be4a2b85df1b7e4afa2a4c2f70a9136fe3378dbe9df3006c00c8017010e30bc4f5989110fa3b52617c031185d3b5e17b91fa9307006c00c80171dae5a144c14ed78032006c00b802f15be27cc3278d7513d5177e00b80190036207c77c8ec1289a474c0328c8b1b2a37b434a85df1a2a00c452a941b01b62b7c043962f0d6a162c33393e68bbf4ab40cf80170032006c40f8ef91d8251348e98065191636541c894570bbe0e9c76b8efd13d600cc1bb92c508a13b0630b8ec09dfb0d4477e4ed78bbe0e9ca2b92ad033e3be48e98065191636541c8881f06a2) (ReplayFast.packedGroup 6 0x84362994c81c303842ec5035943e53d2819c1910d2907467c781d0a05b1b140fa44eb89d60a74176501f861e0c44044501b90f240944389481202b158c34a500f994a5612804c02f172a2e6471480a9160e067c77bc66b1a992b9e406881113c12a6e33394a8924b0c6c04442e5a84a2e4454d92eb033e0b945f583fb0b52207c1d3883b1b02509402880ef17220e44492824d04922f5c16b87f705d6084c23286eb0dca254425484a10d822434039808914ba2f0409e9488924b2faca128b9103ca197432d8925033e2fac1fd8af9157229cc7ea8ae71262350449689af129e28445698f7508ca107c1588ef716fa430c9a983691eee22ca77bc81f06264bd462488a3053255a2573c1cd0b32321c19a8b7d019e22bcad5492f96fa2b9c77b86c1125e1b8c37284a9094207bc0f2807323ee0222497cef71dba2e443c2892e9def2df43608597124a2ecc77b81e5163243ac37286e717d61d8c2db83f3201e55ec5088b671272378a77bcb7d0b320be4360831f166a3bdc5f583f31fc61d8c80486e7039a403c508892d220e0cb2807c84317d540263c28be5226a2cd27f1c6c10dc61b94ca48a29250215743ad4ef78d821e3487586e3329228a4940855d1ded28365e68a0d063e53bc7f18599124a3ff4803c7852ac53ff613986c10dc63e7c9408a30941b0c7ca778379179a1b0439683a7163228348b088a30636022425086e3311a47445f597ab1fa928365b386c1102e165c4928bb304e6079407d90eb0dca072c5f5876303fa0fec50693489fc71b048b088a320de0c6c2508088985f186ca128f0116ce203c91e8b7d061230ba06fc125024e02ac06f4fdb8f9a1f3c00c4959812225627c2cf8515c62d627e5c81d0c3228542f54fc5861a0f82274c3ab048e014427484ef09113ece17f91ed1fd93a067408a1c9f5b2fa43828bd69f3f204c7cbc75b0aba1d7a7bcc8130b42167c627c75b0ec214cc28d4a69a01a32e250ac5a30b4202224dac43d251d268e048809308a1264ea58868b8d162d3c7cb8ba3284a2d9c30d899310fe2f945308bb3163203ec6278a152f6644642518499019e3d0c4da841f134528560cf8bb301f618041bd82f7157229cc5e08fef156e26444cc890d0c9a350449f88a5135647047bc8a1532311a2e1d480411c522df45d98a6925d620f441b8bd716322d9c2f9861b101a35dc017868b1fde2f3435689f094d321fc5348ba31e02509430d890117ae203c0238e779a4a262a534c3a91c5216a453480eb1fdd29a61d48e291766160c2d4887f17ca01045eb8e7714d264527cbc5a9005e41327c8c8790cd62e8a7c5c31b26693dee71480509ee30f841ed818908a53db63d992589d7f23bc47888911d7e22627b2cbb71eb71c345dd4f558d220062071c0e30111338617b8ce09e6748cc62480889e532f5c5b38b35190a2df22ecc3a525ae07c478f881f0616005449581110bb23a4278fc81f06160e9400a808f031a08648e340bba5ae0c2ca988015017658548cd970d197f128437345a58b4a32fa786c2732f813bfe3e3843510a93be635b909093c750fc04789e29d8316742cd8089102634c2278c49909e13a2e58986051759399637286e303e612a40394e39962618345ce436386c656fa705cb191a522c5a4d6c81724cd1fb64d687ec9bdb169c52cc5a501110e361c68b60811b3e2452c408b8f622f82044c089011a022c00c4dad8b8e17142cb86209b2b04e43214d91973e193c5de4d4baa922dca67dcbbb198f192c5f14cb3996a3ea2646d5d5293a190a617c5bf0b82128c073807295bf27b44fd4aab998e413a52acf21192629b20aec1d3001228e4196815d201127ce44690f508d216d200bc6910d1e005a4f7c03b007a4d2454449eb90a60afc42b49e5a94a2d4a4d2c90132cd260659683a716bd25ce3818bb68893112400c41b59aee23d4494831f07ce0cb40da94f72dbd25be4b78b2692c71c1c5ae41b5836a2e5a4a5d9131739011e942804691cb54e4438856310e5011e023880f1e0223920a7c14f014605aa472d18f0082558c4729252808f17040728065008e531457d48e5ac0e287cc7289390e0661ea46bc5390b7d019624c85be8083102c186963310f221fc020801d003e25cc032894b0b3a039446b8349244a0e94030883300e2170c4d284ad028223944acc09308a5252e4b98041003a252cc8880e112c625624bccbbb176a1c645c1497380820074205897307e225624b9c041027633746874959861a102c1f089592e25258e6138d0e92b30a6c687494b80820074186840b244a01c49ec48d780ca01042d1881d0dba58cc43c830d0816039471c861714c2113cb3a8e9908a60f8404980c3260d224e67d89a68ea30e941a446dd8082007c00e963310f200bc2cc8c4926025d6c73290ae80cb010400e830d081633dc05e96db24490106b19887f008200bc032852581b6149489e45378c8e2e72292c70320350b9e3238b5880cb58cc186840b05ce0d24419806485cf343c3c6840b061a1494020802f0ec658cc43f887932220f84684824f083e036c8fa95ad10aa28744e796032c0a582206dd061176d0196205830d0a4a013c687963310fe0d2494d882f03d61b8436e80471032120427a8d8c8083343cb19840b008233743d080e70d0e4a6c41986e10b8d01060328d0f2c6621fc186840b01b6)) (q (ReplayFast.packedGroup 6 0x4ac33593890c8e40220dbc1b7103a04ac1d38e2900a2092ca1f82c522b24e4404441b78bd2298401785a3011206dc71a8b588b471fac3bc931714c204ac01786c503ca43ac63c90b113ee24d4ad68cc50b02287c47b86b51dc506de3f590ef0bd21de498b8a61025600bc2d1823f00a23c9485881b7039a31e412386ab05ae47fc6478dbd160664e41f3988508b9323e0cf80d70c8e302c5b741b7a62e33844a88c8f1252408c21082df210e1ad40db88f499c324b4647d09f212131d6095802f2b5a331450f892d19c108fe3f5877914c204ac017881d1c52186449a86c10f1a43ac371823f329212949ca8036926b04ac5308d3f10f234bca6c89f7005e38a41bc8619262e207463a90b12e8603c45118a250bd626bc452866529b6412c9978dbc8fd7523c1d48f7a8ef32984a49812b005e2cf43bc884f13ee550a2f4ca61025600bc02085e910261b14360808927ea21e449a87eb173a2e64a498b3d149e2b5454a8b0716aa2e6c5ca8ba305ee10b499c8c811f22388c50e83e507ee0fe46668209139e213407b902b0ec63eba49ac10b1c0d1fae530812b005e010443c901d0c8e2eec5858bb717821fac49a870d1d5124d633283911f965d940788df7126a323a3f5cbc117762c2c3058a9d14ae5ad45118a25135e22943f550b78cd63c724fbcd3f10f21a2a2f4ca61025600bc40e8f8b01120c640f281cb2d5a43ac3738c790dca093c4fb826d1a7e18644c784a50ec6211412388790ba6148427184ed0fb256b42f480190aca1994b5a8a1d139e428c77196032163191c5dc50a39732580c5cd45e9826e3d4c1ee818d0bd1427e98b8e25203942465808aff319a2c0a843cd41129e45ac3238b0a99c3191c5858b4119c22d62815c50127e53ece3088b0291f30be447c4f0f88423eca75fc66b17293aae5db8585173136f65838585161535de5ab858b16b135d638a8bb699632ecc2c58bc0981f57245d14a8796da162c87d49339a5e2db45848b3f16ae303c65c487f96fa2a1c58c477996d60f9c6de41b79682161459e41b5a0562e4a095cd7510fe421c3c392c5281a212c1f2812b036e20dc41a83790be61de46bb8619036a213cbc0893319622cfc0028b6c9963213c0038b39299a2dac97c8acd151a291c581866f30f2035c07a80f9066a24a44988ca511ce23d467e8cb113d645d417d89f3182d06d6095887f281a06dc41b9087106a35dc30c877906f24b143c38d75036a00c480190b7213e1c2406d41b5969e2f345ef8b7d0d5e06d26bbc12b216124ce86786af000a2dd242ec42716dd1de6095887f036e20d430d90b08c4f3c8459f43379aa22c920dbc12b210e21fc4258ec7281a4b143c38d75101e06dc2e0861b1af906de40f93172006206c697881d005e25ac47b880b143e24fc42e8f288257421c3c3887f258a04ac40d940d25d64c5c6ba879f10963b1c0db9003103a00bc4b5880b127e23dc50f8d2f10ba5baa0dbc80f0b82186c2e2883100a2488c01094dc825721fc975908710963b1ca0692c50f3a35d419b858102563254873412b866e21fc42592c525d604ac697940d262e0f9407581b70c4e2d0458590d1172906de43f92c5281a421c63d884b25d620dc1bc812b1a5e0cdc07587791e1e4c5c1f2815112660d546b28d77016e00ec69787791e1e4c5c50f8a1d125a249c0db8ef11b7a191c32a81770b0e2d0456e8ebf026535de42b8778926734bc49c94c6819b03340444337a10e21fc42592c525d604ac6978787106e0de441a940d262e0f946ba83370c32186c3458f0f1266253449481b71aee1374129866f161124ce98b8c2911ea428c7554337a10e21fc42592c525d604ac3c388350be620dc1bc940d04420f946ba8337200624ca6bbd0cf2db21abc5888d9f173524ce98b880b126635dcb6c4f0fa62e3c3c5a84d77a62e00bc40588e91266448c6de8d7716762c145688a329aef191c7664adb98ce2d9a19bd08710fe4b14975812b1a5e1e1c41a85f3106e0de4a0693171aea5ee456d8fef200643cc87d88f7101623e450f893f12325bacc389091331504ae43f88350be620dc1bc940d258a4bac98b908710963b1c1f2879d0f0e1d8c6ba8031066e23943e98d7718da506c3d687f300a2400c873858121e643ec210812aa1f72ce45b68b7116e62dbc5b4866724c543ce5ae8b5716a612e466d8ec4a1cf171491192fb117d04ae98b812aa0032cfc8009620825723dc4058fb3128a27444748933127e37cc0fe803d077e0ef4891987119f2091c0d6873904ae073428184fd02563adc5624d77909e0cdc6bb8031262e35d4801880b11f224cc49f8919036e661c873841f327236146cf8665167e369459b50e7a62e202c49f864716822d6467c8cd6836f2d440db8b6aa1cb2bf43848b0ea19f43f45a14c6d90e2064443747d380321a543e98c6ca16f2d0c5b881b585f206d2858cd751af942965db87071705041e5be82f9169d010e0838042a1471abcc3847798ef22e8a42ec81b103a3fbc40f885d21461eec8bf9339176d428e5af9339177142462199536a1172ea433c8bb6a11346d45da49f196d62e4c5aa94d513e1421e43f884689d71fa427586e4a0ef2cb43b68b28a0df0b2410c4c8ba38e4a9c6454ecf8cf23ed2724ce4930163b3c00c506d967e40043378031169d00de01b92910bce17a404893c4a09b) (q (ReplayFast.packedGroup 6 0x1efca5c4979901a20541b981c5002920068ab8b2e8f7f00c45dd45b18b360222289c513255507661c182f703b1135e0ae8de683b3076426ac15b07f63d7a20ad1291da10ffe5308a8e867b16642df85c12912128c3ed431b80622e445eb80511af200c44008bd6860700c4c4d802f0606186cc874303802200c4017822131366324312830306f20ea41d3810f26620ffc72a8bdf1572347c19e8b1916ce1efc3de8a17033e0bdc1fd88a506363dd423281db08563bd417143ffa6621eec5548ae914c626045888ed11b7e033c76c8baa86070044018802f1076207c40e85b1313e0ffc18187bb14ee2c42181c02f0062626c41d881d313e207c40890030b32189472a8bdf16322d9c1818ddb07ca16fc2e09489298a57a407289790fb50c0e1c280fb0c022f7c3de87bf14e6284450b8939121a229461783032c9a23dc6228357096a163c60d43ff80622074c4f881f07fe2f7c4c98b1087ff207c01786dd00624cc4c4d80110b62207411098c90c4a054c3df87bd0eda395455c8415067a2c645b3842b142e067c17b83fb0102229418d892308ca076c17141538062626c008905d0eda1eec017859902a62ea440e86171a6a20ec81e8379074e307c5ae96a919b25e4a0a9c01120ba00c4c4d87c30f821eec0178c6f2c9a17f4337876d264e2dcc2e49003005e16645878dbf033e45fc5ae97b7074e0c4c26a8153168a5e84645821320260224291850d2d1a0dc420f8d29269a0ff41ff80f9212d13563b684d709aa1aa44d589a91376336436c8ddb183e07341f28347168931bea128b5d189336fc5874c0d833a1aa20a9d32716e60fec60f8d291422107cb54890d103e0e9c189815294ef207c4c9cdbf16bd1e96008803113260e9c86b83a9263e4ea401794fb151e370cc9380fb0f49264e0178993208e186c4fb47a595c61e924c9c031002200bc5479927132620f4676861b21ae4ea46df951e932700c4008888292f3127404447a58062478236ed0ef16020e4459b469b885a2d3a20acb4f17d60fec2e6434f99b62d5a19ecb4f1a3e307a18dcc1f07f659dc72142a196222e6c89b8b4683875b745f24011802200ba019c3a91819004609580310b32004401997b324d617cc30d95d509f6070c426876305423374073889b0cca52c4ad696b5143a288c4e789af27124dec16a42a1825600ccbd9861b00a200444de81c3109a166493595d50a661e941528833054209346bf41c380665ecc30d80510b32004493595d5137a20b4419812b108a03a437581c32eb65df419e850d103202240e282491afd070e2cc95d51e86264c773920f304503a60b482a3068a1052019c011137a04ac018967f2912446476c81291066186c416808500a203a42548033108a262c0b291ff082a3fd4151829f221a20541268015063500ce018948909420144094967f0b3221340538cdd0dc2206409e834f006647fc19481c304920c6eab1927b2b5a257a074c011137a59fc88c882d0c3652242cc812b20d61afc6e3863c80231b7409580e900222f1c4fb861b1f05004636e812b169200442cc8031162627dc30b831b17ca185c4168bad2972451c04486c32b562d8407d8ccc81d3004436e8599025600c453b8617105a25e4935889b1e863e84907869b27160c6c07492a3132601b41ef914704ed0c6e00e831a932703a4951986292f329dc30d85f3132616640959489027e25e4835863d0cca5ad451189af05aa3cc49b94a778dba27de2cc97f89327166401889f70b7e522409f8979179a63a4095899293ef00c430d996892f312a466e93f8863716640188147063631249078fa10d364e2c2374011805e212c9fb972f002124f62228018926b1aa47258da48f8b1c0c5da477987c23a1413b40c3862611040a188710ac652043ee93d5059a261c1f1840f0186052a2f4c70f164d179e0958d8c859f0b3c10e45a38256279a2d0d58717a91136226893d15fd11361c8839b163509be22685970b3e04ac06d826f0b4200dc6c645a18c8e25e2137c12b0b2e168450a826f1739132634787d11ce111362cb859f13cd09be3868e93247224d45c2424b962e2d945a68ba131062dea11fc87913cd08e650a826f1ef1025e3ea87d7003100de01b8097036f1684010801f103a38a430c84c7074e179c2f6818f0f89025e530812b2a862984095802f01b6191c1628bba806f00dc0db8a61103a1b048758233315238a47c58f24806f092c0db85e9109e1de469f8e29046600dc22682cf31b20c6436281c11a7a3dc201bc1b71c5208cc69f824b006e1b140e081c30b46373c3724037836e38a411c881d049604ac30c8037099229840178a15043e022411f808f0592522c34c80971f951de612581b714c224d4c6c8778926b1b148054779909e24d4028824b0fd606dc530802f142a087c0448ce90126023c16481cd09961a64aac948b18ea1de249ac24b0fd606dc530812b005e20741bc823318f2204c362821f31b20224049808f0592132c34c85f12ab203c4a458c6e8bd3092c0db8a61005e20744fb905710f220dc1198c790d8a087cc6c954e8497298401780db074e38a49758879025641241d381b70426022453b841f103a285418b88a314c204ac01795ad10aa288c4d7913d074e38a4530802f04960b163868b82849720740db8213142a022418b88a32af617cc1d38e2914c2) (ReplayFast.packedGroup 6 0x53f434b40179036005c3da85de89a3134407045f9833e2c5a268c6c10bf213449ae85970c2e0c5418b85bf09422162268c69109a11a5e09b969c8d23186c253804f23be3b722fcc02309a217661d58ebc8227314408943118c962e0a11cd98b2c4a17446d180fb1609008e011830f0622022440b91d101c2039c48140e18f1a000c4f340278c962eea011c0231036000c3c7878d0d822784013823925b217642fc80e113cd17e636081eb1d1e3f84a80821c8bb31f5c3ea87490bbe11141ed423984721b044f084d18f0a363211cc6c113c2009c011881b00061e3c3c687850bf208e4a9c84d109e7186c4f344d1809e4bb49ae89e689033cec5d042398f0a1e3c011881b004e12042fc86c113c2013c40c80030f1a134427988331fca08e2279c81b192a279a11cc83310c64bb4348823889a31b044f0804f004e008c40d881910e650f443b88330fae1d249768e7d043a072c50a44818d82278402780270046206c40c878f0f0a49bc41d92d70dc22854070861d0bf213cc24084d11f7617622fcc2f30aaa1766a9c943c81c33dfc7cc8088804f1b04011881b103227843c783a524de4b5c00a80c70bb1008e8e8878f0d82008c18692d9004e0e946f780e1069116c633c842d16ad03ae075870f16662c8c3278b26804f1b04011878f25b2009c001878d0bf2203c4f38f7f0b6117e6011830d11461e3c011878d25b2000c8e88e6d13cd009e18686c104e607ac78d95011ee1008e01380230f1a1e144418e012ea9168630194a8804f008c3c680030f0a220c7008027106d0e363358bb6804f0de41d2967b004e03ac1c6864f0bd22eea1c6d6ff0bf103aea468b9881931ecc84540239022203c00191d10f1e1e343c28763004649bc370974b15ce207c40e967b004e3fbc40f881d2c0e287c50e890d19b24bfc71d402395ce207c40e880f06f2008a013cbd519ea387c2d040238f1a1e14b3d8d2f1b860324a7a8a1f127242046a5870d0cae5bdc76e98348007474401880030046009c07585992e9a039c60786e10b822044418834a804f1e343c2955300461b0434b9751154e0c2c3c68785000647443b18027071a27ec66c884307ca219c7368c0e90cf4bfcb29469780461e148e88a8f185e1a5c2f98aa70b920d8c0738e5a8d2f1e148e8878d00462a3c617898d0b3e1a5c6378867094e5d321c6c82b06f20e3439293d12291219e433967098df008c018878d0f0a000c8e8876318de27ec66c884307ca39b48268c750cca48cc52c863e985f2f4c5f08657185e2e7a34bc98d0b3e2a3c01880230f1a1e1400186c1181e39d434b80892466199463a8c8b18de3c52645c49b2e5531d64fc8ca52c0e60da637c82b06f23d1485d8d8c931b2a3c01180310f1a1e1400191d1104e009c6078c6f25ae0de441589f9194a52bca7a965308662632637c6c1004639d400180310f0a022428c9233254a3e8c7d08fc8981f1b042cc85a71efe303a013cbd3004e2f84617d74d094e5432547c78d027b1e14aa940238f1a1e140018763004604f4a16824126f24d4c50889fd0e16264e88e8b0e827b2f8c5bb8b4926a6264c508402380621e343c280030ec61b0409e8be317ca2f845bb8b4901d64d4c00285990b4e282c1ff8ca52972581c40f809520fe008a09ec13d151d306e7d98b68951f1e34017951c827b00c43c6800323a21d8c2d3813d151e166476e8c1b0c2e2fb48788cae983700c460d8bd517ae3caca5d964f1a51306e2cc8edd006262f42cc8edd32b630bccbc413d8006169c2cc80310f1a024c60d8edd099631bc7d099610b32000c2d391d11b3204f40448095025200c43b18c7516e62f5c5a28b5d18f310ccaad4c758b32000c2d391d11b3204f4044809502523b74018876332f230bc5a78d2f2ab531be2cc881d0c2e3b6465791632bb930be3d985991dba30bc50e8cd926a647e2617c59910a6308c3328d9917da04f41a780950111306e3b18a8e981f1a5c044438d86f2303c5978eaf0719303e1d08b12951f2f9c5f48b792a8e2f4a52cc13d011124be3b192fe8bf32dac5ce8ba3181e2d545cc82ff2ac9169e2cc851909425ffa112c5830bf235549344095903e0ca2041c92f169d000e0018083005d000e3c28095044a199400180830cae169a3dbd3cf17c9169e0188763173a2cf45d183fb10863bcc50543818ec614643a7892507c60f8420f955e810708948e8813f0105000e04a878d0f0a08948e8813f0d822f8c5f380031742020e2cc8643241e14643a7892507c6373445181910b82177434a400395ea2ad40188beb169a29bc33286090106169c5b28381105627e45018a05194a26bc45292f1085a0fdc9d587b72156000c60b45a7827e020c1f28f0d0b4d020e09f808314b22d942d3ce270b4d296617b8d63162d169e09f8313136a006421f83e30e9e36549808a5881075a74139945503221d842ad8393218a5cd404194ff13f62d940e697c6844b474409f80310f1a1d8c6cc802f1e665a74786841f07ca18fc320859f0a2e5cd46e18bef306e34a4a56834f070e3d5a04ad1d1027e1e443c792d9044a3c343a780950c8a16942d38088812b1e448e8813f0f1e4b64786830d1d0a3d4c04a8018844b1b041129794812b1b04a9080950f1e3d8253bc5830bf233f2492c319124928ae42686eb07ca28aa4c9c9fd223a2c4a3dfc5c90cce))))) (q (q (q (ReplayFast.packedGroup 6 0x207477a8d07005e3cc630b8d2b06b93cae41f8f1780623c563258d069e2319bc1d98e2722f2592a77acf8d107e0ecc40e864f1cba185c758883b1a3e0e9c1ae4ef39c3e35aa777cc930da93aa633790370062347a749c4d31d1f1c748ee4e7d8d064c7273acbab0eda2e9a72ecb9b0eda2e5a71dcb890eda2e12632cc651685389e588876d1619373e6e781870039373eb2a81870295373640690169b9302c483a4d73885a22f233fc67f0862215a61dc06118752c7e2ad9032950f3b0483d4a07839a35ca432c18d02211e3e7ce8088823f19d4c5f40619b9a047c58f8b7300c237222fdc10b17fd0186030811f150e186c3fb84a7009e24ac27c84f50aa60bcc3fa886485e7129cc8d82f31ab61bac038902c80c32dcc08f8b1f2aba047c58f8b7300c2506c6e44061823e2c7c5a8878f16720e0c6978b7d150e2dcc1018a070c363af42538061046213d42fd8b750966389c6964a07823e55123c7c12b16f62dcc08f8b1f16a2080c3c747f7920232523c7cb7d16a2291c5668a8d1a5e144a08fc7f7023e2db4530861716f61e3c5bb8eb106ba2df23c7cdcf07522ce408f8b6d14c22decb3387f716062dcc5038b5116fa34bc3d9878e823f1fdc6e783a916722c0c5a88e3b16ee36fc0cf8b7d023e00c45b7858b0cce24d4325856f16f62da443c8c949c772c0c5238acd151a04ac5bd854916fa281e0188a069b9f1fdc5a88e3b230a2db472e887d1b9d39765438ebd2a7938ee3fb8b51106e38dc40d8b6d1b9f373c5be47f7950e2dccabd83a7284a4bac30b8b6900a22db425c8e3b16fa19bc72e881501ca128437180c516ea3c743868a1f16ee270c3fb8f111a59397630b8b6d16fa19bc5b98b69097217cc40f8a8719762dd401186c10dc616dc40c4cbb9e3a287c48689c30baa32ec6964e4b9d5e61b496b8e438d86022271dd2eb2af617cc5b98031186621e45b78b770d2238d67258a5c950f2dcc5b88dcd2d222a1ca1298dc986721f49754a87ad2230cc0188b6f103637345a8930910fa229ca0d88351c6e17cc5434da19b42509a619cc331c6a2df45a88b6d1b9f36fc5814c3396e637345b88dcf0c366372340c66f143e19743408d5513d630ca71acb731b9a38d430b881d324234ac58f4e3596e24c240958b7b16fa37345b998e306bb185c40e812b19561b741ae4e27938e271449f8a2106b2419c7d54dcf96e62dc4abd98e29b9b00bc8114dc7a1d63c5c1f84dbd8a9a0acc1b44d8fa03e0d326bcd3f103d603b26aac4311ddd34f63dc842f10a934865b88cf58e0a2dca673d1d11cc9338630a907a826b010c09a80cc8c5318a47d74cdb90f22302657c0ed1031080685e820097f70d445fd451386f6144a499c84f1265219e41f8866818700c4061457f8b3e15fa16fc2df16e5323e17b94e6991b213cba24c8b81ca576211cc5c9047131d62fa8d8e926b180449a4c6f8256406a628c66f269930d607295d6985f36fc7ea4c0b86f6302a607c35119cd1cf60c5873c8897205c64642db8bea0b6a012c60100490b1e163844a95cf0504b914a4b94963d12571ca152bb92b5e6f6956a80670c3c01949b59cba24922cec31313690c5e2cd910e81db166c18b40e5862a03b2044c0e5011104ee09d8088826b04d4044414182820222085c10b0111051e0a38088817f02fc04440cb81960222060c0c101110c5e2ce8088817b02f404440ed862e0222063c0c70111007e00f80ec8297007c0a5401d803a052a088c01d02211ca65958729170d2aee5838b0b0c9e2c5a547c64b1699283640089e58e16512a4c6c13d1f3d240e3858b1291432c4c57e905b16051e460f28244827b1e34062813c8f1f320442a4311977e199c5d840c58f1a000c01189e681072494451402381c2000c3c787850d8213440418023103a185c56b957b09422ffc1ff935d24560312011c0e1004655ec2f984d100061e343c28cfb1baa105c2c5866706221a443258b8e862326ac486864b2b9d008e07084d100061e343c280230be633ec6ea84170b16199c11c890d13561a441888b8e8d23199c2b786a90c9617e2011c7850f1a000c0118cfb010616fc25080e109a21d8c34889251146206c6e18883107a53bc325898d1ba91a469068dd5029e27944358a06829f192c585408381c2134401180030f2247443c687850ec61b0440785970b3a166c04481e50dce16dc2dd957b10760de40418cfb32c2053c55d4417858a2eda0a7ccfb00a2205c34884172cce053c421808f1422285c1778939114a091c0fe89e526925604690923d32711a4634882730faa30d40e5841f03fa307c5088939255603263258b588107038440786c10b3a166c04481e50dce16dc41d957b0b2e1604268802300061e343c287630d9a22840648b4f141a020a064c903167e2d5c5d6842d0191240e4818679131b3e145a04903ae8a287c50e890d19b208e44818603183e2cea481cc1f15fd22865f18beb17aa2efc5c78b1717621a7e301869e89a33b0476e40eb90a63ed4aa640e18f0a1e3426880eb103e0384441975490c7193c5dd485989a2401a075c78501d63632064cc1f15c60fec50580f11a52329433288551a6603223dad71717d5176634d8b3681d71e143c6802309a217640758a67155a2bb45f18be516922c4c5b093cd11422e72075c00301d51a5e0c2816a8d230074010980d0bbe) (ReplayFast.packedGroup 6 0x186c323894a8ddf14dcad68173198e1ebcc3780311772162c58887ad17b21d2c7598665103621e441b86ef0e1e24d44c04cc7ab5a14dc0b98bd910361d2c43c88350be61eb466d841f1d66199441b8c6d161e331c02083a5075223945958695282218644aa89af05a9331e58795ad0a6e05cc0188bb70f5a2f643a58cdb083e21e440d909b198e030c6b48b5d1bca2ea2663d09b2b5a14dc0b987ad17b21d2c40d8879161e20d42f98cdb083e3acc332806129b644dc4aa8b99135e186c77a4bd98a6e56b40b980311f72192c3d78bb697175a847dc4537ab5a1eb45ec8be500622eec66380311776206c43c8eb318da20dc1bc8537008233b41d4806111ca2d8459786951c6e2e742c28bd10d6a223a29bc81b10f220d466d841f00622eec5898b491e8a2eb470a844100c22f4429b861b1d1e2e2a7a2ccdb083e21e46b48e3729b13cae8bc8dfa9e2f10c40ca945c9e2b46945364e1596262eec70a8bac9e1f1ebc5968b11235e2d7a4a5c94b17313bd616a87af27113aa65898bbb175a2d2470acb611bcb379455b4c4596822bfc59b8ab71c2a3112747ca5d320626623a5cbd517c61ebc5ee444b9cea166440f91630e963e6436392330a322b0c35f844b1db21a523a5c599103e039440c8e8f0e962504aea861b24d64f4c2564e8f8b3200c45f2881f1d523a3ca1298a72cad3aa60728599103e458c0188be525921714aea80892c2a145cb2b889b0d2a0e9c9b24e8f8b32207c8b1803120d612b4adb85fb00e23e8c7d0968a9ceb207c18992a51ce907665528ae514be2d74b5481d89ceb166440f95ab22c63ccc0a3859d0c86483c00c956d1d2d39b63938b829cbb185c721c02f092d312e6258e850c7e190c2ad8018989705146254401880245f48eb4c1d902e16fa533cf43199d272e4e58031004d272e03082f9063e2bb45338aad16260de45f28427000a465c0ad89cb074e2e7449c8b61183a598c08b8bad17f636da27cc0dd00124382179c4a70c3613e427a855305e5300e25c8603180538ee2cc97891f0214443c486432d9a051a3a8c30b0ea1389e3628e42996f128437448af861a35e46878cdd0f42039c7369571115e206258dccb70669042658d810920f135a64108e7110e2110c7aa41098212348e59e802f2039042658d8b45075604243848b429a3f62c499c4109968a3af40844c998cae2c8a634c70f177531969d898a3095a170a5f6c2f7085a461c60f496382d20f7a2d0cb8f0b422c5a4abc715164924f65c48f3d1715235658580d71729223e1018f0e905f1f442d9c93d204913de5ad85b309ee2d7c1b094e52836186c7148b6716ba2d5c3dd93550daa018450e864b19b22d6460f833d06122cda27bcb5b09ee258c5a944f796b616cc1d48b3706c2506c30d8b67183e282c65284f71a7e1db61a794c289ef0d841d48b37183e282c6528b5f105e2d7482f8f1d16ae199499b8c6886c3389c1b08e3b1f1a20fc6b4899b09ee1db468f941b11a91db627b883f1ad2266c1b08e3b0eda223c691953b070a255c72e86011cea20745f68c651e0241dc1018e8f1b4e287c49c89c306b234b40788c989d1f3a7c5e24bed89ee20fc4478d232a760fec640869d2985255e30584f6911f13dc44788d58c163972447c3611c7620fc6b4899b09ee17cc495884f284a001c30080611cea3c54189892b067a255c878843d04c643741f144f786c238ec7c6883f1ad2266c7478e5d2836186c68f819f09ee223c332866b1a0e23544abc92b17d9235641f8d6913363e341b08e3b1d1e3974a0d8d1f033e13dc447866b1a0e199430d9200911f0d8471d883f1ad2266c30d8f8d103a20ec1bc941b1a3e21043258ed92592341c447953b12ae530a447c61b12565fd227bc83f1ad2266c7c68e8f1cba3aa40cf83611c76506c68f876d1cea3de46df8d23284a41dc27b85671a9a223a27bc83f1ad2266c7c683611c763a3c72e941b1a3e39d46df8d23284a186c02784f725da192c683859911a93aa641f8d6913363e341b08e3b2836347c30d8e37106a39d440f8dbf1a453a3e41f8d69133616a4017864f1a0d19ee2c5867b01f217426b4c83f1ad23c5c68f4e2d88623d1a6b4cf451ad21db43828bc50eea2a845708e2d13f2329498597731e3938b6716882b073e389a716c76d0e0a3e22278c4c709e10d8641f84d306c23a3c4cd4bff886249fa447c7091789005e43e96cb0992005a1b0c83f06c23c521b2c87d19d90d867168e75005e4b247168e7509a6223c0178617103a20ec5ff883f0062167c6958cd106c20d9400380611d4e11f497d810b1ee607241ed488f805e00c47168e7509a6223c7b0876c911f34d44474e2d907e38b46918ea91a0e00c468f8dbf1c4d3aa63b68f610b1620fc7168d230eda12e48018f8d1c4e3bb44c8890d143e3aa468f88a72ece3192754d53b1e4138b641f8f15107e38b47548c65074a0c2c7b1881f0eda12e40188d1f19764642716c66f0cce38b2754c76d0e0e2f147bd83a71ec6207c25c85c9107e3bd47958ea900c2347c1898cba9ef7134c6be4f799f1a20fc43e866f1a3d3d8e3018e269ec31c5483b4dd39ba61aa27aac68f1ea93d7e0a380cc9e8b1df43b98bc491ab157c46a4f3b8bfe3d8a788c6890d0a006277ac83f1e2a3bd418f8031000d1db65e1876d179d3bd67c6883f07663cac68f8f111cea)) (q (ReplayFast.packedGroup 6 0x272c9a98c871e7a1d8c0e690e31f71278e6a08cd907e620fc17c89e310760de49a98c87065e1d8c0e680cf0dca204c2e081be93c705746a08cd9101a206c5b393530ec61b940e68ac692df12e465d47b980f604ca0aec92705f2109ca7189e3157605745cc802f0d5a3e145ca415d884e249c4f1815d05f2166486d86651a820fcc18f83b312de3ed451288a50f72308641d85c106f23cd24b7c6650b32109c1f982f9063e207c7da8a25114a25bc64485c092df0ecc3dcc61b1841057617c8cd9183e1d8c49384272e92093c3dc89e30d9a0d84a718d4107e625bc0ae880d101e207c3ad875f0f9a4a042e28c89819e6634197496f8d9a350417c831f076625bc7c589be82bb1ee41d98f31084e278c427883f063e0ecc7f78dd51f6a2894452815d284a3086a6d870728c905767da8a1f1272278c66c8927084e538c0ab8c1f0a5a5d2417c91431ac635041f9815d06f2326c64392b313de22cc0d48fc082bb3ed451288a5143e243449c88e319b2307c49384272e92278c55d83f31bb6538c0ab852d05f2450c6b18d41063e0ecc41d85f3331a319c8918af7222205743258c88957735041f982f90b52367c017883f1575278e66c8c1f05f2249c21391430a5a358ca7181571a82278c64d88bb190e5d2447f81a915de077a4f1c31f089a336460f87b90cae0e441bd87e3124e109ca7181570a5a5d2417c91431ac60fcc58092b914fa2c1c51b957b13ae22cc893878104ba44543998de711ed1ee666c8927084e538c0ab8c1f0a5a5d2417c91431ac635041f989e3005202b445d88b7116623fc48b88cf11d63de47c88c210f723adc1c880dd0c9e16bc099807b12b61fc23dcc1a90f72077a7c8cb9d1b3e2c4a3dcc157084e0c7c1d982212cae5a8482d91ab129a01ec3dc8ca5026618ac6cd4f7999b2307c2968927084e538c0ab82f92286358c1f98d412e92278c01488b7119e22ec47f88b3015a033c2d48ed901ba0e4464381a915de077c7b18777155a3f045d649e3865e0ccc1c78391005606a458988bb1842278a6b1cd630c9639526b1cd6315aa3de4578809d013635041f982f9084e11844a68ca51f22033c197839115793e4676c8d5115b13e363698db49f171ab47c2c62f0fe13de602b805300ee01e402a80751ef239147c1c07900ee01d402b805300aa1c1484b4f799ac62b5403c807700ea015c02980551a8233641f982f90766192c56e859926a61d8c7bf85c5094e3de45684f7f819e0ccc0e686e50dd61b04b3f4f7b95a201e403b807500ae014c02a8f798e22425a6b1c5a90c9e2b746b1802f15e1358e1f982f91ac62af27b1c6cf2351377e24c912b0b850786018812b0d22186c175859917d62d9c41d8e29101a2ecc58c860101f60e14435819f16fa0c245a78c8f083e47ac7a185c30932051c0f096ad049a07f40248ddf26910d2e028933e83db07b4185834b1f3202227b0c3a71c9600ba7a3c14707c13d165d1860d1631393e3898b3487432cd41d08b189c070e7c58c4ad79bda2b5c85786429b2b0e6458c46ff8d821bfc3724c558d7e1a5431e47a78dc649cc3d349e391fe077a3dbc7b717d1116e40a82f518a9115e6f681691b2a146406641bd80421b2455740a5854605a403940a18b321b04372845b0da200c405280a111064464074884c81431b0437299491ab6116c2cc86d1014a06f440e8511006226f422b85c101421f6c6cc445780c207bc0f98457000a4b720dec599103206f405f91188da30394ad440a58c2e02944de86c10dca652422d80610a2200c405086ff1c06001408481f303d61b4237fc1e503de1b460398a591b31028636086e53292145c0188fa10142393a052c6c11ab6014437299490a22145c22d85990b5200c44418833105a5d64c2f88191fea21343328fa105ea03940de80a500da1d6c0fa87ad13c607f47a286d10dfd3d1636e8d2f10b6289471088a515b53c3e6f681470c865f8c62545b190a616c442a4ef5a1122c345ad9217174d3a3e3358bba9bc72c4c5b08de3175916c62d88cf09bcb2ee43278b9a90c7218c5ce4aa38142024c940472b805e1cac5518647164d2a8e87f870f1dc521667528b26894b1b04875878d32921b8c94084a50936024c0508aae8d23115c82086910d161b0455188590dca379474780412eb2415a747c69108ae41043458de50d82216437184a5154647a40178fe29bcb115c82086910d162a8cc1b4859a0821a4442c868a95471b04551894a8d2304ac8208457306e04ac3484cb1924a20622bfcb1917662d9c7f78cb1185e15fc0208bea936718044d589b3121a2294524867b152e0b64ba94d698942020a33ec67d17c9331e0cf839b024931962cb8617103a509c2f6818f18c9260640f95ab06263e640768273155e3e7c4c04bd983120072557c75b0ebe157428d49819ee61d2e1ed843f087a0062348cfbd120d1a2e3488ba30d161d2ca58894b91061fda43fc04f05e51d2e5f2868b17d62f343258bc10f4a63a2377c0f901ea3062348c69117d61a2e5f299690d16558a348c5a90c9e2aba2bfcb190c0221fa29bc5fd0d210e2e0448348854312cc2bf41738a6e56b43d6817310362f643a588791d66336c41b841f198e1ebc3778e371ad23d54030838b1e1e0ea415046ef8a6e331c3d78bab0a6e331c3d795ad02e600c45dc8bd90e96206c43c88350dde) (q (ReplayFast.packedGroup 6 0x2c641bf831f0d22088455c8af9033e00946e58ad306561734232842908560204491870d05c5034628c8924817312e407d837f1852239c9a48eed096a300c6c3982e8163052406880b102ba423a058c179044202c40158d63124e33641f982f90c964d4c147852d1132322447887f1024602e400481a92f850d7e38e8b9084c31c745e64179829203440ae8be91a8236541f741238162249cba494e3035218bc05c40d199b24d4c29680b1051e00ac1cb8d63124e0be4213974929c606a40ab88bb13ae03443f8862f15de02e2068c28f0d9e1ccc3c040b9816233649a9828f07e614b46b1802b1176245c45b88fd113223c449382f903be376c13080b9026601ec0bc8c868163350417c83f3066600a475b83971ac6249c66c93530a5a057c06886cd0162048c44c92b511e223441af83990fe21ccc1de83c302f202b421d813286bf0be40ae80b11ac60e5c66c83f326a614b46a0833300520344366815f02460d7c95a41239a8236d417c892719b2450c0a4815d084e2fa2058c0d11a820be41f9833319b2057c9a98763019e3adc0ae8d63124e0ecc2c085af0162048c3ba828522860f0c0bc81290c5e04cc47788cf01ba0e641bf839517b62e7c5de8b6316621b042d3911b21c6356c07288190c7e079431085e50199048e05885af02be14b4014889911a210d2068cd4105f20fcc199815f00523adc06885af0162048c21ac39101b9048e66c83f326a614b40a48d63124e0be446588d111d622648e5828522862f341e184370c5e04ca068cd4105f20fcc1998cd902be4d4c29680291d6e05746b187f102460e640688ab1179248b4bce412385f21fc466c935306c21cb46a083f30666057c2968029072e05246b18927086a2a845e692b5050a450c1e18bc3015a1ae435b8895112e23c44688917024610ee32780dc886b33641f9815f26a614b40148d63124e0be48e591c9113222ec47888d1122e13e4130864f08750e5e0ae8d63124e350466c83f305f24d4c79e91930a5a0e5c2d484350c4a194c2ee8eb7066600a444c88bb11a2245c27c83991fd1177621a892719b20fcc0ae81491e7a464c9a9852d1ac6194c01588bb122e306431788ff05f20c7c1d987f11ec608843929556886b052418f84350442001a21ac5dd086a33649a9877707e6464c79e892712b517761d9831f107e33640ae81490fc64d4c3b1877707e60e5c2d4852d23263cf46b189271a820be45358bbd2a0a2f24aab96cd0d82356c37286e31efe0734254911b1d6e0ccc37f815f113222ec468891709f20dfc3108b630bba0394785439799b2358c0ae839714d605245cf861f121e23ac3308be90fa60fcc9a989271a820be457787b9066616bc069843b0fe2048c1df43978fa633640a493530eee464c1f98f3d124e10d41cb8ba315de256e3dc81572bbe30640d4928d12251ee60158cd926a61ddc1f9852d23263cf46b1892705f2226445d8c8911e223fc48b87f103be306405c87b8872f10d40158cd926a61ddc1f9852d23263cf46b189271a820be4330861f117623ac48788ff183210ec197839703be00243dcc1a92c7510ee66c866126a6249c17c85af01a61fc409981790f7110d666c83f302924d4c29691931e7a358c4938d4105f23adc19983990052057c44c88bb116e23c4468891709f216bc06987f10f72048c55c843b17ad048e21a843712b6048a3dcd74929c61ee44ad47d399b20fcc0ae814926a614b48c98f3d1ac6249c6a082f90c4a193c3298d911746293c54a8899117622dc468891715de1f4c75b8333073213e23e9ccd90ca64d4c2968d63124e0be479a87d2990f46acba44c538c9e2e7260cc3f305f20efcaef82b723551f4e64487f08b2b2ac45358c1888031b043e5875a86bf27b45e941498fa600c40ae8d631a8233641f9883f05f24d4c29689e71f0e3fa43258a570cba0d7c0a4877511fa22cc2008c87065e2edc4f680cf0b521604a4280b1094e17045c186210b921654006871503bd1006018839916150d7e018864b0cba05747f487d31f0e20fc4f38bb908020e4c3608a5719b20fcc9a9852d0ec6358c4938d4105f2321c1978c53051e02c425484a111662abc475835e88031f4c0188cd90c96197452b815d1fd24d4c2968d631a820be43f88393190e1004644872525693cd6317903b0352577a798cbb715771c2c5dd47d3806205746a08cd90c962ef47c6935282bb05742db8cd926a60d844e5892715761d8c3e980270eee3e1a644c28f28a23d8a3e9c81b10fa506c68a87cb10e2107c0c89749049e1d749bb855b25921f4a0aec9cb02ba3f5255dc497139705740188d4107e60be4017859913961704067832f1842207c1bd8b66939716dc0ae8bcd19b2272caf88be493972c642d48d8119121a422dbc15d1a82272c55d80310d2239745d9802f163216dc3458c8985ca21ac5b345b7806200bc58c83f3018a1b0437286e30b6e07345b3837f1d6d2aee3258abb16b2272c41f89e70c2e3754619c86b16152aee0ae883f120e272c66c83f3107e2aec9a98f3d0ec6279c7dc86c10dc616de25085b70da12aee40f802710fa30cc41b837913c7350464381cd02360fcc17c832f1936272c6b18cd9107e192c5938a9d16162ee446a93530cba14b49ee861722263a246ea49cb93c60574abd86910062207c6a08cd907e60ecc41d8eb106f2) (ReplayFast.packedGroup 6 0x331a2e9c301153217345408e290e2a2a422e6c3011532207401b8ab50b9a2a1472e8caa8b9b0c0454c85cd152a00dc32b8ab48b9b00dc55a881d0c2e46142cb957b06f22a244f782f7126e0fec6a08c2086030c0454e85cd1572174c2ea88790b4d17561808a9d0b1600ec01f85d30cce175c4cc893f11d2173455c881b007220d42f985d51502331c53e45d5906e0de49758e0113de2a122e9cab106022a742d3870515421c2c55685cd30762ae22e6c301153a162c01e803b007e19e42eb8995123227145018d2d15521734558870b0e221c4c3828aad15222a0455086c10f0a33ac6ad8a85152a0e4c93445cd807e0c0454e858b007619e42eb890d143e391c556812b0b4f192c55a430186022ac42ff8031157200fc01d866f0baa24645018705154200f44ca89c51a5a2aa400186c10e262a046758a850877447453e4301805e00c455c803d007e19bc1808995133224344e2893f143e34b45548e47155a29f46a88601083e10ec5448fb51cea018221dc031157200f401d803f1e724da45428e3b00c10c060188ab90cde00ec01f85d50c0229f2117c301205d02ee3238b92813f37b452c80cc813b11141ee83db01323c6c0a086c7026e309c3ac884910f21f2c1f88bf681371b8c5fb409984e609ac0a081370a1e01ca03cc08f01221d2c7b84077977604ac5de407598460d3c429405793fe54b43ad40558c023ce2029c09915e2027456e802f1caa166455e822f15b201d403b805500f2014c02b909701762b0404d809f087618046a685a715d236fc2138ac9159a207ca12831315a2228c3838e44813b02743258af4813b2af41178ad901322bc404e85dd1caa04ac576807500ee015403c805300ae425c05d8ac11b7e2b24a1285cc813b17741178ad900ea01dc02a807900a6015c84b809915e22af42e98af9103621e464a860115a238d404e45d3957a177404c8af102562bb41178ad900ea01dc02a807900a6015c84b80bb15821a7c33c8ad10e06186ca128ae115924f1c65580fb199a2b12117c07500ee015403c805300ae425c04c8af101762b041178af5025600dc2e9422f81762b0404c8af10bca0ea456283a715920bdc55e837907f608bc4a8892d065e367c0678ed915a9179604c8af1103a33542eec09915e22b54017864715b9174e722870315d917363868ad08b5f0dec64745a78136027c21d8f671aa115fe65a885287e7204c50a83c383721b9204cc0991ef50c262e284a90942262c6c7409995ca0c2404c8e5500f201dc03a805700a6015450189af0c8e2b541e180bb15823b0483d85f30c2a027456c430987e65e2c415409981322b241f9807900ee01d402b805300aa10b4bc18951129a27f465290c52672359c56a8add15d20c241e144f99c4e171225ac1f1068e20546b8901e83ab04ec039409d8cce40e204cd78b096a2b141f9809d0132026c41581d514062814332843b1a6e229456c987f08c608bc41283e507ce107c57a8acd06260f747a18abd024a049c07880d715aa165c2e285c1109a20642f884e1014d07561f981d4896b5e2c05d8ac107e6026404d8abd1f062b84c3680cf024e34dc5018437218a2b5221dc6670cde395221bc3a31c950fce1cf8abc87871c14722439581ca126460e40bb80ea01dc02a807900a6015c84b80bb0e262bc205dc07500ee015403c805300ae425c05d8af502560e5205dc07500ee015403c805300ae425c05d83958e1e2bb2117c3fb30fd02ee05d839b157902ee1e18ac500ea01dc02a807900a6015c84b8221017661fcbc183e507da107c566830d045e2b242168af91036005c43e887310e23d4c80a422f861a37bc8e381b90432024c164874a81770f0c562807500ee015403c805300ae425c04e809912a225344aa890b194a26bc38a870915a22b841ca8eb115f202ec49581cd1592080c11740bb80ea01dc02a807900a6015c84b8221023641f405d8d6715910e5641f83950c360fbe01889e68177207c1d280ba878701d403b805500f2014c02b909707861c2472243c387f60e3cc3f8951125a20fc03a807700aa01e40298057212e0e5c38a8ad0872f29340df43958be62be481c866f1cba2b621a5d0eb0f1a1b8cca485312ef90cae5dd8f4117590c6e09187b685cb0b945e643098d82000c6ad42e582463eb20f0c13f1895048e2e9812317ca1a445eb81e1179a1344c5e41e197ae4794091c12b306e0784348812302562fac58c8309075234d449582e517662d9c18d886b067a5e845be4309824607844fb812b120d078609581e1120d0b9634881231a6a24ac2bf41e18d22048c2cc85c1019e0c245be89410a222c640cf82e5169e039c0f0807285cb1a441728c0b16cd07861d4892b03c20d2a184cb191cea2d9c09185990b82033c348812b17d60e14195880d103a2ecc01288e11a824c945a780e7061238ec8e1945929290cae5b3869102460e14067812b17d632ac8b08b4f1e863ccc1fd8643194614646a08cb1129e227474b4179895e26f2091cbd70ba6186c5c88b190d2205e45a7812305ca4d620bcc5d302f204ac5eb861b209105e65eb8beb0c962f0434881791ec2174c30d98da82f3174c30d864b06362f02091cbd716322d9c2f98a7315f216a430b861b1b022e4405c89a7129a24a446f8123033e2b1c6db8beb16fa04ac345867d0cca36cc7f7412396ce)))) (q (q (ReplayFast.packedGroup 6 0x49ac9e580bd18aa3f1c31e42af902212a4370926e852f00bc40686e503d607d4a4484a114b239920fac80d0dc5027e1c0881d005e2044407880d0006438c14b96cd055e3154288807303ea039c0f5809f14b2265c6cc41f5903a00bc1c0880f0006203414b82af18aa1444b6690e30baa01cc40d81f50bba470c09f90332d390a5e1c0800321c6206c40881ef03e60a5c0f482a3185a3d1c2eec00700c115361e08a1e87030e0440e8e9c8703206c091817907ea36fc1c044f78e0e2c3a1facdbf16090f064868c031f610e067d88b0e86df3d0c62542759b7e4ea20bcc81b0246207c8bf827516ca04ac5b087b306de01841c0802f002205e4739882d144a25044528adb26be0f0453f4381903e09d45b2812b16c245fc1c097068783207c13a8b65025645fc4078047808e186c73b40478c36011a1c0c81f16b220745ab827516ca04ac40d81230cf20dbcb038a1f121a45fc52e83c116a50dbe40f827516ca04ac5b0881d16ae45fc40d812306de07845ac8f6d143e24341c0881f04ea2d94095836f03c2435c1e0c90105ce2d520f0c40f1022203c0f0438194ba2d4a1b7c81f04ea2d948bf812b16c21c345a990d7101a263c0388ff4856b304c0394275903e03241b7881d101e31541e0881f056a09d42a68b6109ee3f6c40887552a120e04b5780608703014c1e082b50c16207c2a68b6109ee09d43aa8519103a2d5c5ad87ad22fe206c09186d5143e270c3838b532f0e288c4d78a1d19b21ab41a78a431022203405883f50cba2cdc04480e700e62c040f38601039607f438084bf033e14ac6e942758702207c15a83c10a9a2d8427b881b101a1d6c3ac85110a3209d403990cd04d6182c030812301122cdc0ae894f18cd09d60298039103e0f042a68b61056a13dc40683810eb214643ad836f22fe2d6c356881b024620745ab8a4302a2179403085dd0efa1dfc4598275034a379c30580e7166e4c5c47b8a648c17203c93585c10c3641aa13ac06d04ea29647d08d988bcb2044406944304e6265c071809e87030dbc40f82b5078215345b084f71036048c40e834f101e1d8c7698c550bba018409f83808bbb207c40d8123103a0d3c993436f903e0f042a68b61056a13dc407880d0f9a0dbcb90982d146a145c3c486430c7a1f6c09f808724d62b0c30d802124450dbe40f80c8856b207c2a68b61101a0ad45af80c506de5c84064436f903e0ad45af80c50a9a2d8411883c112022d4c40e8b5722fe206c091836f0bfa2d6450493210f5a3bba1b7c81f078215345b082b516be08c425084a9018a046c40e880f18aa0dbc2eac811101e1bfc0f781e5132e18ec03980e301990ad6029881f103a2d5c1e0890116a617f48bf84b91036048c1a78a431022203c40686b50f76417c50f8a1d0e2a24344e18cd9139e2c7452e91250e02196c4f08b59166e272c32e801b1176017c48b8977056a1d0c6e284fb0a7a31522e9c9091cc91736044967f0aaf206c40f8811101a3dc4a8092e48a9b0f0440f917f0fc62694af343c1903e00bc5ac864f16a90dbe40f8b1d22fe240475a43018aae2f520eccb45165607645ea428386e621941b7426fac322de205bc7610ab6313a01fcb7916da08945b5403d80a600e449382ff18463ea4219904f246205fc2a69019010202dc05989170fe23bc41e28283220100ee5ad870516b900e65528301153209bc01f8e37152a207401e8039007634fc41b883515220de42f9871514fa2a049758e0115122a1417b924c872f21c473894f31ea909be53e8ab1073e00e401d8613033e3c24415403f807e2a141378ab1072e2ad43828aa10e161c443898aad15222a043cb83c08b4f1b0c7484397872e2a542d3826f107e22022d3c0310c9e2a721cbc26f156200fc5428301153200f401d93e90b9a1c1455085a713f230a41cb8a89263237cc2168a8d15722084b7887111c4e2a4430a918a872f09bc5588705154200fc5428437072d1736558839f14f9169e1378ab106024fa441587110be641ec548443b894e389c2e1403f84de2ac401f8ab900622a743858aad10f6169a01fc03f007a09bc55883930e0a2a84427888108762a244f782f7126e24ec6a089c51a5a371c554443b909e09bc4428ab10e0a2a841808a99104a173454a93e908762aa445182310942039221dc26f156200f401f8d2d138a280421d45cd84de2ac41c9803b218a280c69b8df714f90e5e3898a8084df09bc55083970ba617341378aa102562ad455c8301153200ec383870915222a0471483a714fa2a240cf842d0b5d174e1378aa106022a6440e8a850e0e1c245489977150117361378aa110fa0e5e3818aac84df173454085dd0ba617342ea884f15020c0454c881d007a00fc3878aad000e01841378d2d15520314118811b14521b043ad875f0f9a11e4940859f010509be1808a99103a2a04542838f156a0fec4e089c71a8224fc4f78e5d0cae0e5c54a826f25920c5c8a385fa8bab17342ea8a808ba7173454085d3156a175609585d48ba7173454085d30bbb2ae443e85d58e1e2ab22e9c3011532174c54e859f005e29f41808a990c2e207401e803b007e46144958379151210b41ac893b127227144a88d2d22762aa474180608ba70c0454c803d0076174c54a8617230a24ac1bc8a89085a347a2e9c5cd150200e401d8a7d0c16174c1d28a891b82) (ReplayFast.packedGroup 6 0x1d40a7454f808e01d440e8dd48363252c395404782f2011c17f806100820bdc40e8b3f00ea2d0440d8123025643e47f78853143e243455b8afe808f04ac40d881d00ea3fbc0bc8123103e323450f8939121a011c4b588f7036206d40e88d6501f6404406d8aff085a1ae43a04473976e368c5c141d18ba217d421683ac836304ac0208061103a01d44b5881f10363fbc0918c8d143e243449c8179102220341fa998703a21ab44f08ef4808f207c095881b103a01d47f78123191a287c49c81b10082011c1facd4b1751011e50f812b12720104030881f103a378c40d81790246011c38681e787ea2e02023c12b103e203c48080468363207c095881b103a01d47f78123191a287c49c81790a9e23dc0d88ba9167e1bc49a741b19036048c0bc842d103e206c40e80751fde048c6468a1f02f2153c51288a511ee243440d881d00ea3fbc0bc81230ad606c46b28ccc836323dc4868939125a206c40e80751fde05e409181e70b962edc9a78cd7036203f431d8303178611cc480909d1e81172e48689390d721adc18180fd32da175a2b5c81b103a01d47f79029168a24049d68b3a83cf0dec7b485a906aa03f44658287113207a406e833103ce19245db41e79886079a2a7cc8d144a22945118a1f127224b450e8897113a162c2c7858d14ae2edc6788bbb269e335c1bd87330f66081c2e58287113215ac18181e90a4e153a44eca53174a2ea477c8593085a4d3c1bd8207050e0c0c44c864903d122661fc9242912f2cfc2c58b40912b04ac41f8bd10d5a202a448cba912ae2e02446c7151705222e1bd815b12721bea444c30303d1202e5e3812b1795180e15281e883b307645e1422fa5c664a417b80fb1dca1ab440587f1127e26441ab8c0304062c8205ccb8717522edc58780fb0c06324201cc039045d014e02980b88b2b014c2ca486580a64ad241ec03900a635ca418c05313651bbe01c80530ddd20b6029803920551fa602980391b791a0602980390d01144e01c80530a251356029803909a9105601c805308291f4e01c89f28f73014c01c88bc8a0f014c01c85068f6f014c50744918072014c248420d8072014c106479b8072014c768454980a600e42a4478180a6587a20cc05308311dde01c8de68e83014c6ab437d80720df2399c05329351bfe02992ce8df700e402986fa8d9f00e402992048d3f014c51946918072014c9ce468b8072482a33ec0391bfd198602980392ee5194e02980391b39056e029803902b518ee01c922c8c3f00e402992748c17014c01c8e528bcb014c9f045d58072014c81045cd807240ea2dbc0392575155e0298aea89d700e487a44d780724282201c05321550806029803904010e2601c805321a90e0601c918286df00e4029901886d300e40299116801f00e4007435b807222521a1c03911190cde01c8890860700e444542b58072014c60b42af8072014c46142a580a600e41b4429d8072014c1a1429b8072014c45c40818072014c040429780a6226213cc0531175017e029805e84eb014c45b41f580a630c20f4c0531165079e01c888883c3014c01c8402813f014c62b4075903a027c017890100ea362c04f802f120201d40f090e5161907860bc881b1b7e048a03ac81d005e027c30d81e1075220f440d81e703d207d44418123103e20444808179101e20342df85c10932039c04480731da609a47c094c5219a57e40308d2f07ca1eb40fe82ff00ea388450f8a1d1272270c493835b077e04a46cc8665070a2c245868b0f0d5a1c042e5825283eb5df43a0911883c300bc04f861b03d2079c480881b0246207c40781f5025644640f080cf1e8618fc3328c1484cf09d4c9341f582f2207c40e881b005e027c0fa8dc30dba014c01c81791036048c30d89010b522074407826714a638fc768426780a600e41fd842d05ee33cc3378dbf143e34a451b8b0d161e24b449c877d0efe1bec32e84d7116507d609181f3967e36fc57f41e183c20ad20f4c80f1a49079e04f81e9005e186c19e8071101e16fc2e09489093259fc05e92d904ce079c2ab41e9903a00bc04f890103e60d8430d81791036048c40f81e914163294a6194bb297a1c24216885506060cda0f4c811101e210c1f281e92ccd07ce008881d1036207c6e141e986de170204fc02f102220341c0809f002209e40f487630f360a9c14d82a5296a07cc1a69273094217320f9c17302f2206c091881123fe07cc1f08061184616dc50e41f3903647fc0bc8123025207cc63c806083e7207440d91ff024620441ed841f2b42282c60f41e984f20e0440686e503d20a740f981ef013e00bc40d8123103e203c0fa9489094202f40a385c100c24c5c41687e9071109e604f8381005e206c091881f101e203414b82790dca07d4a4484a9094201cc3ed8a59027e17040f28061262e20b4275838884f30e0404f8297103a00bc008880f0ec60abca4484a909421b840398a59027e09e47658c5484f305e440d812300c210cc40f931702522074408880d012609e40e58dc30dba07f4aad93311c410abe3b18381013e0a5c40e802f0022206c091881f1022203c93580cf11363d0c3328fa10c86483c00c85330a3a0644010846f00c234bc4f4964b0dba599c5128de9114a3c9a14bc02f101e0a5c1578643291214ccba342af903a00bc407880d010e20c496b82af2e9a)) (q (ReplayFast.packedGroup 6 0xb665db8055109e0e5c5df804708da2d646788c2f174a165c30b8cd505b2205480f8339197d0b661cb8b2704060e6c02382d91272270c1ac80f1114617b45dc84b31a590b660238a1f05b111b65db8b27008e20a466887151d9109260f883a90492093416192511bde33a21cbc397082f2e5402a84158cae2efa1cbc397170601545df884f008e2c2c20a83a72af610dc66a85f316822e947f783fb20b2107c42e8e11062603b44518bb912de2eda20ac39700a201545df8415291e2d0220acb0b16b2295c2a4841517490e5e02a8bbf14ae2c2c1cb8b410722105c5ac8cf105ee1e6c26a80cf140e235220bc055177e509423a4397808e015478089e680ab014c02a8397075207c420b99910969105e414841700ed0e5e02a804110ba0e5c5d28d51144a22944148077164e50445854397905201dc01b8b271cda00dc095872b06cb165c76e4055905201dc02a8037164e39b4162c037025621fc3954055976e2d0441480770bd220a403b87b3174a213c7f786cd044201545ac957b1df62c2c1c8819f0be62624471890d0e1a3b245ca88d508da049c32a9189262101565d28dbf1615014e023882900a6048c02a8351085a2edc1b28077058a1ecc01b8e0110aa33e46658b4086cb2c2c02a8053177e0d946178ba486cb011c5df8e5d10690b666d388a317710b1659388290e1e01da02acbb716b24bac02a8bbf025629fc5c188290e1a01da02acb5925d6011c41a8b271052195c5ca8d751d91014e02a812b00a62e9471b89e680a701540958bbf00a60b141f68b0b033e011c41b83791d6217cc4148a5710d62d649758365164e2d0432b89e3172a23844a789a91d92360c51690c305b22b4c06a82dd062b0a9432d81e8858b011c03096cb105e21ba02acbb7058a2c2c0cf8053008e21bc81282d3062a1f745db841f17760e5c5ac88e519f21c3c5938e01168216bc9fa8bbe80a72edc33280470bde1edc0298d3f1eaa1a3c61e405382562efc75885f316b20c545dc86b514ae2e945428b8309721c5459388a716822c2c67c82f700a601541fd91fd14e2282c10388430cba163c18185d68f6f2edc5dd85e9058a2e945dd80471052380441a8b0b19f22d04c3c870d1d922e52162cbbb1a7e0b122f7cbb70cca4bac59387b700c231a422088c10ac63a1c2f7818f0316399a3dbd2eb164e20a452b839702563ac41b28bbf0be62d0422683ed02922c2c32b88e1129e26a40cf8b9521860b64516852b0d523b243db856905690e5e9758858862b011c3608bb7018a0e5c9758e49164e0c5454087cb18d10c560a18d1506290e5e0628d4f0d82011c5ac8a89072e1f5c7aa89cb13cd2a265d28d4f177e011c544886f204a1f544a5844518660182544c0c5176e353c5df86c1008e2a043e58bbb058a2a163fb8474950321c458f875894ff1fdc3954315b016011c4378315204921b643693ac92e725cc5da4a7da7422ef2532c48912492936049808f0d2928de1578905041520b612d8257105928d65a98b0510d62e02519cbd5161e540c59546418cca19047f7445192d20aba18ac4510faa111a141c3150505283e072810b002928260448f1f271927de25391df20f527cec4f8ba893df04ac0238a611e025a0a4b8c97103d111467d2845093d3129c76e91df1d82013a4f0d1770d3121fe530812b10fd025604a89d789424b222fdc04718de21e4095894b1c7a31b204ac597259202542fd49cb808e368469944f18c2a13c24e3c5972de926f63608ce69367078cac149a588824d846a949998112170249dc56f127526566df8b0c8f7f1efc5d6498f961237f45c047a3976a38345ad46fd862633743d188450dfa04ec802495bab4e5eea4abc4a1124907ce0f98b368d4f1b3c353494b808e1a5400c957f204925068008b36927f2d24b0e8e148fdb1fb435448a180c2109c8b688a0927736fc0cf8123126a00c481b49198f3a5e12485c6650cd618f45de49079e3212c467185788d7f12a435f49018102248c17148eb8c962eda224c437291d043e758810e888f111c22448e983e2447a46fc82501ca2062467c0e90dd1230e3608d5a917b5e9c5a748bb86ee0e8c796906e91735ee48d948b396824b9c5b7489d828e2b5a045c173011520767608e1c90370c4c44e80188f3307c41d18d128d7f1e64375445794e6297c3dd8a6280eb023c0a28075004222cc22b830d1035115e40e85990d7e22cc03a80910b323b2c22b48b79e223662459c0750b32146435f489d887e11ba40dc81b08dd14765a687b517622fac42b8ca71add115e2e2889d00da44aa03ac1451b3201d449285990322063c22b86be80eb24940a285991fae06441f18ae70392147403a88188a3b166449280911fae064435f851d00de05141f18ae7039207047a98819006216640a294890b8a1a240c78191116e0d0445948b78b320514a4493290b8922ce1b688268117022c5ed4457828a0f748f185112d3a115c039489d8042023c2cc82770d7e17148bb850d27ee3a5244bd14701062b9a40fc5990942020ca44481d8b323f5a40dc1911b311cce13996688d6f582c661463b9bda051c32145f5a6e203322ebc7750ee607a22e5cbaf295a199c0188bbc8ad718dc2e6864d04e9153e2cc8c4a82f306740cc814f9b2607a2023c81f103620740238dc30a9e01d40bc8c2f103e206c40e80471b86) (q (ReplayFast.packedGroup 6 0xc2c96b8b33002a0e6c02580f11e2916ee09d80cc8b4303840248beb06022ec458b8b4d1e562dec2c581bf1b860d945c785fd297e2f54ae7890d143e417c5ee86c1027a2602180c5a116660d9418045a1808e16842dd83a719aa06fa2ddc10f0b5f185c0df45a197c665841b2c1bf06ca168430d802f20c916862798047107650a44fb802f0b5d13ce6e180e18062038427985a10b5f279c2d2c61b13d1168627980e10c3243dc1f745378c36509402789f689e7038401884f317962f547588e18845711047f040e1971e633c55f803113ce00c4024822b1762162c1888b8f162e184402395cf17aa264448689ab0a6e4bac7008b65169a0bdc2d08b7b01c227b45ee422b845638da29bc031009221f429b8be28a932f9c5ed8be117a61ad43d78c70892b023c222846e88eb1b0c73c4455861e4c321acc0ef0092199c1ac44178ece2744314439782ca373a1acc0ef1ba10d5e367846482a7034c06c888881df03bc1a7835700c2054c836815d129e0e3422a415386b200bc2cc80ef06ae018402386651e020144a4781531f3a48cc6cc95b72be6601a0a9c03102460e5c1b0815326a90d661ab806101de0d3c17f80310246028401794bb190a24dc4938599084e199486d40ef86ae01840778359072e00c400383bb805e1664023947a86b303bc050803102460d5c0308427008e00bca5d8da7143a02c483683a51a0a16ea077c02f074e05fc41f80311106048c1ab8061084e0fb402386650b32509402880ef06b2458c1dd88150d821b1cadb841720da4cfcba680890836489220bc31f11350eee023916300c200c4091866510321b4418585a50a3241b40948fc90f5a257a1acc03102460e5ca5d8da7143a33640588ddb20da3d84a5e435782fe00c4091802f06ae0d64050804f077620cc1d28417297627dc38494bc882f152405043bb808e00bc1ab83590b3256ac1dd81c505050eee3328d990626021400a4359805e1664ad58075008e1994a298d99010a381c0e296bf028d0d5e0188123297600c4091834f085a011c0178357072e166403a86650f76369c50e9727297a451c23a830d2de204543618e271ebd0d5e2cc866522c23cca0bfc0470cca105c1ac83971a2a3fbc0bf8061005e20d430d835682ff0d641cb84170cca34547f781230766109c24a834f02fe0bfc3d69593005e28742cc83ba892b199468a8ced1db505fe20b866506b20e5c68a8123084e011c1a782ff092a0284700906d06f6057449b894f143a52ec8278c5f02fe34346b28209055e1e6c46d838d247a414a24ac4170cca0d641cb8d15069e0fb409194bb1436321416b89370ff633644974359882e199424a85af0bd23fbc2f7835900c20d3c17f83ed009202841c1846d0d6a321449b8927077e18cc4474359808e0d622f7c41f204917a624a80a1008e00c40918835297600bc30d85bb8e2a5eb22d7c4950142011c6768e43106a186c20a85498062048cbd685490b3200c40238665000e01841898819228e153e36181471b31152639094bc892b10540188123008e3804975834f085a566c23ac34f085a0e348369419161111b61c68ba881430e3459240038006028220bc4150062048c0178047106a186cbd694b902461c34a5d44158c9601221cbcbab071b19bc3338123006201221acc87310de11143e8894a86af01d42cc91c322c23f6c3c5826b2f3226d43ae8f4726de1ffa19cc3391d1d03462cc8d17027e4424068854e86731ecc1c642d98b761b9a0e3c8130b8101de46d82ae80a70ff47bb8f568093014c5938049176a1c245db4053905201dc4f38b0b00922ed402382d900922ed40298b4107523b340e34053976e01245da90a700a62e940248bb514ae04ac43e8bbf024615245ac83a70e0e071a029c04714ae298430b8ed9177e033c5db8053177621f40918d2b0f362d6216ccc952149071e02388291d9220ea03bc077009225ca092c04700ab21e470040538f8a012602a812300a60124593887d1d490126023804916820b645c180550246014c43c8bbf1e0211d2070c6c1008e008c37286e303ca12844928cae80932c2c0708b5900a601540918879177e21f45dd8a57033e195c5ca81c7174a33e430085af085210ac0248b8b2326307c32e865b0d820e043b181f51ab60da415a8b830d5212dc4d5890d23dd012602a8123033e0bdc1bd805310f22efc1fd887d1776284450b88e3125a24e445281251b620d5c24a8465009207340fe8e59164d071e02a812300a621e45df80e116b2195c5ca837b10fa2eec2cb8617038e28444968e3f2649071e30b85971716307c36087630b7e3b6418b935d09522abc0e380be81c30154091805310f203845d289e700aa048c18f805310fa2eec30b957b164e013c1798e6c85b3014c02a812310fa3d92070c0e1172a17240238829176e0b645c18ec91a0a50a44fb42d980a60154091887d1eb503860298055024621e420a4055882e014c02a884f11062c2c0cf8397164e0e6c5df8bb705b22d041fd800700c20ce418980e117725ff420f83590d8a11b426a911f11191356514934088db1b0c362881312121b6c07185c486b301541cb82d9109e2edc0038061177e2c9c5a0833901c22ee41ac8763183e282c652905f1e3a2e948c78ce111190d665db8397164e356c44640e18d8203844c0433994ae2d6467882030a25) (ReplayFast.packedGroup 6 0x1a8c44648b9876601245de888d0cca226c1d989fb140a02c44528bbf1b6e21d45ac48a7809229f2341cb6f13f602c45df8a05114a27e46148d4107ce01245de839305f21f8c44686650d0621d45ac8bb7084205c410487130cda0a1c480845c911f246c171468380922ef41c98b6f05f20f9c4fd8d41065e281445289f9194a249c5e0885d0d06117422f913f02b216dc0568ca0911b2dbc0248bbd111e2e944468d6f13f627e40588ca5177e3ed433e8bc0911f01245de85c9111e226e88e8b0a8fff1ffc5da488f80922ef45b783e707260be43f189fb13f228146a080b1194a30a44528db5065e2efc7da90c3178219f45ac842118be37cc143845d22d6088c0d780ab0207040c171892111b922360248bbd07ce0c7c5ac8421070e2e946b789fb13f228146a08c29114a36d462f845d039a07f411182d71bb22c9a33ecb6f10f61f8c0248bbd14ae00d443a8f5515662e945db947516820be41c983e71ade27ec5018a05111a35044d788a5097212fc6da832f02be2c2c0cf916b1b9614ac211867c90eb208c6c28875088d22364fd8d4100922ef46da81cd02922efc4fc88e7174a22342ff85cf12d601245de8bb70e221c145c18bb51172447a446c049177a21ec5df8d6f029227ea445c19f161521b63828bb490b3012484c4849873e2c2a417cbb5103f01245de87ff8e0a2eda3fbcbd700622eda240c3192fa5092e240865704951fb6332889b1fdd1f5e3af875b1f4a157464b47c58d8a34c22a4d7090a911ba607685bf0b82128c07180728d0303b44cc463380ea5b34492814707c6483c138801881a312bc06889251e1d13d66bc83090b7a389c37442e78be600c45ac84f50c66185406489f905ce2c0408d8b631b522cdca3a8c0916c103265af80c916c2046c6048b62819300c46bb80c916ca21ec34088f50d5e3b545ad40c980620322340d47527de4c5a319c11b2c5513d608d8b6316ba13d43888b5289eb2d7427a811b16c61b040e744f580622d6427a8b5b02361c145b144f589ea356a22dc95708b517ee1c086a889eb1e34173c64b16c9046e08d8b1d16ba0b9c31944c791ca17ea173c2e716ba046c58e8eb50877013c0238d050c36129c4fb84f50756165c263843b28f915be09582f30c36129c6bc85be81a3034442296cc82370b9c02387f702363c0430d85a5166e15bc5b287c502b915be2d287d682372c043fb8b570c020d3c0cf8b5d16a6046c0958b610ade1fb43548031134e2d9c6528c8c82371fdc5ab8b5d16a601441a782e716ca192c32d804902360ea461f965082372d4c5ae8b6500622d9c3868b61160218040cf8a43166e1b741fd90591a5e1c1c5ad811b12a228443408f77183d046e2cc8047228e24b4486823910120cb419781cd019e046c93584a111391fde1738a61184a0b9c2cb861716ca011c7808b3702ba41ec3e242e796aa00bc17347ed869e2d5c6bb886c8faf04ac86b47c58cae2d54a0d90d68f6f42a4c1547a3888a110c00c87d10f0e1edc62d855b0f461d723dbc787101a1d6c3d1c3c910911b3e1bc94211d5e5d82104c20908520d4a0b8ca05114a27e4614842b02e2117a158c2b108c91a961c3842d0d324af465c4699943e28944fe88a510561a9422f446d88da2e640188ee288db2f44587869910f2353c0b988790fee2e1c308856f27ea2dcc6a7819f00622edc52f86490c9a211c425876319ba4dfc209846d175217ec5a287ed033614f436746998062139c5db45c38b8a033c51544e78c962f5220ac615293d06de64f87c1179d04c617e813082bb048c1fd8657008e34ac0ae835d0b3210520aec12307f6195c0238d2b06ba06dc0ae8c2506b105760ae80610cae0fec091835d063e011c32585c10b7e01247a1881f23cd0d760178b0716aa3afc99541b7808e34ac41d8379024606dc1ac815d00c20fec18f883f0b8216fc0678499124a299c20f8857143e24b49928b0120b22d5a0dbc83f008e20d44418d2b02460fec18f835d09a2048c41f80471a5620d4441835d036e24943d1841f12b2113c273833d266e1994694876306c213b60f7911e89cf1a6457985ea89a306dc4928047106a220c69584d122c21e8cc6c8959089e00647ed82e904e21edc02393df26fe091c3fe84e709da2b8c2e147b79e8e3a144f096550bd51e8e2cb879b94ce17020aec123063e011c1d9800702ba34ac50e8faa8f1709cc78d8f7303791cce6498f40832b065421897fc8e4310b43cd888b019e16042e046db885a144a368c42d16a9197e19b8974859f02ac1aa421d80ae1d6432f824c8437086c10e82cf05a23f822d9c8a31ffa2852264c87d008e3b0c2648f550b6518ce3848b5a8c531e8c5d345ef826623b415a44f387d20e221b2cb9d1f221614672404b809606fa087c2130e65012e025836509e6185c08744f389e6012e0258bcb17aa17bc30d8e2a8bdf012c5e58bd5008e34ac6fa45438a8617a6152977a8b433bcc827436597c6012c85c4301814e2062070c959189d012e1808bb106ca2e3c0708beb008e52fc2fe8dc3037e012c2cc8bd52e6e168418988a317ba32ec1d398948b430d941808bd52e6e06fc0708dc3162e2ec45c785fd297e2fac02380612b6a3ed46288a2501e2229454f8437074a0c2c96b80148097038402481bf0bf20c046e18b1717620d945c785fd17d6011c2d08437074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f45a0881f176a069cac7822309f119f609e8b410d462dbc186867c8d472d640598bbf02e201245de8b0b0d07184c92d923c8cfb1a8c33e8b5917824d745d28149140634dc341813d1682207c5da86a3034e2dbc36f92d90952171236fc34d03e205ea351c0b313cd19f60598bbf103e2ed409e8b4113ce052450288a510262d647138b0b247a2dbc2e282239c4e1b7cb4d414980922ef454581488167207c5da813d168201245de8a570cfa2dbc35183e51316148c0598671172a1c6c0248bbd1616184c0cf839f044620aa338c813095213e2111ca05114a2f0440f8bb50cfa1a8c1f2845f083e19c411140b3827a2d0440f8bb50cfa2dbc351898b0f42148c20983e5178201245de8a5716160e7c0cf87a3140a02cc4528b5908be107c3388bbb1d4233ac59347a380922ef48628e6517291c6e5ac83871d7202ce17f842113f627e45028927185222946f983bd077e117c22e827f016605e2351cbc11cc6088a33ec13d16822f040248bbd2c6621ec7984671904619f43328d848cdb066465e845e834f069c076413d827a2eda239c84d07ca521209ec13d177e11cc5e0465f8d8632da2a3c65f0a0911ce0248bbd01562dbc9f78aba83d71f2c43d87871bf21e8c43893f7081e20346318fcc827b01245de836911ca2edc24b8bb9170604f44fd8cd9183e1d8c0f5446985fa0cda0f5c049177a1c140f5413d827a01245de81490be641ec3ff436980922ef444d83fb176e01245de839314ae27ec5028cd9114a307c32e96a10cb61dd413c89230e26222c62642d985b219cc15a42d993f627e466c8ca503c2214a158c099243507ae4618bb4827b04f407641dd8eee23ea0eac8550672215a0a4c04902922ef20d3c13d177206940248bbd14ae16042cb93e91566069c5df8171105627ec4fc8cd911ce197432d81d50ba2173c1588843183e0ff40f4827511fa07740f58bb483bb26e452b86af0fe202d418184690db221640ee41eb80922ef42cb8ab3034e2efc0b8882b13f633641588c1f1682210c1f2881308aa07ac16c42b194ae01245de81a5027a2ee49f485971566069c5df817103aa20ac4fc88e70b02204c3b18d071ab611ca0eac82b13f63364336867106d220ac50288a513f6273c32e865b0d42014c0f4890f054a0ac442081d508c61fa463f854683ab0afc0ea42b185624af21b4c65d07da4bfc95e865b0eea108c0fa8368834f01245de859715664fa409e8bb9034e2f0435189f902911a8e652905f176d1a0e06780251615069e1118049177a069c9f4947516824fbc34141a780922ef49f4822328ea35bc5a0413d80922ef4187813d10da05260b8882a827b069c0a4813d0d92008438d8b6f01562d0435192c290db27e40d38149107e04f45db8581114e2d040558b6f04e653f4220898d16b22ed417b98428e3732c443084ae8d4721847ce4149861e01245de8171029220aa187c04915162ef20a4cbbf00922ef45db814910da28144528bbf02e2069c09e841f061e2dbc82a8b0a861f203c3648021009209cca7e87d51f3e02dc4378785110d05264fd8cd9034e04f4364881f176a49540a48b6f04e653f48a387d518ee3ab43ad853300e61d8c3518843183e0f9422a8b4082932d644fc8c2913f605c40d3813d083e1b240a482ff16820d54187935d19f1069e09e841f176e1b240248bbd1782069c13981710e162eec38d88b913f2329442a87ad0eb61e1443648b982e201245de882b0be6183c3828b8320f62ed238dc59727d22acc67f413d976e01245de886d027a069e5b780ab117104f609e8bb700922ef47f087cb157504f63648021027a2dbc7f08f1b2d3a059400e91d10bde3e942548230827b1c6c5df813d034e07acbbe84a914891c6e1d98bb700922ef40b888f313f61c2c4158bbb0e22229c2f985ff0f0a1c6c7f148f3816222e65a088a7976e01245de88590e0a292c59387c517691c6e38d8b828dd3059400e4495831612520d3c0ab168105de3848a3681a710841f382f713f627e46a08927185228f46dd8c5f065e069c1df80d302ee04cc3f888ef0b0e0cda032c0ed00ca1ba2351c7db02d2039c78686a2911b02241d8485d81da0194340473f86261d2c1cbc39707c51a8e5a080ab16dd144e1fd851305ee30aa2fdc58f0fe117bebb88aae856f03b403784a90b8a44ac7a180bf07b9075615b8546813309c413580990032142c9c981d48a8f1cec39f86bb0a4e151c4b885048447229c5dd420181da337c340417b90b22c9a0b8c04910922ef20b7c0fd0aad056624585c6822f057c2fd40ab914e0f9c17c83b300922ef41c980ab178221740818e731f6a34340aa845f08ba01a43f488cb022e27ec6a08927065e080489f819d033e23ca08bc049177a02ac5e083b310ba040c73983e707263ed4686815508be045c415415587ce0be44a8894f125a249c19783bd227e0ae40bd80ad02aa17ba08bc3b30d462eea081c3e705f20e4c50f8a1d144a24b449388a51b6a0cbc1de913f08be0a1c22e822902b20ab40b780ad1a3902ae5dd83b30156199444640ab97760f9c17c83b300922ef41c988b912422d64210890113f627e4502868302e2350461488a51b6a0cbc62f8df3050e11740d782230156045c081490180922ef41c98900924322e41d98049177a0e4c43a8bbf016227ec480c6a3105523963888bb68d47) (ReplayFast.packedGroup 6 0x11cb1c83a700460c4c0548599103201d4708837108de051c241959f01090aa62378dcf00da05947e140238092008c061c64b0095008e061802283f315f43c540a783820e5c796402381521ccc02580470626008c29b82f11f3207e465780ed0552345c42680e3014e1712154c0a90552185c399804b004614dc0fc804706260bc47cc84cd095e20cc02886930be603b409193f70b6e005407880850086585438d859d003217143d6850b0a6a15922dbc0410256011cb1c867685e302a40238313195e010409586cb08fa103cc3142a9808e34ac399804b004614dc2f381f98152011c1898caf01da010409594250c3607e4032806d0552377c36542a9881a1e5413582a912b60bc229bc733009602a402085b710fe14da2dbc733009604ac02383130152008c07688a302e632bc36193f50d56010409180951fde1a4c8ff880b2d6a0e9cb1c883b143e288c37e80510be624b44e189af109a50fc9fb81fd05aa12a438085c30b6e0e447df480b8e662122011c73301520c4c0238023101631742cb85a5108a21262f3804a908b011c422480b804602a4399804b008e202c5308845874e0a0a405c7330fad1f6699996b480471ccc10980230faf012c09590511f26202a011c73301520c4c023804b038a20642cb8693038206e4010812b27ea008c2d293fd0fb2133442287a10e9615ec2908564804702a4189804700461b0465782730fad20be2cb83131f324584085481f874a34123ffc5fd0c222c22343d2d90d0d1e8e1e580cc8e67192c024471b809232448c640a9805e279c09580a90e551b86017869c8dbf1ccc79046a7ad1e2e62351c6c70e9a04ec1f04677881a494499d40a9837e030c017869d0151030e43c84af018502a60df8041167a0e9c0178313008e048c41d8ebf02562e745cc87b310a6288c4d783a70be619dc71480a91b722c1a33bcebf02562e745cc87b30092214c51288a5144626bc5108e7b143e243452783a7008e2e4c33b8c91160e03c407c819f072219341b8852b083e1a9a34ec64700911a660cc843108bd19f6014802b066911f602380210b3632bc23e85fba2561712061c12b008e21e406145b7896652cca138bac8b67011c41b8835074e186c6bf44fd80c22de222cc4211b6e418c89f43699c4e05c2184c12317d10b6628184fd111105ee1c9923682bf14ac0f4815f07f20cba0b8c5c5061212a4370977c82b707d46ac404982b62ee4024882e82b705c45a0817b06d22efa059c3fb072620ac7ab865d0cb627e44fe8775194a056c0fa8e2d085e0b62055c69910a901260b88b4102f62efc24b81a707f601245de839301562dbc05986c108b23cec5d28ea70d4a2d6222cc17b177e125c059884f009222043d6915107d31e143608d5b06731d649b787f8861f1b24746420b8aae0bf42fd417b80922ef45db870500922ef40598171168205ec4fc8ca51c5a2edc9858c9f055e241415a8947054a22a41878a031a6e28044e289fb139e0e4c0558b6f109e2ed41f486651fde0ce442a8cf1085a11645dc86b51616067c389820b1a5a1c4438584b3170601345dd97151aba2354093420b841606b40068dc488b32094189878d0b650ce60598bb507d219bc4278fef00922ef40b88b4102f627e46528e2d176e4c2c64f82af11b60a9448d88fb140a229461489fb1a8202ac5b783930f5a21443d987bb06722ee43cb86c10eb609cc50a8ea716b20bdc9a78cd718860a1c10382e303be118c198819f20a50fa65db8171168205ec4fc8ca501562dbc0248bbd0166215c4298f1d0e16107c67887ad17722eec18993330f0e1b043ad921b01320f74167cf5927ed0ac62b88c0d0cc50a266fb8403020a0fdc9ee417b8092226c5de417180922ef45858613073e3304585819f00922ef41cf86130166295c6528e2d02e210bc0bd8bbf1056280c50289af114a350c02982a50512197429581e882f702cc6528171083e0c7c0558b6f116633dc0bd88530f5a0fa404282cf101a2edc78e87b317722eec99982b0859f107c0558b6f19ee0c7c459840b016633c418688bb059d0fa60b8841f01562dbc67b831f1166102c0598cf1061a209416783a307d24a6c0dd8e99142a228c5db8f1d17710fa6412840b061a644495881a701223d4c0868ea707d261420bdcca502e2107c0558b6f19ee102c0598cf1061a213c7f78825059e0e8c0bd4405812261421f4c82532224ac40d38c36859f0d241b89911030e4ac20b8c0b31c5a2c2c055885710aa0b3c0b88bbe859f067c0248bbd073e184c0598a5710564af450283fd114a118c15982898cb619820b8c19f00922ef41cf8613063e20fc4158a05114a118c22f87e9051225240b08404815f02bc16740ab80922ef442480aa827b109c2db845911da07d413f912e807b343417f803d00120dba055c13d177e01245de80b3084e02ac42b8a1f13fa334a055c049177a05241f583e907ca02ac213884f14ae3fbc33786750ce61a74350882b13f2280c5028ca51a6e2294739846305661fa415a88cb1236100c5ca8b0b01be1ffc0248bbd07e210545dc8b8314a2603a0a4c4270d324af47da413d8166109c0248bbd02e20fb495e869910ad02ce09e8b41103e2ed40598bbf029227ec66c86a325fe279c3b1867d1c4e039c732467d827a2d0440f8bb50cfa61b40bd46a38166279c5b7867d1782)) (q (ReplayFast.packedGroup 6 0x11c8b08057010a008c1218f99061a02dc3a4874707be0a9c53a80b9093a128403987ab03f605a43e787ef0fe6170410f84e9106d02e62e28169225502de023808500ae090c7cc80b70172171424e80ef00e502e6023808500ae090c0e280b7808e021402b82430d8e45840548023016e05a40b383df0c66213408987550212126425085bd018a012c1ac87ad0236048c34981931fb6214c05c99270a9a42fa084c047010a015c1218f99015229942df8561043902de023808500ae090c05b84790b8902de023808500ae090c36391610ebe02dc0248f99079a213406140c5808e025c28488348153015c0428023008e165c8b080a9018a04ec12140c58b2e185c2df806f021102a605480470b2e458402b8085018a01cc76c81bd045e090e4928e33196108be0238ed9038b3e64186912a837b02f47cc86c70a1e5b12062c0a9008e165c8b08617010a09ac2df8ed9018a03be40a892508f2568a054c0470b2e015c04287450e924dfcb7890dd07bd015e04280231fc203b4077892500ae185c05488d70b7e042624c84a108ee3192054cc110b7d015e05480ef07b20f34492830d102a011c0428fe1016e09c413580ed004606f43ac8c110dc6143c28a805700e6177c2df861b02262134025835902121a4c0c981670b890426024804b00a2008c08d8c4110fa20cc1778cfb049a63fc084858b045e23aa0dec0ef124a071423b81bd010a3f8407685bf043b186c26741c58152011c0428fe1016e0344077892501521d3c2ed826b09121274039849904e206f42ef83d9061a205402380851fc202dc0768023107e04ac66d84af0d26044c028819302ce1704419821d0fad06f6054874f01de24941868815008e02147f080b704e209ac0768023037a20fc0958cdb095e1e343c982ef0d26015c0e284890aca12642bd41c5898a11dc02885bf2fd620cc12187d6837b02a402380851fc202dc06840ef808e02147f080a904d603b47cc8caf114603bc1ee81bd0d0216fc03292fb1ee6011c0428fe1195e008c7cc80a904d606f40328c25099a03b42e0961501c6228c2df92fb0a6a03bc3ab80b704e2336c34981a30aca064c2ef41bd810a3f8402380ef07ba02a40118caf2fd61d5c35580ed114602dc0248271023617cc30b861b00a206f4095804119b612bc92889ff024619044198243191a49f48a98a1f14460bdc47b89af0b16263a0dec047010a3f847cc80ef01da07140de80cc838b185c02380851fc202a405b8049004617cc13580f1022a063c43b81230046046c77e89f4837b1e3c66740ef808e02147f08caf004603b47cc80bd015209ac09d80731db2228c1e8922513fe09c40a080192fd61d5c3a686ab016e012408d81c7109a17142f9861b009614d41ac8051099a159434988c110fa20cc1778cfb048663fc084858b1dae08e205bc27104d601d48e180190ab6483c31d83d9254902a60428fe1008e02a405b80c59f3202f41f140b781520214186892522563d0c4b140a9810a3f8407680470b82171430d8d6926ed02160118047010a0f541eb81891f3202a407680bd195e228c04a81c70b8a186c9bb40a9810a0f5c02391610b320f547cc86c917b201bc55781890046025462780b712b234540c680c4810b011c04280a901de458436482731e1a07140de830f29e63e7ca7e8f7302561f7a0e2c0ef1e1a29d43b183e5008e45842cb82730d9200840548085083e15f40e294fd0faa02dc68a80c5818a48a20e2c04b06b234a409140ef8046011c07680ef1f321b1c1e981c50c2e113c04a876108f216fa0e2c04701de3e641e380a9010a012420f81c5031a3fbcc9d8047031a048c0118857143e24e44968f9905ea119c08d8d1707e205440b580cf0dba5be4b14835503e619241978a3906620a3413a833701fa03cc58442cb888a110c2ef40ef81da02a420f8047124a32c4077875707c20b2c0e283e501da008c08d812b031a4fdc091853129ea171436e8a1f019e07cc49693228597249402380ed196203bc3ab83e1038a4fdc29892c881df021402480ef0186063643c84ae81df03bc02380ed196224940118959038a0b2c00c818d2af2038c6138d1707921d72165c2cb1d0a29d43ae41c5810a0342077c085004602542228fa502560346399804a8153021402480410185025604b9286810b008c018807508a602141658fc525b21444bb540858062008c4ac8d99008e16648b080d100ea00c40118695184a185c26883ab1a09008e05480231cea025404280ee812b021401183130152011c2cc881900ea1b143618095028e071436186c5028e11bc526854e838b10f49078018810b0214a1483a50046004418980a9008e166440c861b067a01b46ef81c50d8a462c0a38a6713ee10f445b41c58046021405483a50c360cf403681c526520c4c0238599038e20620e2c085074a02a430d80230b320cf40368ddf2b95021605480471a0a02a40118313008e166440c808501de1b1436189792c2a2274011926b015103be6be808585e2107c0549425008e0e9c0118cd5107600c4091831300ea514c04295a1134e26dc2cc88191c0e0714008804b01de17cc29e86ab0c4a16a4907813f028e0f2c361847d06c259040e6853709b216dc5d344d989b213da2dbcbc312de2f1226cc6d909b236e229bd64d170a2e24b618c7d0db10216042920e85e3) (ReplayFast.packedGroup 6 0x22645848f7501e60f941fb82d91bba5b0a03ac023023600cc0258039002e10b409594f5143e24e47b48b0f0046046c00e8033009600440248017085a04aca7a8a1d00823aa42c5803905ee27b45e285a50ef500e6020812b002e47fc2d28b428067008c08d842d0152287c512892d1272229405c803300720bdc1bd83fb24c24aac64d8ac7050e144c64082070df6077c39081dd224d00e6011801703e500ce0118039017200741b0804700663c0421d4033804600e400e836100a2523c6c68023003a00e41b0811b01720144a47830d002e011c06281e700ea02a450f804911d6008c00b811b121a1c5401940b98cae008c08d842d109e00748d3802f002e008c8088cee807300e405440758b3201d440c9147022a1b0c7af40a98046005c00e8359298500e650e8cd90cae008c08d842d109e005c00e884302c20ff4054802f234e2e545278b9b17265354b6186510a064bcc01c82748153287466c884307fa05841f28c1f139e287c4e1883f0046046c216884f002e011c05c830d015217cc30d8359017620dc1a48883013e03160738e270ba502ee00b802302360de41d48891121a24e4216823915ee202457e8c43161d02a602380a9107502e64278017003a0ecc9988b45168e2d0c59f8a3f0d6a580c2d296c31676149c25c81e92f6a34b2054c017075202a42d283171b1a1a04362845501ce174a054c0170046046c04fc995174d005e00e80230236011c00b9003015202e409584c90096048c1b0809f0b2e185c05d989b16522f0c2168383040621545f68cd5143e2d0c7c38ed913860d0415087008177027c30b801d002e02e4095804b0992048c05480230236011c05d80c5179e0764b5487c30f820c346be8b0f0c96067c024833d266e09f420386651e2232e47428a230cba196c094909701ee060a062c0a9003a02e4264812301761c24b5c40bb817602e4095804b013e185c00e801706c2008c26481230152400c08d842d0e123a7c42a96c31476287c50e852725921c844dd8cd9139e122c42197750e761b640b081a90f0102ee05c812b0096027c00e801706c2008c26481230152400c59596a910aa287c51292c9137622942458b0f0db208a489940b98152005c57d40b7907e1f5a054c0a9016e005c04f801d14c2012c1b086170b2e400c011811b008e32ac2648b472662048c34d864b2d86012427d90dd0c8502de04f8a610096185c05484c902b902a600b801d0f4a012404f8a610185027e3708017172e2e64017808580923c0c041c12b0185005e00b80850106363409585ab0095005e0428083004620a401b87eb0096195c5cc8b3d16fe0fec1ae8309002e5502042c083005e021404bc03713cd02167148083005e008c1d5804113cd020e4eb8597008e451c30b8597010658542e040838c2e165c0238d330bda157c83d84ca80672bf455b8b24803f04ac025401d803e00740df401f8066172400f80410256007401780490046046c42684af07ca4fdc43c8523024610b40ea8a25114a287c49c892d085a19343238a4f167a0eb417b837b050e3204197869903ea23648294033808200740178023006612bc43c80490176046c4b581231972287c486893903a2191c6af4033803a00bc02386651fde3acc43c803310e5015e024812300ae3be450e8c8c803f007c25740338faa0b2a00fc01f05ea0074017887900461e34020812b0109007e43c8a750046007c3a48d38803f00cc53a8c27012a011c40c8a1510f21e34020812b003a00bc011801f12b2020c09d83dc812b2054351401f984e1e3453a8033003a011c00f82710bbe04dc04a892519620f740608696812b21e4020812b005e008c0238083142a206417a80858092048c335811b191a287c89e8f5d0092161447b902901b60dec3788e228107119c08d805705ee4754b5140579fde25ac091811b191a404436e8a1f11c624e448680db224606d490485d1144e027a00fc01d005e012443c81230046046c6138a750082011c62789e10ec213ec242847f1032007c1ef81292ab225ac7f786371286287465c401f87aa015c0c2801e80af028c00fc01f02d500ce00e802f004600843648273006629d46138f1b1e1a04dc2578879012a0382019c01d005e01244238879024619ac00e802f009209cc4238879024628c427d804722c23e7c18785810d9204ac9998a1d128618dc09497312d390076011808500ae1eb405480830b0216640d380ed1e365a740b28129003a06346138123231e28c42d884fb22be287200ec085010603b42cc8097010a020c0768f1b25b25a740b288130046011c00e8ed323a214e401985c7068a1204655821a806703b430d85b9006635fa00ec085010603b4054804b06b216640d3969d025216040118a3109f618dc4ce890d003a17cc30d82391ba90076042808301da5a742cc8a311e36059400e80912502011c2e383411075025eb4e8f1b02ca07e2041c057008e458405b80b90282025c0918fdb010602a40118267023502e605b80471f321b1c1ec80b90ebe11e48aa80b7008e3e641ec86c701721d7c23c830d0bf502e60238f99061a02dc05c85c502c644aa05cc0471f32126425080b9184e011c8b080a900ae034403a90151e6502e602b8747016e0c3405487ad0046046c8848137012e3f6c0918fef10a6287c486842d0c52079c38c8ea8816f))) (q (q (ReplayFast.packedGroup 6 0x1240b390bf0ffe632c99082d482cf01d41d4804100a24b5c1244137875200bc72587a4824b0d647f880110095042601880490212030a089c6111701042609280748057010400a8109009604ac00f802a821301d40208051291e046c00a801700c2195c1ac8361010a04245c98023264e048a084c01700c2046c042801500ea0104028948f06c228d41ac90030bfa12e441f82ff08420fb44358ec51c16162c068c03100910216587886b175101d6042804b007202140258041021201d41ac8015002e0184023812301a2592c0898a33061628944529661125617cc4488cbb09722c148cc8b20821301046c640db8c022c12042c5e70083010406d8085074a3af4077c02f13ce04ac39540db8082011c1d48f011c0212d40f8802f3322279a042c041010a04ac21d81be810b013c02080850ade1caa042c04b007206c2020c015002e0184801804117862c3c042811b2ce60e1406d8b2b1ff204ac02583610576192c3fb40db802e018417f804707523c04714802f1d564bdc5d440858082011c0428f01016f00bc06d4085874a2f0c02380850096195c6828b98810b04ac8344041810a012434e8040810b005400b8061008e00c401780110b32048c780861b009634141b08379074a046c697810905fe43b466c92fe8083011c3128041010a207c5cb8b2313ce04ac85940858c4a011c7808085172d01063128015002e011c02083a91e0232ac7148b070be625ac7ff89f0808302dc0614015802a00bc2d18041002a00bc07780a0822b011c41c8e490c3903be11a89e6814300bc024801700c2048c33586070c8e2c1c5ce8427033e224c0774041802a00bc4f3812b0a4a005c2524015808e005430d8cd1002a011c78080a10212011c00a8f011f1e028400b812b258621e40918d2f008253d2084c04b007203461ac81088143005430d80470b2e009e7ce885c802b011c00a85971f3a3b6466a833b0111005600b8027258621e4091812b008e00541d4802b0616392c7cc80a101d6288c4d780d1170e2ea42fe82d481a3009c00a812b258621e401580170246011c1d48e4b06163e6405080eb143e243482183a91c964b0c43c812302562c4c4f78bad0896180419540a18cca3fc48c795b70f1e49aa015c01700c2048c08d8d2f03ce53d450f89391bc61c341fa4015804e4b0c43c81230256005408d810903ce028439387be802b011c18580151af2228a00ac3a5008e629c00a883b0b720a0c0dc9530804f009c08a802b008e380406841159c6e00ae02580271106044c8c280270246012c08a802b026e046a08ac01700c2012c013812306b201440688449022a287c49c8137023628d41e083f4826f005c030804b004e048c1ac888300a203442248113267e2594993864b0ec60124a27808924d61d44a8a84ac822b005c7da806081a3012c1ac810907760342084c123002e34bc7c781088083387c02041138246005c1bc83a9074a01d46978359021345cc02040f78c9215aa079c73b105a1ce2077c6a90c8e5c0a00ac30b008e2a0c504801481c33ed40588a1c806700cc8c040c590f2353a05dc0310092162c00b8061025621f4025817f01625c7a05cc031101502a600b806107ce0be41b240839b1a01d600b80610256012c32b80751732185c8c28eb106f2048cb27808302360bfc5fd923d161d020e32b8b990c2e005c030804719a22d14a6d80b1129d01d6095804b00ea005c03086171d62461400383a5184901d632b98928083005c030811b05fe4a2c82790c12c4d00ce3d9966480572c241c2801700c20fb41ac84dd208a3ed2011c0230c2e011c707802780620342011c03100922e04041958c803f005c0238879098d00760dd8952802f007400b86e0803b005c00f8b99003a04ac781401d837e005e00f80170066008c6a38023004e005c414804117020074a0d83088047007c0198707004e00ac095804b105201d400ec027002e04ac0258359003a007c36683610046046c023842d03ce34a478083fb03e500ae00b80270256012c1ac801d003e1b341b080331bae008c08d80410152048c2168cf31a76192c6948a1f0c36196c32e804907f60ff44dd85990b7e122c24c889d0db2069401587090f0102a6a0d8d7a8083007c3838032804f007c366801d01521e940198703002e0074011811b008e20a45d68b13004e36fc0258309008231bc20f8ea88153414400f4033803e02a45e88f2f105202e41848031008e325443c80328173005c5d480231892046a054c0171752008c08d80a91892048a054c12b009600c4475403391d6012a00fc01f0256012c414803300eb0c2401cc0310e65007e4148033061200c4024801f0072030a02bc61b13ed00e60188049002e0074011811b008e01046378879083e4fd47548ba70b1632545c2893b1619007e4148033061200c400b801d0046046c023801f0072195c025804118de107c02b900314b62e9c5a190372d460dec30540578cae27240254039905200cc1848b9713920fba00fcb991786195c00f846c8067008c00b801d0236213c2168033009604ac008804129ea3fbc50f8939121a00e44b581b503a201d402b8ee31abd01d601c803300960104011811b05ee348a01cc017003a00cc011811b085a012c09594f5144a229450f8939002201240b980392556335c6b2837b00ea2ea45d582070d6a) (ReplayFast.packedGroup 6 0xc4c4118377002e50dc14c818b2629005e0018823062611041bb8be7002e2b9c1099082802f02441898021092a605c411844106e20ddc04787dd04321fbc11980170dd611dc7f340418eb602643ac403780060dc41bb8219046e1ff444340338006221c438402f90463932015c29d13bd008e5e580032a522f9a00fc271087a25b200bc00317ce08843f18b17073e2ec43028a6f006201242c585f9062220ac4fc8a03140a1934324864711ce34dc4d788a50cf61744774947f0d5203d45ea8da3097a056c2b88dcb12f625f44bf82a50606233445886b9040a0944462804d05f6037a00ac82b00230e4cc304003802200ac00a8023002e0184019882900060c24018893f009200dc1f3811b0842011c58495bb1eea067c4a7895508b202c44d7804b10f2325403a862b131d0046019811b006e0dec00b806107ce0044496867d127200544148003061200c40248421262e011c1c68f690b163fb458782070e8217cc02b40119052000c1848017006e01840188049005600540118033127e192c025811b084225448b5801f161a1c0c16f40038066046c00b80610842008c0159035006e00cc08d837b002e01841f384210046000c008866b0ce62c247ba8c81009d004601180030066005400b8932800700dc001803302360dec00b806107ce24b475b81d3084224e400a9317065e02bc904867d00220884011838d017235ac50e8a25114a226402a85a906fa163435890268007000c019811b0046027a001c0410046213c1ac8fef0096000c01740418066005400b8041004624ca020c033023600dc1bd801700c20f9c21080110442008c00a9317071a35ac2d08a1f143a28946b280ff01fa388c49380b1114a06bc1de804b035a015400180490b1601f42f98a87008101f6486807c80ab35ac51288a506f60f9c0d78a1f121a168407e80ff084202ec808858300f900de019811b002a43bc019811b002a008c00b8061084200dc0f98122806f00540118b3f002e00cc98b80311889004601b8054800700ac00b8003002101f63a0820c806f00c402480c3107e1f5c00fc0230066031400f4023806e01f4011802f012d00de01b802b1b1901f60418023005e0124015801500fa2d2444a80a880fb008c03e802f009200dc3238f6a8107008c0df407d804602da027c1551ce5008e01b85c90056013c01183ff002e018402780370b92008c00a8006809f00cc08d801700c210840274037806e00c40248619008e015e3258e0f009500de00a801700c2001c01b802b07fd00de0198017002a00bc01b824b058a63d201bc02b002e00540e18033024601846979317005e01243359607144a229416f868d0f661ab42c293468067005400b8061006600dc30c957b000e00dc02b8657009600cc43c8d3e806f00cc04180570cae012c0198037074e16a40158015002e028443c807c80af015c5cc80e101b6015c019802b002a005c0308047168a11b41f38b0f033e0e4407783a719a903beb188d45137d038602b8033002e048cb27804f802a2d14015801700c2536c4a8894f125a02c40258a61009e020c17989be81b7015c0158bd080af00cc01580db00ae2e7430b957a80af1c3402b407d822a01f206dc05709a603ba02bc033008e015c30b8d2b002a036c0708017009600ac01c94ea81df020c01940e1805600cc30b80152af6013c179808281b700cc5308617008e383c02a4057806600ac5ce8b7f0c3255eccb540338066005c030802f0092015c06d81230c8e02ea06dc033005e03bc11f92ea8177650c5c9408580621a7202bc0151a4600ce01580150066509404292a100660e9c0158015002e0184023882900ae2c4cc298bad01720c240188e1719f502e6213905880af00cc1d380470172015c41b40b9810a00cca1281230e1a005c0308b0517025974ca04085802a2d140158829010a0c2423680570b65021600b806117522c3cb27994080af00c40248879018500ce00a80330056454a019c033071a0054226804f0056005c03082f907ce02ec0188049017202142c5805714762cac57e8b2f1652067c300819b0d5a23e447b8ec50c9a26bc4a884bf0a560d5a05dc02b002e01840918fb5208a2282042c033009e00ac00b80610062012405c858b00ae02ec0428bd11cde2f1a05dcb0f1cde2c32042c01700c20f9c7db894f01621f5a019c04f0056005400b806110522ea459f8b09164a2eb401983e706123edc05c895100ae24b453d8ba680eb01040898b08808317f406d402b802e04ac0258015005601040918075010a046c98b86dd0176185c5fd815d24f102ee00a801700c20d6407081f2810b048c00a80170096599c03080471a5650942f9861706b2021451f8b4515fe2cec59f88bd084e28bc25c8a1d0c9620242c78c5119b2249c07c865d22860efc32d814e810b005c070806080eb010402ac015002e1772020c02b0256012c00a801700c200c4024941b10fa3ac42f9861701724bac08d8a35010a008c2c584b901762502015c12b037d005602380750752005466a80410056059cc928075005601041d480150142011c32b8055009502868c280a08057005403a8047025616bc655401580ea01040288015002e0184023810902460494015812b1956012c30e844906c24c9a015c0150212005c0918075024a592c51189af143e24340158041026e)) (q (ReplayFast.packedGroup 6 0x39409a400180021bba13bc40b115d00b6016849084e3172420a410f8632043a137c6c1069509b6189874a84cf0e8c757426390463c12128d7d901dd09363f28110849738e407e424990be13f2121d7ef09f908febf880c28473619c0844237adf6042211acf89016d08be60080c484533014061421f9ada044210ec6450091050e43d814310e9086e2b08c970fc20b4c1bb42198be2154c27284ca842f1c34070420d8d861b14085420581fa07ee05c870f022507e65f1942d01dd07ce0cf839f0d52358423241eb81ce01820f3c82b0e0a264cbf841dd87ce5782001c0031fbd076600187b683ab000c44641d18006172a0e2c0031215070e0018dac8383000c2b641bf800609ba0dec0030b2900fe001803e8137000c04d41bb800645ba0dac003133506c6001978c834f000cc15418f800662020c6c0032dad061e0019708830b000cb8e418380062fc20bfc00317e905ce001954a82cf000ca82415d800642120a7c00327d904de0018c8a8257000ca55412580063e52091c0031b2d046e00183ae822b000c1d8411380062cc2088c00314d5043600188848213000c5ed410180062d8a07ec00317c103e6001888081df000c5f340e180062e3206fc0030c41036e0018bae8197000c31140c580062e7a061c003169503060018b148177000c41340b980062f4a05bc003179102be0018bf68153078cb0040a780065472050ce2d13d60a9204fc70509cd026603f8b0e812f01fc586407d80fe01f2049c101097a0d6c46e4091961e020e3828b0c80ff0e7c89c407d8e0a2c3a030c5c10b8a1854911403180060182017c00306c5008e01880490c9660c401780232bdd00be0019831005d01863258be680af000ca1086f716c5008e03e81eb0062279c00180571022203c01187cb0f0a01f418786c10eb202640f580611ab60fa431088610b7e0f743cd853125b1015e3e586c10f0a1d6403e8023061e0264138803100ae21dc22283c907a6006405188a30a2a142c060816b0bdd015e01886c10f961e143ac855b00ad01f636087cb0f0a1d6401180310dca2a8c11840618f0a1f2c36088210eb2008c018806110ee51c403e8441088a0c3c1eb83c90032028c50a85150ab2142c2f885ef276205aa03ec8210f96018443b94710f0a1b0403f802280c31e143e586c10eb200c43478057a50208c202ac2c70ff9008e3c28400802f005c01880490c96008a027cf890e0a4482019c003005f00c47f48be6802f11041898823005e0ddc02a8f2d130e0b2410c8003005e0c4c220882306ee0154796898705923d2c13b807100da0a5402b801d049e354c1b88379002e0e8c39e86eb0dca00cc2a4801910261eb42b185610be2013c2538bfd01060fec8ff404f80062fbc02740578626110441183770432227c40986c3112e00643e894370aaa1ff202ac3130882208c017837700aa070416483d108dd015618984411046015c1f1816500c200bc1b8857d07460152030c00300ae0c4c22083e302ca0f94411802f06e20de41bb80170062018478283a304261cf420e8033029600642b18561019617c403e84ed17fa020e0019511105627ec66c8869127901f6001803117de01f441589fb19b2218c79e8de480fb000c6c8406180ae00bc02ac31308820f8c4118377006201f402a965f00c101f6411873c80c3000c1898441110e4f5202bc31308820f8c0b28823005e0ddc00b80311212015c030807d04323d5401081b900aa1bac04883f30be217ac27084ca80fb005c017805702ca2424411831308820dc41bb8093042e0b441618a1501061ff4375853500fa15e426f95c281070cfc26a407d8a6a3f742bc406190460c4c220837700c201d610c82d1149a50da030c823062611041bb86c50785015e00181651212208c189844106e20ddc78283a3042608cc375841d00ae018407684ed0c421e6a030c031092d015e4118f55142a17aca1b85f109c21f4468d402f88820c4c018802f072e0f6a017c02f08820c4c0188057059a50dc526810b0bc21b0c753405788de09dc0368dce805f1104189803100ae09b40174057a9220152027c031105627ec6f289cf0062012432788630ece428a017c003005e50dc0a1804f021a259c00c404f802e00dc18980310882029c9ab8379009e20ac4fc88e71baa03c40188a970091013e00180311fd100de0018aa6805f063c7aa8110802f110418988230062005c0279437005e015413681c11eaa04441bb402f88820c4c411805706ee00bc791846e805f000c189882300ae2f9c0178f05210500be41183130882015c027802f286e005c00c855500c20f6c0b28033121200da030c04f286e005c00c855510460c4c2208057005e3d2c01b405788820c4c01882a9009e50dc00b8441062600c4049873f04c6015c3bc96551b9e01bc28f938d006201242f185db13b5015e018844101261cfc131804f286e208c02b841d255e3a44361810b1499015e0278031012650dc037851f0062293408585e30bb6279a027c01708820c4c027805700c24a2423740618062373c03681651dd6261a02bc00317ce1104189882306ee325c3e88aca809f005c22083130062013c02ac3db0dd20f8a027c01717aa0b3400c87d10097000caa8404785fa0b6200bc441006202440478017031e061c39f9437302e206c00e81c929021fbc37240178882) (q (ReplayFast.packedGroup 6 0x3840dc8075103a08547a1846e8373110441182a906ee04dc207917b1039031e07693fd004206e40f28115018d06d627e81bf05f2208c0618d7906d23a420d7d05f19264eb20bbc24f27ee0f6a0a9c71501c1017e02f89d90f05048632f808881b31c3c05c4045904a169c0a9402d8be600bc09290f7006d00a61618f430b8a170425384a101be051c3628ea6801b13ec18b4009801a2024022800902120d8c18486cd036a1dc43b786af022204840bb82fb05fa023c50f8a1d144a26244e189cf114a00b4193832301b200a434c845d08be09e40f4861f122e31fc3a184ff08e20e0c05c81af1a5900b62d48659005a00bc2da41778ec61b340da804502ee13f21cbc8550f860e321c9cfc51d0a00721c6ce2d1a1a0ad20e2cca5011f369c05c4079811e007403c412186120424090818c835b044c38480b8824310c4217841f0b52202417a84fd0d9a0444060802f00ee030c06b82fb05fa100c32c82b5005a1f04339968080ef102c9738cf732220d241a683a31d31003636681b5008a13f400485a902120d8c18487710ede04443b180b9001a16242c181ad085a10bc21880c1005e05dc0cf838d0722035c4708a1d0242327c03b8104835b04241b183090172369c50f8989125a002436681b5008a13f42d481090ee21dbc0888763018200bc0e281779a1e030a006c363061202e4022800902121dc435788f7143e369c18481090172000c82586730cea19bc35787f1138223dc4e8838f085a10bc15a82af122225a40bb825f035a00346968707098105de15a89470d5e31ac6e2800d08e205dc696438f8cd61614825438d995a35040e2437b9c5a187c42a41c581ae0e4451e8e25147207a436b84d70b690116366800902120d8c0da87710ede1d8c02283090ce619d433581c502121abc08884270172000c6d38a1f143a23dc8698927139e16241bd825b04ba06f21bdc3bd1b8a0fac4b8436d85be0b4400c41dd820210cc1d981dd1f55011636681b502121dc41b180090ec61dbc0e2804501710d5e89b80c0808b0c24088904b1e3a16242c38a1d124e109c32c81e9109a011418141c58612000c17c80c3060a0ecc0df830710120bd47398647143e28944c488a50612109c2d480b90d9a04440c582c5104a2064060802f0cb207a4016884d060616d41f28467019e137436589b306f5062e08880db18ea196425e8888831306fc9a5407b83160532004c6cd036a0314084836306120d5c3b18009058621341f2807b09fa109c05c8da7143a249c0b685c50b820714024812902e6262c251813082db0c2427e8427021202e46d38a1d139e249c50f89c300060f9416186af070a13ec1be87430b7e096c12e816d0622156c0c4861506831c1c07041898cca17cc1848427021202e46d38a25114a29343f080c1033e11846b08d4c82db05a427e83e5022204a4a74929f1de20efc0b9816d0312040417a830706820db41b881fd104a34b42ab80da870b0c5cae2804886fb42bc765967d06210dee1cd811286cb03041bc84dc838b42bc298906b2bca0c44bbe8fdd02ca3b8203dc84d07ca343c9fb80c1061201ec20f81c50319011e161810904b246f405c80471e39096608480db20be02e20e2c3130586071412c80da866711bc526831084b3042435780b90006417c3838a1d01c2273c48c84a309f617143a18f431e0d07168de813181c203de38380b880f7030c1c8819f02120c24bfe80b8808f19940e283110a623d0c0e140098d9a06d408483630ee21dbc3b1836506f60024184866b085e216c50e89cf1286287c27e810902221934687829704ea030c478864d0d5e01ec31691cf008e23da03dc07b0e8609642e680f7026223da004c37b0d9a06d41b284fd06c60c2433581090ee21dbc35781110ec60df42808853143e287449689cf0e8619344268d0f052e09e41f280c311a2245c12f800905f606a4196843506650df61b284fd06c60c2433586cd036a04243b8876f0eca1d8c05c8f1d144a22941be4383833a0664301437d822219344268d0f04f207d41f280c312460ad421881990d3211841c782e286f70d8c001830886cb0d8c184836506c60c24213811102121dbc3b8837b1286249c33587c10f861cc4397864d03ea0ad4096863710120f121bdc9cf12860d8c18484270cd604243b8876f0eca1abc088885b144a22941bd874304b6097432680f704f20edc49180c109ba067c1cd95bc86f7249c1b18309084e04243b881110e6a193431883c5060e0c1416c4365943a37ea1b1c6cd06ae06d43b18df086bb1c2408943598c2a396a1abc10901fa1d9405b40c78506031c1b9435582121d9c07e414381862d141aa9384806b21ec0a180351ea90d56114983b151e03421a5c9fd047e20aa0f6c3a303d90aa641182a880830c3c02041719af205c219ec06d28e5052e312814a86771894290432b8c4a146a0a6c62502990c6631286928093190c02443178c7a0122188c63f00910bceaf98048828f051c02442f194b2012209cc139009104fe09f8048828b051402442ef8a1a012216fc68900910b5628b804885a31a1402442cd8a320122165c51100910b1e6f68048858b167c02442c38b3201220b7c0571a2103fe07f816e85530c4c4d242a18b36377a14ac3911e2d023604680b6851b0844062427d9cae02e20a9c825141d00a60148152826b) (ReplayFast.packedGroup 6 0xa605b812b0dca204c40a86c3019900260848763001202dc014830901a200c41aa80fd01de1dac02d828501c2007408080c1033e044442690c907ca036c0e8858b126a0dd4326842b08520e0200ec4a703f623a43e2881d1ab60454375884d1e862054b0a80e904c6110400e83e283ab03940ea9686850b00c40ab42338e1a02e20dac84d032b03a42e2415781721c3407e403180520c240688009016e60ec01840c786920d340f8811a80b700a40638308806711ec45f4029805203140198009016e04243b180b90006055c0ca805b02ee06d4116c2c50d6a213c9fa810d025605e4332836d1e3a0ba450e89cf0332213402493f709f611d42978743124a1ff412782d307c506660a3884d0d8642549fb417982560c440a3805f88ea0c5a02dc009006600a400180c500b613f40808433109e04440da8e73143a249c02f405b89fa002405b80330052055c0ca8221021202e435a8003018a04447398427143e287451290d311ee249c4528589036a20fc09983bd077e016c142876902f21f9c230413387ca0f9ccb880c280b716241de83bf04b60a1412e84d7066e246c4ea88ef05c61e0c230805b033204ca02fc83f0ec614b432c8847109a04341f287e3077a0a1402f41c7853a06f44bb997e832b042405c838f0189055e00180b9005203140848033001202dc0ab84fd02ee05cc1c782c5104a0c4c75391470d8608340a3831105a20db40d8946c82e7044c4278101031a05ca0bbc0db03a25ada0b9c20302023e3c7104157800600242968113022203047398427144a22940ca41378e2a044a095c6c51b1104563618e5e805300a406040bf8a4605dc2944029805203bc4278763025600240198029022a030c1c8852d033e03bc05b81110ec61f8c15b80bf00be0a3ca158f76817f030c1c8819f0212213c0a881570c9a0b0c426817327ee12a42e280b91e8644ac8bd9329017e5ff41888049083e063414c855b07c611bc34a82c92b82209409b4173818613f48b68427129e249c0b941158a5a03bc42780b70ec609dc27e8427108e043408a81c702ae0584a9941c78fc604440e3829100bd071e21380b702221f8c08a805f09ba0a1496f4029801202dc4278033021204443b183550ece1dd43b988410c96197416181e904f2248c060819f0052030c08a80b92ffa063421b81130e2a038425384f91ab500a6016819f0586213c41f80f902120c7c1c881c7019e171425384a109520384116832d039a02e4bfe841f084e063427e80e5005208cc8f18906845b067c4988d41135e253c6d582951eea10bc15241c78722067c19789311a8234dc4a78127189a08b423241c582261c5405c411580ae0e6c21b811281ab3c7405c40338182045408980330612002408481110a5a035427e8427032a07144a641958736067c7bb941120aa117c1f5805e81ab002405b802d0a5a035415480c1022a044c1cd803310120424088827701de1dd4420865d03d202e4184819f2ffa06540c6842f054a19cc5138d4d01b615a44e380e11c4e18540e340d5801202dc1548115022600cc18480c1033e201c08481110ec6030c00382f705f60bf427e81010a5a00b405c822701aa1994335918f00520c42113c3e507f6213407740d587361eec78e97fd032a287c50e8a25085e238c49689cf114a3ddc232822701aa09d40f48337121e0a9412f84ff0e85089e093822706690ade1fb83f900bd0aa6060811502260e6c019819f0012031415480c301ae0c8c29682b686470a3c1488d031eed0ade19187e30cae044415b43238cae03bc3b1812a855300cc3b182a906aa043442380ee85531f8c06280c1022a044c1cd80330612067c0048109022202e415497fd052214b432b82b78cb2017a154c033061203143b1842709fa343c0dac65701dd04560da811503cb195c0624115801202dc3b1811503ca088e0f88ceb04461baa0f2c009016e06d41aa8115006620fc07c8221061203040cf880905ea04243b180c3030e0bdc17d82fd0722040411981e503de0aa420e807301725ff420f82b6855303b43b987750ece03040cf811102a2175c13c83031246119c62680e302762544066890d01e2042c06d81d1006e1742119c1090cbe447c37286bf01721b1425897fd05d60ba420f8073027611ba08ac4fd022a06fa0dac033001202dc3b180ef036a011e02384fd037e0be406181f11af2590427a94391315011e18493f504ee043402386bf27f1011e06080c3072204240f280ed109a4fdc25485c3017224a465290b7008d06d600480ef006603040cf80b702221d8c06281b501860be41c880d709fa08cc0e6812b109a1f8c1f293f7066a148c6a0894f0cb23ddc02f4233818a08cc9fc428b828e0332119c6470dd61b9424f853110261b140dcc147009106d6062800901de00cc18480c1033e02dc088876303e2000c68784fd037e109c7399641144a0f944c588a508c2148c1458659108e017c3f1810c80671d8c0198101037e0bdc06180391a1e03ba08ac2f9086e030a019c03310420bd400480b70ec6031c2cb81b501860be427e80171d4e1104106837106ee045411993fb0dd506d601980c7001202dc05c8437022643240a940c780ea0342019c0d1001202dc3b1803300eb191c062403380660bd40da827727de030c07e82f70202208c22080c71032317436180b90e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x102c27e83e50612109cae38d5082e3009c01081fb02e20c2ca3a8d1701ce0d241d18afa83f7008496181eb821a1e1c42641d79316102c6bc87a1095219c40b7c8cf0b89008607480c1004205bc20581d703d505be010813102dd07de1d1838e83af13f41f2808b09ba25346528d9b0cd60a9a051c171208d008606080e928ea0c24051802107ca102c4c584fd237a109c26e993f01b500860518185016e134ca3a83090fc603040cf8109004e0c2c088884d0f3e31ec3ce815101ce0d341a483a3022607dc74c8021034a018406d81d1006e075c27e92c509761fd40fd41d79f6a287c5108a23121a075c4d7852b0d5207a40ad87771dd107ee1368fc525ce04fc20f833b0632311c36f40618b2e01820b5c1c30b8211ec91140a38706009c21b81fa813b0d240f1811a811f0b2c1c240879f321e3c1a6402784ee023c961810d01a205c4080808709fa411c04a88210b2e185401340958182036c01b858b03a252a2043c40b061a343c04e8d170f2a1e4c34380a301ce046c0b5957103c603b404a813b010e17149ae849901bd09dea3a818d0612023c3c380e9018204046df80db0b2e343cbbe884d037e13f41f284dd129e25344938ca5077e4ce409482cb0091023e04781eb861204c6a3a8171015d023e0b8817f020207ac0b880e9020210b40848131011d07ae06d8dbf018104c6a068a25114a02dc2cb80c1033e117c1f2884d18f61fd40f584f1026105c66bc817106d209dc0738cdd2efa213425488ce848b0f9426e80c0841f0d8c08941858f2e35e4bbe817106d221340378071068a3f4a0b6c84b02c731ec08640e980ae03a4bb0811d886e02461cf80908233037c2e040e980ae0c2c1bc80c10736044c1c580e9131601cc073834881d30de402b80c10736044c1c7830b01d20e6414140e980ae05b4074884d00de31ec05740e9823203a425182828233015c0b68ec7015d03a602b80c10736044c1bc838f081605b40b180f10172046408e830b01d220346e68373042a084c0448f990906121c08483850a76159c77b8309088e3f9c2b9818481d3102c27e80e907ca0de402b80c10736044c0b681630232047410783090506109c8de80db03a235445118a25135e229435484610ace0b5c29d8847021a09143fe821504261574044850f0fc10e3e407838e841f0c2c411838f041d0a0e02b838302db03041cd811330da07c4cb88e2701ce3f444c5416382c6044c1cd80c082c70e0c05b805706160de41c583a506120a0c40788250732036c0738073006e058c1d3810d0f3a24644268d0f059605b21d3c84b18c6102c1c2428386f2015c1c183a506120e2c185838f0732039c03991bd01b60a0c01b808902c60bbc48c8385021a58ca1d2d475015d0e661a485c50946262a1c7c59701da0a0e109828287171044c2a41638616324452a841f084e13f42058d090692058c68b8002870704c405b418183024c6a0c4c101031213f2153c2c3109e199408682a686ff33241bf43818cc60a5c4d0437f8586213c0868d27054f211c42582a7062e0c44631985a86eb0b5418b4363840602e21aad01f281e0222198c8150d921b1c1c54327827e0c8c7e7814686470b34363875885cf02c49b642d3a7ca0122164c665062d0ade3ac82cb00e50aa6161811502560a42121c01d042d0816165831683371eb49e04167827e012207dc58b0bfe49644f58e7d25aa42d422840c98e1e1c2c0894025840a00762538ec1219203ec01b85bf103a033c00e8d5b180e1b9c3b18cdd0f423d0c0e680a502a203240b38109017203f406180c101b6074435a87af022205bc068858b033613f46a982e71b4a468c012419b87ce066c19a80f3139a24a20b7c10d1095059e06487c501f6207400e8d5b19ba038c23384a70dce073460380cf21923b041108229006e134c41589fb13f2280c6a08ca51a6e0cc489182f505ee0bec17e8343115601340b7820f04860c6a064c4a7003a301c7fd84a7003a301c164401d81f63b041b4801d00220b2200ec0fb0f8a207436180e319ba21341f284a70dd607347608369019e432401b801d163608a200ec0fb0f8a207436180e319ba3b041b490c9094e042407e80c30182036c0e885c3125232944738a190612034400e8ab7019103ee86487c51d82059c07d881d005a0c6c7a195ad056e1aac40688150d86585415482d30212002405c80ef01b6192c82f973f00910b4e18d882b13f23294b5a94bb0e161efa154c37905920aa45fc89f906e2329420f974285930a5406142b782ce20747a18ec1094e356c3d3853303f2192c02442a9845236a415b8b0e84871fb4b5a41679d82129c27c8c0681f7034486480fb09ce059c2c5940682cf03ec12190c902860b249d980171a920aa40b342c985ee35240b3c9ed0e1627ec745882a81f743240a181f901a2042405c80fd0182036c35a858b02ce005c08082f701f627b447b8991082e00b47fb4167a192036c2c580b902121ad4154921102cd090e864814303f20344164858b05a6042405c80c10d6a0dfccc480170486611c0b342d382860e64b058b0f16222c4c00b86b50ece090cc2393528593036c1cc8b08856f0e6448142a985f230ea14ecb65002e2dea12ad3f707b904ce0998254852b0e440604291828e0c420d6c1ad016d0a161628ea684c710e415241fb838202e2018c80d1871) (ReplayFast.packedGroup 6 0x93c8ad83e081d319ac08480090186044436e818d0202226417b934f14d20a1c2c980b90006081c16c96c280d318540108068811f01b405b8021018604440b880db03a2023c2578283021a0c642c5878701d2287c50e8a25121a473c45280b90d5a089c06080370cf63dd47a0842f041503d60918a6881d312bc08687870042215c999841f031a0c4c4268f4d27ee103c07a8064811f01b40e880db016e008406183b302e2002408481bb04b2287c50e8943139e023c2c591cf11ee0bf4074842f086205ac2818501037905ae2ea87c10e7103a601080c304b2287c08480db011e162c47b82fd239e28944528a1d139e26ec00481110766134c2d480030e761ce428183370606244c4ae8c7f08d61b64192832108b9023e51288a5144626bc0e880db0042030c08885a9107e030401b83911b7e067c080831302c6107c7ba889903ed01b6010801100da287c4fe882b0c26008400881e7161901b6130866b02e203a430a80211992107c04791bd27ee185401094c306263a9c1ed81c900ca01b415086ca81d30984010801102e2134c5598319105627e46528cc91c6203a40b584af021a023c3c3884d27ee103c07ac4a30aee068c07a85c482d720ac4fc88e7194a27ec4a183b302d627cc15f885111ce32944a1858b1e82060467e82af12d2002c96a86f91a02115c8e4820a8017002c23885d482d70afc4288b3f168e417c3e082b081d300840088ab3105627e46528cc91c620afc42888e713f6250c1d9817109a603a412696d502d6162c7a08181239233f404089dd064e1cb4257810d0fc60c043e44327adce5b3c158c58b01f6002c15843018d5a082a158c5030ba909860b880210506098430a8069a0e601a42e0426182e20a0c01080111566098441589f9194a0ac41898f6f02c507de1fb81f682c70a0c010816327ee103c25185c51e864ca4199416382c604fc1ee42b195660084008882b140626bc4fc8ca502e2134c42996cf0f621f042d4883f197202844bd899f056214ac0cf8b00850712bc0868787109a065c9fb4277828e2934237426180421994188813f02c64fdc25187ec84033aec50f41f78a560e020ebc0c301b602dc27e82f9084e048c9794197859601240c9c327028a3f6a0b8c9b1070505ae65c8b56829b2cfc33c88bc81eb213420793f71e8616f48bd859d1a16142c00c843f032503a62ec862681371b043c6809a811f023c2e08e5b01da19e4999408f9e86023c0b4840d26520192047cd171e1a01b403240699e860a9a013cf4306210086013802128ea075c0574021811e009c4c58069237a00dc26981d70a46102c1f2802101d220ac4fd89f9140605c44a18ca511ce26bc0a6816b0e5a4b0c07a810d16fa2ecc3f184231a32162c051819f1dd217a4354416b994a46f41418bcd16fa2ecc5ef831b0d5e162c48c80a311ea13ec1dc8636811f009c4c58069237a128c0eb840b07ca008407482c30b8a0e141658037105627e40478ca501be2f3438287f681bf109c04ed6452c95023e4fc8a05194a229422f986f262601eeacd964a80d3009c04e808f00d201ec0748125004220ac4fc8ca5081606145c88021004e075c130407b904a165c18584130816458c7cc878f1032042c03d80cc80d3009c205898b01d200840eb81251056148c1f2806902d607da034c9fb13f2280c5028927194a34dc452912308ba117c9898069033e067409e8b02811f0494013898b0a46102c1f2802101d2037c10081a5011e20ac13b872d13f2239c65289fb128604940b8814d032e03d6718842701ea152c7a08b6c84ef27e44738ca5034a04940b8814d0506065e5be8b911766108c333947f1d46449425b800082e327e45028ca5114a40fc0a6408f8586046c04785c0829b2c245818ecf163103d6218842f084e0ad45b6894714da03d4283413197ca109c5bb409d804e262c0eb840b07ca0084074813128ea02748de8171006e065c0a68a78832f2c4c9328bac813b009c0989475013905c60d0871702e1053650288a5029905c6b0e8b76829b117c38b81748263009c2058d2f13160f9401080e9026246f401b882b13f2281465288a5029a2c649328bb2829b354481f8b088263008401381d71361046e161814d0b8102760eb9046804f009c426878707e202ba013c13104ee009c010809d0b920d6204ec02704ee05c40108163013a0c2c0cb8348813b02742e28499203e0d341a4811b03c602ec6f0409d902e03b404e9400854f0124857831080fb01f404641639096058c426427782e2039c010827717e50a0eb259647199109de63d884c83f70dfc18d416d82da343a0a6c2c3070a0df42df407b80f610140a640a38cce19ac5d94027804e0fc44268787208d009e013947501450616335964a82d756e438e965c804f0614185884b109a05ac41285970602009a0c2c18502d705c4426884b021a31ec07380df02d507de1af8bcc830b00840b881250b2e03a4425884d021a009c63d906b30520614697882b13f23294b258cc9059106160b3866b196a530a0b8c84b030a0432013c5970b8a039c0b1402181d2009c185802102e20f94205898b03ae13f41c191bd0946036c0fd80d128ea208c7cc81d1006e09dc07681a503ee02e4060819f01fa162c08881131f6e20c44a886a9121a159c2e784b3278509de3c785c483f7262c06091bd01b6)) (q (ReplayFast.packedGroup 6 0x18b48254035801600c405c8003006a04241168136806b042435a800901b6074482f81af143a16042c589cf0e2a1ce408984fb022a04ac0dc40318062002c01a84a73076026c0058031006a60ec02ac055003a279202ac01d100100d67208031001660ec7a7403381ca228a018c00b00661e5c0308031094e356c88f8813036900c60308035006600c4ab38021002201544fc808c80ab0084005866b0f2e004465288e71bf606147d58b7316d229749f48b6d104a228c17a80e5094211ca018c02100220234ab3802100c20b0c00580330f2e21340348ee7108e27e465280310cca0b7c1b682d12c963f6c2bc86c100a900c677382c306220c5c0b2914d00e64a7c2f882a3006101a60088ab3105627ec4fc8927194a03547da984e80c300d400580330f2e00840088061094e356c40990c9156620ac4fd8d410b850186ab38021001600440198061011a27e465287970cd6214c0518068811b0494415406980d2018433588530e225932034c0610cd600840058011006600d404685970f2e2e1c307882b13f2280c5028ca5135e2294716885313d601a432487ad0626209445181b7161e19340f983f7212d02363cb8ab3105627e465288e7011a023c04a87971c62028e42687ad059d023e0468ab3105627e44738ca501462f5c52f8b87175238b4718884d2666162c85a912513d64fdc07682af095201b4239408d956620ac4fc88e7194a028c046808f216e02565c88a5d1765023e5d58e7f17110236559882b13f2239c65289fb1a82028c5eb8a5f179e2e1c5d48e2d1c621f04324864d224a27ac84b82af07ee21349fb84a900da0cb4a4281cd27f901b617d846880d352dc5eb4061806a002c019879700420044161884d07ca4fdc25485c50b7e033c2f98b1b039a1afa01ac02100222d3c11f80351672018465a8dfa80c300d4005803300421e5c161884d220a129c0ca911e806b002c01980210f2e08fc5a78011006a19ac86f8b3b1ab61b04998857e806b002c01980210f2e2d145a7801105860a0c4268b4707ca1c4459d8d5b00d220548568163083e5ff2019c02100160c6c08680331a9e4fd400e8229000a0904b2b40338042004400586cd0b520c6c08693f50e46109c01982f907ce2bbc0fd8a1f143a289449689fd124e22946da832f050e01fc89f83bd113206a40ef80ad11fe234c06e40338042004459d860f196a07ea005c021001603440a1806d011a044405b84fd05f202e43568033015e008c43a80350012042433280db0b1637c43f888f718f600dc4c8894513a2054479f80610de603ca030c12d21d100ce046800b00da02bc080802109fa034443d884b1dce37c476380950b2e208403085c10b8a185497d8032811b002c07d80210016050c08b806d002203442d4808f011a00d4057408d80160084068814300da045c8018b710342046c4fd808c82370be449387f10c5e44fa08bc021002201b400580fb0286400c0f389fb1a82327467a814307ce1c7c17c80d10b5235043f8817b1b6a0cbc2c9858b0b22074c2e6835b11a2046c0f3891f019e0f9c5018a05135e22948618c4d08be108c1578669022e17cc72d411b833a372207dc023015d023e559882b13f6350464e8a05114a280c4d789f911ce2e9c5b88bc50cce19342c582f91b6a0f9cbde8e89065e06ac8968303119603740cf8dcb02bd01b600593ef015d002e172806d02e2134c010800b0586165c0eb85970586463c0768817101e00449f48ab3011e20ac00389f9194a239c42b8fab1fee107c10991b8801701b4010800b018613f421380fb0cd6215c51288a522da030207dc17101f61854010800b018601b427e84270b82033c08d866510ae287c4968e6b0181046e83984990c2a170408d91bd062204a4a7480bd0fb604e44af86c904d2066a07dc0210016030c03684fd004f0f9c21380db20b20302005c02100da002c9ba80110b52009c50f8a1d144a24b44fe8927114a327403f8d2105f2109c1f38db5227e5ebc19783bd035204bc15691a11196243c18190932355009e036800b0cd605aa005c02702e2002c30a85c100da03ec50f892d00420044067806d26ea39a469040fb86da199483984990c2a170408d88571f56107c4128c35072a458c2f195c103a9009e0b8800b0c2a1704010802680170084008806d02e2134c559882b13f627e46a08ca511ce06040a68cc91c623274adc82bf10a2250c7da867f16da51fc2c590b52392002c18080fa830300840088ab3105627ec03689f9194a249c06a816b90ae03a6adc87052c9d0356332906d2c8a0c4421397b080db0b94036918f01da0b0c2c08813076605c42698021011e030c05b80d5095e4ccc139810d143a1e1c07a894314623e5c08084fb2e6a18dc094969c81ab00840b884d3076601b48c7808f016e030c08882c301da069440b8581102616a40048109037629a408080b900063c748258a1f143a0bf44dd89cf0e121cec39c8113049e140c10981cb060607344ae88c6811f0b0c07681a50b2e160400893e9156620ac4fd89f9128632944738cfd13d6215c4298e7d1e823fdc15a82af001635941a18969016a130c37c87f080d30a0c034406d85ca05c404791bd27ee01b40f584ae80db05c404791bd27ee18540368021001204240dd80690cd6035450f8a1d144a24b449c89cf114a03a418980030e76) (q (ReplayFast.packedGroup 6 0x21541bd839714be1f0c48d8095101213ac1b781ff033e00d204ac9fb0fe20bfc687975e809b013410094c2809b0d3ca5d8eb9194e359a018c03100162e8c01580710fc6469c5cc804d0022025441589f9194a3c7482f866517260b144128ea706521b0c010404d809a214c05fca1f13fa01fc583404d8cca19bc5c982c5104a3a4410685eb01962a4c132403180162e8c5aa842d070e20ac80789f8805700ac00580c50c8e002c017802b0612000c05c80b70212002c062804d0b0e160c2c480bf06a200c406180c10222067c1c880d701ba035478e8d4d143e238c4968709024e136c34f40d58ce619d406a40dd885e1c246d38a1f0e0e1bfa06ac0d707220a6c0de88dd1472041490e403180560c24084800b00b606ec00180b9018a01340188a1d139e580c50f89bb063e02dc38485ad0db206a4140868a817f002c062830900e21f8c0c680fb0e12287c5128939114a026608088090222030402b819f1c42082401a820709d62472026c02b0612000c05c80b703760424005805b018a01342e482c50132030c05f83510182044409980dd1e3a287c50e88e3125a0354384812c8267035c3f888f511c2261449487090b6a04b6247869e81bb19d4339866501ba10bc00696c281bb0bec17e82af037a236c246810501aa23846fb40bf8612040480680fa813300ac060802b06120424038800b00b606ec00180c5016e02e40268031143a273c39c84fb2c06093c32a8099058a04443f1819f0cb20c5c33282d11a9a14fc05f84fd04ae1c1c0ad40bf881609b2018c3091ce6215401884fc81330c2407d8a1f143a23dc4e782f5037e580c205824f07c204fc06e404d8222036c0e881770d66417c51380b5143e287448689cf0caa45d4b018739097a06cc2a3402bb052002c108817d009a27e4652802b178a3c745e1402b8016013410889f9194a592c03887e3017e400c01591f2812f38b43f88543016a1aa40cf84188057280c4d789f9194a27ec1a88f1d10ae214c4f58e2d14be107c3e0829b056a237404b85c900562d1404c8b0e812f329442987c11e3a38b44f5860911ce2ea43538583012d02fe10880bf026e043675c8b5a817f49c44fc4099940634dc4fd8d410511025e3f88655016a106438e819f0a861aa2026c6750ce6002c04b80110422182486289f91406329469b809917862d0c98582af115a3a4c389804d161a05d4a244099801601c43f18097002219cc33a82110132400c09691f3218a27e465288550e0a10bc157841f218a27ec4e78d410c12297cb278b450626196405f810d212d04b6008867510a247cc3dd87c30c3e04b204cd0c513f2329404c8bc51786046e6b38b5a8133046c09c87052d51025e03887e30016084409981510132025c4fc8ca51ce621545b8841f00550266005821100e21f8c09981510132107c213802b19e9026642a8705143e27f404c41518272053621681cf2d5104e609c8b5b079e215209ccca9026f1c1475c8b5c826719d4c4d885123e61eec3e1861f277204b648d90c5140a229438f969f0069046e8f988510cea1eec3e1861f16ba246c1c38eb9140a229438f81178d4200d2086c17b0ee22024036848d01a901c6038810d1a9e02ba079c24d147d022e10f8a5280e3043418d800b01e603f4062808b017202bc08d8a1f125a1c3c089812d0e1a038403880c3018204cc08b412d81e602e4004831b0116043408480af023628744e79603143e002c06286b502220404520812d27ea13f40c4825d04ae135c32c812f8caa07a2096c66b0ce619d49fa84fd037e096c86981c6823739cc08bd3f509f903ee0c6885481e7002c07980af01f648bc117870b0e4a3ae48628b5d16562a4c00840fb80fe2c4a079c9f9194a02bc18d95ad021a39cc07993f5048103ce9fa8b7681bb102c0b640d5937232b43f897a30db102b617c83e7236236d2051c00b0421026e16b8802812b2dac59e91a7084e040cbab408f994a30a404791411989023e6528c290cfe0236918865280ef55cc5be407195260322035d5ad10aa287c4fe882b045e1834035824a80d3002c1174061834e044a023cb7d04de43ac31c8b4e806b118c6f5845e804f309c01380712ef900c6005841f031a00ae1868076804f309c15b402580561f22010c2c70521002e0108031001660ec01380350049009e010803101c2002cc1d81568043002c0138021006b1e3446140218062002c01380b90612008406180090212000c35a803509fa0be4213895f1ce65b0c50f800711ee13ec760881d0c6a0e1201ac0310016009c05c84a70612008406193f5021a1e5c6ae8813018243241c880db20be287c49685c2804f00c418480210186002c01a878d0d82011c27e82f907ce109c0138dfb143a249c1de824f0ebe3e5c08a86e309520caa013c0210062030c02384fd07ce0be400580351a9e0434360878d06120b0c1f88ee702de1284013806111be044c05c8427034e05cc49b87ad124e504a030c6c10f1a227c875812b05e26524188936f286a0db2013c30909fa009c0614047801600d4360878d0dc612a48f4403580620c2401080c30012042401a84fd05f2109c05c80031ce61ad44af96c3143e23dc09484fb0b0218d402440358062038401a8031038900d6018830900164fd408680030012042405c86b501c21e5c01a90b7143a273c39c866b008e) (ReplayFast.packedGroup 6 0x1f8c1468d2f0e5a00a402d89fb13f232940158faa80b71c14086402b801601c43f18001002a0a34697872d00520c7466286ed0f0e199401587f10b020116102977c80570bfc0e7402997862d745b98137070e0bfc65989f90cea3294614808c802b1e1c6874001801600bc000800b018a191c000830900e2002c02d80c50056005401484fd084e0114028c3570185011618484fd084e0424062811100ee02e400186b51b4e287c50e8a25139e229439d825d04ae196402284d7025d011605c8427018a23dc18383b50caa062c162882506520d940224029802a000408483090016016c06281110056041406180b90006032c35a80db03a205dc82f8583143e2874513890d139e173c39c84bd00da25d432a8504802b0004038802b0f2e1b340c68101002a287c50e892d1272249c02884fd037e017c06186dd000e0f9c89f8dbb065a0cbc09480f1039a033c014405f80020c2400580c5002a287c02881bf09fa00ac0388a25114a24e450e818d0f2e01843f1822119d602e400186ab01321fc2028c02b00e200040808309002a287c49c892d020a030c9a7820f0f2e04ac16380bc802b0004184800301f50006005802f0002002c3a980150002002c026c647007b2dac05f8dfa802b0054000800b0ea500560008647000200f40158071001619ac8d38b9910a61c4c3888a1f16462dfc4fe8799002900f6005802f0002002c3a9800114f227e4652866b298500c699c8b548003002c017802b00e200045ef8031007a56c402695cd10ae02d4069404d96ea1f8c50f810313fa2d1c4158077073a2cb201ec0310056032c018800100162e6c5ef8a6300e200ac3cb8bab0cde2f3c6878011168e20ac11289fb13f2281425f84bd1a82329447388a52a7e037c04a82af165a01b45678388806300040058b9b17be01c43f196b116be08e475c89fb13f228146528c29114a35440188b75198a343471682ff057a00f415280250e26067c48d8034806300040388bdf00162e6cb588b5f1d7227e46528d51175627ec6a0802b179e04145a380ff0479000603887e3009a1aac35a807b000200c416288251d222f5c5b98b452c9e040c693805e8063000402686b50d5600ac03887e317ae2dccb278051143e040c4fe8b450d9e20aa000c07b009a1aac142804d0d6a2f5c02686b500f6297c5d483510d761af44038031297604140088b45105638244fd89f91a82329453b8d5513d600041c4841907ee4d1203dc04d0d6a2f5c03d804d0d6a00c4015808b002220ac4fd89f9124e32946628737168a3e9c1f38b72811734bc35a86ab00e21e5c6758f8f105627ec4fc8927194a331468687c30e6e297c7d38b731c5a13ca03dc04d0d6a2f5c01580710f2e00c40268d0f002220ac50288a513f230a465289fb1a8203cc35a880729862d745a296a91c5a19cc91880d4809b00c4015804d00f6035c0658b7d01162d3c08383e72f99022e03d802b009a035c03880cb16fa2f5c162882514e600c43cb800b0616022c03b8e910cca0db41d08b35041a2c64155882b033e28045018a05138a26bc452884d0d520f94516845f05ba107c212840306ee0ad40fe87bd0a81035e03d804d006200ac0388bb317ae049c72780d700ef1e5c675986d05c2204c03b412780f601345eb80710056025472740df9c0a19b204ac79702560254163829903321a542ad804881af041c008924e80f70134015807b016a004441589f9194a032cb2580d38cca017e162807100561e5c069805f01c9034e162807100561e5c18880cb104a0ca440c86c3041a5c5410c82f105e6086c3fe8ee11099032e162882506520c4c75386c3041a051c010836d087a51b205ac07100562094162879700160c2c748820d1a1e022c332836d2c96287c4fe882b06f25d8410a837281170b144128e91041a0ca43cb85f10bd6032c54984e1008a1bac19f884c80f701341a88031005601c4005807b002220ac4fc8ca500a220ac4fd8cad011627e44738ca501a627ac78e88531c5a2ea43538b450f82493c11280b508320ad417d80d70fa5034e33294bb012a19bc13d407b809a00ac082807100a2287c4fe882b06f24b5c16397610f2e61b4170807786fa0e12028c0df00f50136018802b00e201345398b67070e3ae40288b4f00ee049c0698b7c824f2f5c5b38eb913f6350472780ff858a1e5c09580bd833221341f28db1054e41c203bcbd716ce3ae44fc8c29070e0bdc10488e714e61e5c5d980bb05b601dc05e90c7044a17dc25e80ff17221a440d2841f058e049c40c86c3028e11bc5268020824f20547898924817b2f5c3328e4f012b1e5c0bc812b058d01465b38eb913f230a41c3807100561e5c04a82c5017a0b145b380710f2e0db46878b7d1e52317c6f981f111920b8417481fd01e2091c02884ef09c617b205ecb671d7227e461489fb124e01c40158797020a2df47948d2f05fe33ac0f8812b06221b0c09480bd1f360efa082c07100561e5c687409596ce2ecc6878076809b0254008882b13f23294a6186750ce603cc0158031009a01c43cb80dd16ba1eec662822d0e262c7206ec82b140a22944fc8ca513f635042168d6710aa2d143e182f701ab0a1c1c4409594f227e465294c314f200ac018804d0b9201c43cb87e3012a2d743dd8d0f1989025650288a513f230a44fd86750ce610b41c38d671482)))) (q (q (ReplayFast.packedGroup 6 0x45d0407180022f8a037c00117a901b60008bea80d300045c7406180022ec202fc0010835017600087a880b30004599404d80022dea007c0af000201345e5800f00460d84a8982351ead01460c1882a801f00040268bcb0c9600040268bcb2a262f343f18bc31686296c0078ab3219602cc7ab865d140a196c43288a502ea3dda007cbcd00b23364028800e80b327ec11a882a80a300045e580b116e21a9402c8b5a809b0004026809f01a101360578001005216a43828bd5168a2f5c026805100022f541fd8cd90162307c5b9864b0d4a0d8402c8b5c80b71e240cb4059801600842ce405193f6079a026ca5f29762acc5d4882b13f627e44dc8cd91a82329432e865b239627ac13a81e912c2013440288090b1a1ddc0e9832d0e3a124c42086d8809b239c6528e7d2e21011e00089fb13f21fc4bde82f7053901066148ca508662aac42b403f905603cc4fe87b8807700045378b7b2b6a0be41f381031ce63ed468681552f5e2ffc22f82b30fd2246c171805900ba0a1c48a813c80631d6c1b587fb05820bb2014c001014e08440008292804f18345874021827e3b4c0c94015862e0b34010400f80022f2c1b08c1e80170b141b6800586ea0c440a280188003002c002983b0001002e00080d10c8e01a2002c00101a2002c03a80a3010a0006005800500ea002c017800500161d4c0058015002220ac4fc8ca5001e001403880010f0e009c360866b1992214c20f87ad1eb20134189804104a9009e3238210802b00140058075000a002c3a98015073a001400080710016191c591854504210056005802f000a01c40008787001620ac32389f9194a37ec6878b6a801f00140058075000a002c3a9800f000a002c01786dd0029003e002800b00ea00140058753001600bc0388001001e15147c7800500160052007c00500e200040058027001e00a418480c5016e040433585850246094a014d70505ca00a41c3803a80530ecc39687e3002a016c17f828d1d72023c4fc4027804e0c2406280b70202030c335858501e9009e17286dd0cd6005402d8cb9143e27f475c828c802b20ac4fc8ca50c8e00c2007c005001601d4002800b001e34bc5be8b51049233241c38cb4801f01c400a8000800b0004038800b001e0014030826f0052001c01384fc805300a401f80610d821e1c0958f2521d61b8c1638e2f3292126c44f82d505e2213418880a5008b04d434a4027801601c4000800f000a01841378011005200fc559882b140a22944fc88e7194a27ec6a0878716fa2dac59c964516da037c5b9953f004d00fe1628825114500a603086c10f0e0394166994921d5009e5b5865916e6291c5b6803f0caa0b6c25e82b5055e01b487581f5039a48d2002c001001e1b040388787001601dc137802701861b74184810109fa0f9c002812b1e4a43ac37182c71c5e073424d889f1d6e0bc44948311194a260a013c00b00e200043c3800f00ee09bc013800702560b1c79286c10dc6126c717889f05e20c443328d2f00522d9c7a2804718b229e2014c0110fc63ed450f81030695009e00893171a5e01c43f1800b16fa2d445b58eb913f232946148b730e260824012ccb91d722814452805e801f0004038800b004a0c24062802700c213f42138051004a01c4000802700c213f41a880b706121e1c3f1800b061602e4356804506f200a403d806f0a460b2c00782c5104a0814024881906da4a7c7f58dcc801f109c42b8a23135e287c05c80c50222404406d818f0b0631d45178a27060e0c1425e800f12fe15c408f86a9033e0202022c02500e20004013830900c213f42138787008a215c51288a5048a2132040c857143e243405c80c50222404406d818f0b0631d42e88307060a024a03dc07100f60002013c025016e002c062830900021cb40c681010102030c36e82f7004e01dc27e83e710ae077450f8a1d144a24b449388a5024636c451e82871de22904c70407780e200043c38077000201c43c393f8804f0094080808101860bdc36e818d016e002c06283090222000403887e30cca07443398675058a02e4356808309fa07641f38027128a254450f83bd08ba39cc15c827f0fd2223a041c78703260c42040c0250202063405b830900e200043c38015017213f4356807b059621341f2808110ae094c50e858105a5020633281d1058a081203dc7872ef901163c380298cca07441628044804f24e447b85e5181d00961728071000200a403080e900e2000401480610e5a028c3048025004e432c4fd89f91a82249c652831d1dfe0e3448880ad2709009e01280a300e200040148027073e020a013c60900c21e1c41589f9194a0c747da8e730cca1eb40134025814618240388001005201843f18b7327721cb441589f9140a32944528e731a1a491c01282b32d3e118a013d77d00de0814409802680c31e1c0c9806100ef0b2c0cb8a31058d01862ce831327ee3c341ee83e1058e10fc135801900e60b540b3405b8c122d52014c0290c12002c146402b87ca3a12014c2e500021cb403887e3001600ac02d8d2f051a004498b882b13f230a465289fb124e35040798cc51c5a343401487c7056a0c7448886ed015a1fc459b85e506a5017e33986750102248c08b405b800201c40158011105627e4652814d0f0e215442b87ad0cca0c8c1878020805701c400080150016) (ReplayFast.packedGroup 6 0x2002022c005180900ee002800080670014015c06f004b1c2c0384005804a030c14a8004804b0044002401f84261e42002c005003e03443258080803f00140a1802301a2007c559882b0c960344030808b00de162c35a8046803f00140a1802301a2007c012808b00de035435a882b008e161403a827101e1009601c80048037001c3944013887e004a006c9cf001a1ce2003c7130e222c82002c005014e00140038c830cae0122003c005014e001405687e3003e001400386cd005e20ac4fd89f91406350465288e71a6e26bc00d8657011a01ec0378c9f261638b415a829b11ba00ac2e48025011603741448076804b1f8c41589fb13f232944738a03135e4c2c015864704420084012402b993e018404c80b500c633cc8ba85f710a6195437c8096804b20ac4fc8ca52616191c01580bf004a020a015c59d0015006e4158a05114a27e465289fb1a82336459e8075149e2e6460f865d193e0fec059930b1c5a196c15288651196014c147819f26b5001e110802f105627ec01980070c8e195c01d400780ea02c45b54005803e0014040811101860c2405c801b0226001c27e80850056040405d80db013a02041f487cd0f9e06c432580212d3a011205dc0810c9602f2015c2030db5006e05c83090102021407a84fd0036036c015809d82120024740905e80571b043c280ef1ab6038c05d401b810a02e418480810b2e432400d81090012000c35a8c1f0c96284c50589d3194a1ce478e84fb0591006e3c28231022a12a407c4005805642340158007003e4e9400d8ab3105627e46528ab3000a033c04e8a5f168a02cc5e74005810a0014076918f2665006e0158007274a007c00d882b0c26459a00dc597010a27e465280052192006c037808b1ace42dc05e8082803727e465289fb19b227f432580bd018a03cc06596a70e22006c5a240cb968e5ac43dc40c5846e183cb5340bd862620942cb8ea7228e1b0c10681d5051500161f487ad0f9e214c332866b000902763898b2d20be2c92024c06f007f1c4c02c401b8cba2f3c5ae801b0cb603a40f4402b803e0214015803f169e2cfc79d87ad07d240f201fc02b156620ac4fd8d4119b2007c01f806d01620fec60f8b7d0c961d8c15482c30256045422d81470092156c34a8997032202f4066403f80562acc41589f911ce32940428221003e1f8c01f809d00de03140308099019e292406580e30075027601f802b156620ac4fc8ca513f63364042801f0162027407280bb049a03bcad080b32d6103be3c280ef022a2492072c0850626038cad0841f183e192c3b182a90256045413b40e386261b043c2823101de1b9419c812b022a12a440781ef1fb601cc0718134813b564c04e87ad07d100fe0158ab31056280c69b89f9194a27f44fd801f094e08c489180cf107a00fc3b640cf80de026478e808a807f129c11880b1013a0c4c25387ed10ae107c069881c8057007c138802b220900ce03d8b392cce0522015c01f04e200ac078806e8057007c1389567003e0214138803301ca00fc01582710952128407c859701fe09c425484a101f2165c25882eb00e6033c33594c3024a080207cc9250b2e1b043c28339113e04ac7ed813b01c617d2015c5970462049453c89f9194a530c332866b0056242409f8310805704ac08a86eb124a0734015403f9a5e306c01f4033803e09c40508125105627ec66c803316fa0c4c60f864b0ec60aa4095811506da042c21e95c08067007c0428271104a02842cb8033062603bc07c84a9094203ec07fc9090c96033a07dc3130b2e04ac258810b05d601cc07185ba81f30c4c092882b13f6336407c8763183d03e609581150dd60734325802a8067599c5238c1b1eae02cc3b18b75022a00ca078c71100d103be3c288a3025603b2067c13f054d00ae0a3812503860aa4067836d00562c6a072c0b113f620ac3078b91170e03945a940a1816227ec41585f3150e0492014c1410199007e00780810072003c0bf800f061202dc01487e30102061c06181110b5202e4384801f143e2874512892d19b222948e5865b0cba210c07782970da62474468832d066a313417e9074803f02e43848113010202840e88cb91f6a215c429810109fa107c3d680031fc2007c325804581da0c4c02d8021017a478c039800500920b3416a8044814338b405c8c9f0e121c1c3568081030e030c2d480f501e2307c50889bb0142042400190b71b4e31cc9f5842f18fa0ad436c891103b6074c12f40a1818603d427e85970fc603e40618081183e285c4528a11137603d427e80e10c2a061c65c88570142040420f891b06260304069819f189a076c0ac86d881e303d427e85970102044400480f101f319943358021062103d604080b1084e253c8b580c081e31df43bf8c9f014219740f440efa396196c32e81f481d33d240f0885310aa19cc13140e5816224dc17386f51b5d000600081f8814f000405340df8002436206bc00109cd03560008250802f000400b40d38002299a065c0010a3903160009736817f00043da40bd8002333a05ac0012b1102b600098368097000402540a580023dca051c00104f9027e000942281330004a5f409580024172049c00102b9023e000951480c70004031408d800229ba045c00117b9021600080f8810700045b24081800203ba03dc001169901de0008b1680eb)) (q (ReplayFast.packedGroup 6 0x9404c86bf121200f40224031885e3fca010c007013e0082006d00306c22f0c5e68bc51a02003478e402180560b0c02d8021007e013c1ee8e99008200c41b380868017165c015805b004200fc742800a80f72f0c0508bcc802b0b0c015801f001e01ec0168097002a00f40478f5300e612747e386948143046c5e240838b2e00ac00f800f1d4e209441786c7012e0dc404187a2813f0b0c003802b0096016c010803f00e60f7401e993c813b2e9c33c96d480030e4c000409984460002043c0870001025e1988000812765c4000408f86aa0002046c0c70001022e05480008113151400040838f1e000203fcc07000101eec2a800080d71e6400040639c4e0002030c4370001017e4de800080a70224000405184ce0002027cfc500010136c36800080975c6c0004049af420002023d64100010116ab880008083053c000403fa5b2000201ec0e7000100c61a38000805b0d24000402b861a0002013c409000100960f880008047078c000401f8746000200bc53f02b5003e00081e3021d001e000800706f2003c068976100ae008c01281f130da65c404f81692772017c14f801f004e005c3858c52802f0004c36997102d24b8404781f1013e0b8400b84aa804f04840004023804e001a007c0072ec200040038057004a65c4c36816900be0a7c9dc802332220de40f889ad0616466c04f8e03001e099c01d86c11b9a31844d182151d963b7c10e804b0c9e00f2011c001000e008c02b400f800e015c0079761000d003e003800f004f0e7c03b40258122001a007c64b00020c2c0038379004a007400788130002151402240258002008e08e8007800e00940154007804a01bc01f802500de001c06a802701e201dc011808b009a034400b808305fe00b486480610b162a6a016c07500fe161456f40278022009601c8006802f000418581f1086e099cc3699710746466c04781691b9a01cc22382eb0fa215d42a8400fa7a20002003c00700de0094003804d001e005c036806f007e00042a2802f012a00b200bc001000e01b4026806f001e005c04180930a8a025403b8cc5143e1c4449c80692cc643240304017800201bc21b803e800f192c003831b000e003c00b803117a2028c2f989e5245e2a1c0134031800e005c3858b7716c21a0c5894017802e0004003800f006201047be806a80831c2c0984031800e003c36080010e261c2c1338b2e805b4f8c4154007800e02b40428007001e005c01882c5005a1c4c64c8d2f002e0214007802f105627ec4fc8cd9194a219c6628da70ec600043d6854519d623241708b5f2ebe1fe436194a1008100c60008ab3105627ec4fc8cd9194a219cac987630f5a1eecae686c10a8a00c2016c017000e003c162802d0e263264022c00103e261b404f86eb32220a9a003c00f000e2f5c5be804516ce1a0c58c4045800210dc7274007801e005c0038d2f008a43242538ab3046220ac4fc8ca51b4e5732022c001002e1c445b48a4b07da593405540078002003c21b8085000e2acc41589f9194a564c3d687bb07d25732003c00f2192001a016c2c50d8200b201dc2e1000100ce7328000805b5bd4000400f802260a4007803317861c2c02895b914b62dc44fd89f9140a00b466c8ca5114a4bfc6d38e130a5a2192019c705002f005c5b9402d884e5dba013c0271731003e008800f003b08ec8e2400f8022003c690801d0e0a005c5eb401d96b61a0c586401787da0522007c00f0023037c037400fa06234841f6800506c2013c7ab400580020e8c412830b0b2e3e6440c91630f1e0cc408581ed019a059402f4001802e00cc04b80050056004436e800f0002050c00283fb005a00ec5ae82f71c821c942538b2b003a2a1c36085f31cc21ada01dc70b005b00040a183fb00221b74007800517a22d8417b922f0e26129c5978ec1290900460088017810200e40004011800a00ac000801101a241843858001002203440028c52802300140158001028600440078017005a2dcc05889fb224220aa016c70b0002050c008800f002e00145bb80a11001005e18980170882208c0688f9900a603b41158f1b2d3a1f54052816506560122000c0050636000404080c3030e03f405c87b3005a04040c6885519020302016c005063600040bf808103ca030c14a80b90186001407a84fd005a00ec05d402d800a03f43d98081030e030c06d81d10daa28745118a2519b226bc452802d0182584c60f403b81fa018c10b4001800a0c6c0088001008a00cc01d96ef005e20ac07989fd107900ee002831b002200040228047013a2acc03d882b13f232947a84001800a0c6c000803b0132001418d8001156600ec008882b13f23294046807b29ea107c4fd8cd9001e02cc00286d50cde56b407587d90d82307c18984d51ca10236002808c81670014000831b007601ec008800f000a2acc41589f9194a53d420f866f01d61f6418980ed01a6207408c4001816600140008097a38a1c2c04b40b3800a00440078271245d02760028011001e018c917409980220014559882b13f232940468011000a2acc41589f9194a01ec79b86d4812f001432b8b9c80f7001403d8bac811b43e436a8b3e80f70044559882b13f633648c989f9194a294c32e8d3d1c5a01ea006c665001901ee91f831480c71854543405390464d0c00b4049867a01ca023c9e5000a) (q (ReplayFast.packedGroup 5 0x12005c4a700fd002600180ae800b000c00080fc8007001c01c80070c9600140008009000602e4012811302a6129c007801080130004053800109fa000c05c801b00021b043c280891ab60702001c0030c96001a001c003000b00040534003800202e405b835d000e000418480050016036c06080b703a200dc0cf8dbf0cba04040008007001a036c05c86ad0fc6196c00981090012000c07b905f1a9a287466c89cf2eea005c39c40138586016c01f8014801700040d680070c96000411080c1033e001405c80b70d5a1f8c0098057031a006400580a680330004003800d061202e4084800900065ff46d3816107fa2874512865b04f2273c45289230e76118c15680348027000400380050056007c41280131d3600641b681e50002209405c80b727060d02002c00109fa006c05c80b7014e00141ae401b8002001c184800900064d52002c001000e13f41848085084e0fb405b80c1033e006c00280db03a200dc6a89327144628943b189af114a1aa423085670135006e0008007001a030427e8427020206fc02b923d057625444a6852d0efe197449c8ca503ea08241c6400d80020442003c0810003001c000800d01a2006c037870b0e2601c402c80250c8e01d200dc039001b0004003800d00ee01bc036870b0e261c44038805900d20094044806b00ea025405f8ca91c35003600d800d0cae08ba00dc01b001a195c641401b801a007400d864f1169006e000800700d6006a00ec001001a006c0038051009a204cc88803a80370004044800d005e29e44fc8ca50cae0102006c001001a006c02a922e8037000400380250036129c007864b00230b0c2e2400f807a018c4848032801b0004003802b0d82017c013803d011a01845068fd900350006008801d0072003c01480072062007c024802b001e0d84048802115663d5c1f2802d007a01cc291882b13f633640b080470046014c4fc8ca5071e019c000807902960114c14800d0cca1a546aa89eb0e0a14f4bba90968043003c4d89031015e0084014c07d13f627e466c8ca500f61c1452f8bd7179e530c018865b2eea1982010c6150b2e001c015801f104a004c0248e9b003202142ba93830ac61fe446b805c801f26c481880af0042013c0078ab314f2035c4fc8705194a02745e6400f815e40c44d88007009600ac00f800f071e0214014802d007a014c76980730932143cbbf4029800e00ac01f84a30f1215dc3fc8fdb00ca014c021802880cb001c01f850f0a75013e003804b0056020c02786c904e6022c7b891bd007d013e30a80648077024c0138909011200ea022c2ef062d00ee153803a80832e8c3689584804b) (ReplayFast.packedGroup 1 0x1c00081e5000a000400180b90016002400682430225003600080d90009002e00080050172032400486c10016000407080010466))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465319 : (runProg 6 (evenMask 217) (s2465319,get4 s2465319 0) p2465319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h46 h48 h52 h58 h59 h61 h64 h76 h115 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465319 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2910 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3862,Z903,Z903⟩,Z1499,(R u48 Z2230 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3313 u96 96) u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z3945,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1681 65),Z2399⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨(R u57 Z1231 57),(R Z4017 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3697,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,Z4103,Z1379,Z1379⟩,Z2064,Z2776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3037 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z3884,Z951,Z951⟩,(R u32 Z1535 32),(R (R Z2274 u76 76) u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z3965,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z550,Z3548,Z550,Z550⟩,⟨Z1271,Z4036,Z1271,Z1271⟩,(R Z1903 u69 69),(R u52 Z2663 52)⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3746,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,⟨Z1395,Z4121,Z1395,Z1395⟩,(R u121 Z2104 121),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u46 Z3178 46),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,Z3908,Z994,Z994⟩,Z1573,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),Z3981,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R u121 Z2519 121)⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,⟨Z1307,Z4054,Z1307,Z1307⟩,(R u7 Z1965 7),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1452 u61 61),Z4139,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2166 u110 110) u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3244,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),(R Z3928 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R u32 Z1611 32) u64 64),(R u46 Z2348 46)⟩,⟨⟨Z453,Z3433,Z453,Z453⟩,⟨(R u32 Z1181 32),Z4001,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1827,Z2586⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3635,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨Z1351,Z4073,Z1351,Z1351⟩,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨Z872,Z3827,Z872,Z872⟩,⟨(R Z1479 u125 125),Z4162,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2209,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2928 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3868,Z916,Z916⟩,Z1513,(R u48 Z2235 48)⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z3949,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1687,Z2421⟩,⟨⟨Z513,Z3508,Z513,Z513⟩,⟨Z1237,(R Z4022 u76 76),Z1237,Z1237⟩,Z1880,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z726 71),Z3710,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1383,Z4108,Z1383,Z1383⟩,(R u57 Z2074 57),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z964 52),Z3896,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u32 Z1539 32),(R u46 Z2278 46)⟩,⟨⟨Z368,Z3351,Z368,Z368⟩,⟨Z1105,Z3969,Z1105,Z1105⟩,Z1736,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z580,Z3563,Z580,Z580⟩,⟨Z1277,Z4041,Z1277,Z1277⟩,(R u6 Z1915 6),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1416,(R Z4126 u115 115),Z1416,Z1416⟩,Z2117,Z2804⟩⟩,⟨⟨⟨Z141,(R (R Z3206 u122 122) u125 125),Z141,Z141⟩,⟨(R Z1001 u116 116),Z3912,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1579,(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z3985,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3598,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z4059,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨(R u65 Z837 65),Z3794,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1456,Z4150,Z1456,Z1456⟩,Z2170,Z2829⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3254,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z3932,Z1037,Z1037⟩,(R u1 Z1644 1),(R u48 Z2384 48)⟩,⟨⟨(R Z468 u76 76),Z3439,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1196,Z4005,Z1196,Z1196⟩,Z1834,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3645,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1357,Z4078,Z1357,Z1357⟩,(R u48 Z2016 48),Z2756⟩,⟨⟨Z878,Z3832,Z878,Z878⟩,⟨(R u32 Z1483 32),Z4166,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2218,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2938 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3876,Z925,Z925⟩,Z1525,(R u48 Z2241 48)⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z3955,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2427⟩,⟨⟨(R Z522 u76 76),Z3519,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u121 Z1252 121),(R Z4027 u76 76),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1387 32),Z4112,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3088,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3900,Z978,Z978⟩,(R u32 Z1544 32),(R u46 Z2285 46)⟩,⟨⟨(R u1 Z377 1),Z3359,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z3973,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3569,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4045,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),Z2704⟩,⟨⟨(R u1 Z808 1),Z3763,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R (R Z1427 u76 76) u96 96),Z4130,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,(R u46 Z2130 46),Z2808⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3231,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1005,Z3918,Z1005,Z1005⟩,(R Z1584 u96 96),(R u46 Z2337 46)⟩,⟨⟨Z424,Z3417,Z424,Z424⟩,⟨(R u71 Z1155 71),Z3991,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u115 115),(R u52 Z2553 52)⟩,⟨⟨Z633,Z3616,Z633,Z633⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,(R u71 Z1988 71),Z2738⟩,⟨⟨Z850,Z3805,Z850,Z850⟩,⟨Z1462,(R Z4154 u115 115),Z1462,Z1462⟩,(R Z2193 u59 59),Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3259 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3936,Z1045,Z1045⟩,(R u1 Z1653 1),(R u48 Z2389 48)⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,⟨(R Z1214 u96 96),Z4009,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z1846 u116 116),(R u52 Z2598 52)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1371,Z4083,Z1371,Z1371⟩,Z2034,Z2760⟩,⟨⟨Z886,Z3839,Z886,Z886⟩,Z1487,Z2222,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z947 u115 115),Z3880,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1530 u96 96),Z2257⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3327,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3959,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R Z2432 u112 112)⟩,⟨⟨Z533,Z3531,Z533,Z533⟩,⟨(R u121 Z1260 121),(R Z4031 u76 76),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1895,(R u52 Z2659 52)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3724,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1391,(R Z4117 u115 115),Z1391,Z1391⟩,(R u121 Z2096 121),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3101 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z985,(R Z3904 u76 76),Z985,Z985⟩,Z1552,Z2315⟩,⟨⟨(R u1 Z386 1),Z3376,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z3977,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3575,Z610,Z610⟩,⟨Z1297,Z4049,Z1297,Z1297⟩,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3776,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1440,Z4135,Z1440,Z1440⟩,Z2147,Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3235 u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z3922,Z1017,Z1017⟩,(R u32 Z1601 32),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,⟨(R u32 Z1168 32),Z3995,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u52 Z1811 52),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1347 u59 59),Z4068,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨Z860,Z3817,Z860,Z860⟩,⟨Z1471,Z4158,Z1471,Z1471⟩,Z2200,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3291,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z3941,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2394⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨(R u57 Z1223 57),Z4013,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1851 u116 116),Z2606⟩,⟨⟨(R u7 Z700 7),Z3686,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R Z2059 u112 112),Z2767⟩,⟨⟨Z895,Z3858,Z895,Z895⟩,(R u32 Z1493 32),Z2226,(R Z2906 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2911 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3863,Z907,Z907⟩,Z1500,Z2232⟩,⟨⟨(R u71 Z301 71),(R (R Z3314 u96 96) u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z3946,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1682 65),Z2401⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u57 Z1232 57),(R Z4018 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,(R u52 Z2648 52)⟩,⟨⟨Z709,Z3701,Z709,Z709⟩,⟨(R u32 Z1380 32),Z4104,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2067 57),Z2779⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3038 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z3885,Z952,Z952⟩,(R u32 Z1536 32),(R (R Z2275 u76 76) u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3337,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z3966,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R u48 Z2442 48)⟩,⟨⟨Z551,Z3550,Z551,Z551⟩,⟨Z1272,Z4037,Z1272,Z1272⟩,Z1905,(R u52 Z2664 52)⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3749,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,⟨Z1403,Z4122,Z1403,Z1403⟩,(R u121 Z2106 121),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z3909,Z998,Z998⟩,Z1575,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z3982,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,(R u121 Z2522 121)⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,⟨Z1309,Z4056,Z1309,Z1309⟩,(R u7 Z1967 7),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z832 65),Z3787,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1453 u61 61),(R Z4147 u115 115),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2167 u122 122),Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z3929,Z1032,Z1032⟩,(R (R u32 Z1612 32) u64 64),(R u46 Z2354 46)⟩,⟨⟨Z454,Z3434,Z454,Z454⟩,⟨Z1186,Z4002,Z1186,Z1186⟩,Z1829,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3639,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z4074,Z1353,Z1353⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨Z873,Z3828,Z873,Z873⟩,⟨(R Z1480 u125 125),Z4163,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2214,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3873,Z919,Z919⟩,Z1514,(R u48 Z2236 48)⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z3950,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2422⟩,⟨⟨Z516,Z3510,Z516,Z516⟩,⟨(R u121 Z1246 121),(R Z4023 u76 76),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1881,(R u52 Z2652 52)⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1384,Z4109,Z1384,Z1384⟩,(R u57 Z2076 57),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z967 52),Z3897,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u32 Z1540 32),(R u46 Z2280 46)⟩,⟨⟨(R u1 Z370 1),Z3352,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z3970,Z1110,Z1110⟩,Z1741,Z2488⟩,⟨⟨Z590,Z3564,Z590,Z590⟩,⟨Z1286,(R Z4042 u115 115),Z1286,Z1286⟩,(R u46 (R u6 Z1920 6) 46),(R u52 Z2673 52)⟩,⟨⟨(R u1 Z802 1),Z3760,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4127,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,Z2121,Z2805⟩⟩,⟨⟨⟨Z161,(R (R (R Z3207 u110 110) u122 122) u125 125),Z161,Z161⟩,⟨(R Z1002 u116 116),Z3915,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1581 u96 96),(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R u65 Z412 65),Z3412,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z3986,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u115 115),(R Z2537 u115 115)⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z4060,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1977 7),Z2732⟩,⟨⟨Z840,Z3799,Z840,Z840⟩,⟨Z1457,Z4151,Z1457,Z1457⟩,Z2185,Z2834⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3255,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z3933,Z1039,Z1039⟩,(R u1 Z1647 1),(R u48 Z2385 48)⟩,⟨⟨(R Z469 u76 76),Z3441,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1202,Z4006,Z1202,Z1202⟩,Z1836,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z682 u110 110),Z3651,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1360,Z4079,Z1360,Z1360⟩,(R u48 Z2019 48),Z2757⟩,⟨⟨Z880,Z3833,Z880,Z880⟩,⟨(R u32 Z1484 32),Z4167,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2219,(R u52 Z2878 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2942 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3877,Z926,Z926⟩,Z1526,(R u48 Z2242 48)⟩,⟨⟨(R u71 Z313 71),Z3322,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z3956,Z1079,Z1079⟩,Z1715,(R Z2429 u112 112)⟩,⟨⟨(R Z524 u76 76),Z3521,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u121 Z1255 121),(R Z4028 u76 76),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1889,(R u52 Z2656 52)⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,⟨(R u32 Z1388 32),Z4113,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2083 57),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3901,Z979,Z979⟩,Z1547,Z2289⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z3974,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3570,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4046,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1941 70),Z2707⟩,⟨⟨(R u1 Z809 1),Z3764,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,(R u46 Z2135 46),Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1006,Z3919,Z1006,Z1006⟩,(R Z1585 u96 96),(R u46 Z2339 46)⟩,⟨⟨Z431,Z3418,Z431,Z431⟩,⟨(R u71 Z1156 71),Z3992,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R u52 Z2554 52)⟩,⟨⟨(R u6 Z635 6),Z3617,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1344 u59 59),Z4065,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),Z2739⟩,⟨⟨Z854,Z3806,Z854,Z854⟩,⟨Z1465,(R Z4155 u115 115),Z1465,Z1465⟩,(R Z2194 u59 59),Z2841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3260 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z3937,Z1048,Z1048⟩,(R u1 Z1656 1),(R u48 Z2390 48)⟩,⟨⟨Z477,Z3462,Z477,Z477⟩,⟨(R Z1215 u96 96),Z4010,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R Z1848 u116 116),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1372,(R Z4084 u115 115),Z1372,Z1372⟩,Z2038,Z2761⟩,⟨⟨Z889,Z3840,Z889,Z889⟩,Z1488,Z2223,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3026 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z948 u115 115),Z3881,(R Z948 u115 115),(R Z948 u115 115)⟩,(R Z1531 u96 96),Z2263⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3960,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R Z2433 u112 112)⟩,⟨⟨Z534,Z3545,Z534,Z534⟩,⟨(R u121 Z1261 121),Z4032,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),(R u52 Z2660 52)⟩,⟨⟨(R u32 Z751 32),Z3735,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R u32 Z1392 32),Z4118,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 Z2098 121),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3102 u116 116) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z3905,Z988,Z988⟩,Z1553,Z2317⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z3978,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1757,(R u57 Z2505 57)⟩,⟨⟨Z612,Z3577,Z612,Z612⟩,⟨Z1298,Z4051,Z1298,Z1298⟩,(R Z1952 u110 110),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3778,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1449,Z4136,Z1449,Z1449⟩,Z2152,Z2817⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3236 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z3925,Z1019,Z1019⟩,(R u32 Z1608 32),(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,⟨(R u32 Z1172 32),Z3996,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u52 Z1818 52),Z2573⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3629,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z863,Z3823,Z863,Z863⟩,⟨(R Z1476 u125 125),Z4159,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2201,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3292,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1055 u69 69),Z3942,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1675 65),Z2395⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨(R u57 Z1225 57),Z4014,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2607⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1376 32),Z4088,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R Z2061 u112 112),Z2768⟩,⟨⟨Z896,Z3859,Z896,Z896⟩,(R u32 Z1494 32),Z2227,(R Z2907 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2926 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z3864,Z911,Z911⟩,Z1506,Z2233⟩,⟨⟨(R u71 Z302 71),(R (R Z3315 u96 96) u112 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z3947,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2419⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨(R u57 Z1234 57),(R Z4020 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1381 32),Z4106,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2070 57),Z2780⟩⟩,⟨⟨⟨Z35,(R u121 Z3041 121),Z35,Z35⟩,⟨(R u52 Z958 52),Z3886,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u32 Z1537 32),Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3339,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),(R Z3967 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,(R u48 (R u46 Z2448 46) 48)⟩,⟨⟨Z552,Z3557,Z552,Z552⟩,⟨Z1274,Z4038,Z1274,Z1274⟩,(R u6 Z1912 6),(R u52 Z2665 52)⟩,⟨⟨Z792,Z3756,Z792,Z792⟩,⟨Z1405,Z4123,Z1405,Z1405⟩,(R u121 Z2107 121),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z999 u116 116),Z3910,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1576,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z3983,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,(R u121 Z2523 121)⟩,⟨⟨Z622,Z3593,Z622,Z622⟩,⟨Z1312,(R Z4057 u115 115),Z1312,Z1312⟩,(R u7 Z1968 7),Z2727⟩,⟨⟨(R u65 Z834 65),Z3789,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1454 u61 61),Z4148,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2168 u110 110) u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z3930,Z1034,Z1034⟩,(R (R u32 Z1613 32) u64 64),Z2382⟩,⟨⟨Z457,Z3436,Z457,Z457⟩,⟨Z1190,(R Z4003 u115 115),Z1190,Z1190⟩,Z1830,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4075,Z1354,Z1354⟩,Z2005,Z2754⟩,⟨⟨Z875,Z3829,Z875,Z875⟩,⟨Z1481,Z4164,Z1481,Z1481⟩,Z2215,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2936 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3874,Z921,Z921⟩,Z1516,Z2239⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3951,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2424⟩,⟨⟨Z519,Z3512,Z519,Z519⟩,⟨(R u121 Z1249 121),(R Z4025 u76 76),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,(R u52 Z2653 52)⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1385,Z4110,Z1385,Z1385⟩,(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3084,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z970 52),Z3898,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u32 Z1541 32),(R u46 Z2281 46)⟩,⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z3971,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1742,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3566,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4043,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u46 (R u6 Z1925 6) 46),Z2700⟩,⟨⟨(R u1 Z804 1),Z3761,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1424 u76 76) u96 96),Z4128,(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,(R u46 Z2122 46),Z2806⟩⟩,⟨⟨⟨Z164,(R (R (R Z3209 u110 110) u122 122) u125 125),Z164,Z164⟩,⟨(R Z1003 u116 116),Z3916,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1582 u96 96),(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨Z417,Z3413,Z417,Z417⟩,⟨(R u71 Z1152 71),Z3987,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1796 u115 115),Z2541⟩,⟨⟨(R Z630 u69 69),Z3614,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1320 u122 122),Z4061,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1978 7),Z2733⟩,⟨⟨Z845,Z3801,Z845,Z845⟩,⟨Z1459,Z4152,Z1459,Z1459⟩,Z2188,Z2835⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z3934,Z1041,Z1041⟩,(R u1 Z1649 1),(R u48 Z2387 48)⟩,⟨⟨(R Z471 u76 76),Z3443,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R Z1210 u96 96),Z4007,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1838,(R u52 Z2595 52)⟩,⟨⟨Z686,Z3654,Z686,Z686⟩,⟨Z1369,Z4080,Z1369,Z1369⟩,(R u48 Z2025 48),Z2758⟩,⟨⟨Z882,Z3835,Z882,Z882⟩,(R u32 Z1485 32),Z2220,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2943 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3878,Z929,Z929⟩,(R Z1528 u96 96),Z2251⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3323,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z3957,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,(R Z2430 u112 112)⟩,⟨⟨(R Z525 u76 76),Z3522,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u121 Z1257 121),(R Z4029 u76 76),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1890,(R u52 Z2657 52)⟩,⟨⟨(R u32 Z745 32),Z3721,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1389,Z4114,Z1389,Z1389⟩,Z2086,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3099 u116 116) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z3902,Z980,Z980⟩,Z1549,Z2294⟩,⟨⟨(R u1 Z382 1),Z3373,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z3975,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3572,Z607,Z607⟩,⟨(R Z1295 u58 58),Z4047,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2710⟩,⟨⟨(R u1 Z811 1),Z3773,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1433,Z4133,Z1433,Z1433⟩,(R Z2141 u58 58),Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1011,Z3920,Z1011,Z1011⟩,(R u32 Z1589 32),(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨Z433,Z3420,Z433,Z433⟩,⟨Z1158,Z3993,Z1158,Z1158⟩,(R u52 Z1802 52),(R u52 Z2557 52)⟩,⟨⟨(R u6 Z638 6),Z3618,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),Z4066,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨Z856,Z3810,Z856,Z856⟩,⟨Z1466,(R Z4156 u115 115),Z1466,Z1466⟩,(R Z2195 u59 59),Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3261 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3938,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,(R u48 Z2392 48)⟩,⟨⟨Z478,Z3465,Z478,Z478⟩,⟨Z1216,Z4011,Z1216,Z1216⟩,(R Z1849 u116 116),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1373,Z4085,Z1373,Z1373⟩,Z2043,Z2762⟩,⟨⟨Z892,Z3841,Z892,Z892⟩,Z1490,(R u48 Z2224 48),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3028 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z949 u115 115),Z3882,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1533 u96 96),(R (R Z2271 u76 76) u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3961,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,(R u48 (R u46 Z2436 46) 48)⟩,⟨⟨Z537,Z3546,Z537,Z537⟩,⟨Z1263,Z4033,Z1263,Z1263⟩,(R Z1901 u69 69),(R u52 Z2661 52)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3737,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u32 Z1393 32),Z4119,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 Z2100 121),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3104 u116 116) u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z3906,Z989,Z989⟩,Z1571,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),(R Z3979 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨Z613,Z3578,Z613,Z613⟩,⟨Z1301,Z4052,Z1301,Z1301⟩,Z1958,Z2723⟩,⟨⟨(R u65 Z826 65),Z3780,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1450 u61 61),Z4137,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2158,Z2818⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3237 u59 59) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z3926,Z1022,Z1022⟩,(R (R u32 Z1609 32) u64 64),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,⟨(R u32 Z1174 32),Z3997,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1821,Z2574⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1349,(R Z4071 u115 115),Z1349,Z1349⟩,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z866,Z3824,Z866,Z866⟩,⟨(R Z1477 u125 125),Z4160,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2202,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3295,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,(R Z3943 u76 76),Z1057,Z1057⟩,(R u65 Z1676 65),Z2396⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R u57 Z1226 57),(R Z4015 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,Z2610⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,Z4089,Z1377,Z1377⟩,(R Z2062 u112 112),Z2770⟩,⟨⟨Z898,Z3860,Z898,Z898⟩,(R u32 Z1496 32),(R u48 Z2228 48),(R Z2908 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2927 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z3866,Z913,Z913⟩,Z1512,(R u48 Z2234 48)⟩,⟨⟨(R u71 Z303 71),(R (R Z3316 u96 96) u112 112),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z3948,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),Z2420⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R u57 Z1235 57),(R Z4021 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R u52 Z2650 52)⟩,⟨⟨(R u71 Z723 71),Z3708,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1382 32),(R Z4107 u115 115),(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2072 57),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3050 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z3895,Z963,Z963⟩,(R u32 Z1538 32),(R u46 Z2277 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3341,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),(R Z3968 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z553,Z3559,Z553,Z553⟩,⟨Z1275,Z4039,Z1275,Z1275⟩,(R u46 (R u6 Z1914 6) 46),(R u52 Z2666 52)⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1410,Z4125,Z1410,Z1410⟩,(R u121 Z2109 121),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1000 u116 116),Z3911,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1578,(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u65 Z409 65),Z3388,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),Z3984,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,(R u121 Z2531 121)⟩,⟨⟨Z625,Z3596,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4058,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1973 7),Z2729⟩,⟨⟨(R u65 Z835 65),Z3792,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1455,Z4149,Z1455,Z1455⟩,(R (R Z2169 u110 110) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z3931,Z1035,Z1035⟩,Z1640,(R u48 Z2383 48)⟩,⟨⟨Z466,Z3437,Z466,Z466⟩,⟨Z1193,(R Z4004 u115 115),Z1193,Z1193⟩,Z1832,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1355,Z4076,Z1355,Z1355⟩,Z2011,Z2755⟩,⟨⟨Z876,Z3830,Z876,Z876⟩,⟨(R u32 Z1482 32),Z4165,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2217,(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2937 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3875,Z924,Z924⟩,Z1517,(R u48 Z2240 48)⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z3952,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,Z2425⟩,⟨⟨(R Z521 u76 76),Z3517,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u121 Z1251 121),(R (R Z4026 u76 76) u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,(R u52 Z2654 52)⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1386 32),Z4111,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3085,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z3899,Z972,Z972⟩,(R u32 Z1543 32),(R u46 Z2283 46)⟩,⟨⟨(R u1 Z376 1),Z3357,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z3972,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1743,(R u57 Z2493 57)⟩,⟨⟨Z599,Z3568,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4044,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),Z2703⟩,⟨⟨(R u1 Z806 1),Z3762,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1426 u76 76) u96 96),Z4129,(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R u46 Z2124 46),Z2807⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3211,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1004,Z3917,Z1004,Z1004⟩,(R Z1583 u96 96),(R u46 Z2335 46)⟩,⟨⟨Z421,Z3415,Z421,Z421⟩,⟨(R u71 Z1153 71),Z3988,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1797 u115 115),Z2548⟩,⟨⟨(R Z632 u69 69),Z3615,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1979,Z2736⟩,⟨⟨Z847,Z3803,Z847,Z847⟩,⟨Z1460,(R Z4153 u115 115),Z1460,Z1460⟩,(R Z2191 u59 59),Z2836⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3258 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z3935,Z1043,Z1043⟩,(R u1 Z1650 1),(R u48 Z2388 48)⟩,⟨⟨(R Z473 u76 76),Z3445,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1213 u96 96),Z4008,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1840,(R u52 Z2597 52)⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1370,Z4081,Z1370,Z1370⟩,(R u48 Z2028 48),Z2759⟩,⟨⟨Z884,Z3837,Z884,Z884⟩,Z1486,Z2221,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2944 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3879,Z935,Z935⟩,(R Z1529 u96 96),Z2252⟩,⟨⟨Z315,Z3325,Z315,Z315⟩,⟨(R u70 Z1089 70),Z3958,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,(R Z2431 u112 112)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨(R u121 Z1258 121),(R Z4030 u76 76),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1892,(R u52 Z2658 52)⟩,⟨⟨(R u48 Z746 48),Z3722,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1390,Z4116,Z1390,Z1390⟩,(R u121 Z2093 121),Z2790⟩⟩,⟨⟨⟨Z88,(R (R Z3100 u116 116) u122 122),Z88,Z88⟩,⟨Z982,(R Z3903 u76 76),Z982,Z982⟩,Z1550,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z3976,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3574,Z609,Z609⟩,⟨Z1296,Z4048,Z1296,Z1296⟩,(R u70 Z1947 70),Z2713⟩,⟨⟨Z814,Z3775,Z814,Z814⟩,⟨Z1436,(R Z4134 u115 115),Z1436,Z1436⟩,Z2145,Z2814⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z3921,Z1013,Z1013⟩,(R u32 Z1590 32),(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,⟨Z1163,Z3994,Z1163,Z1163⟩,(R u52 Z1805 52),Z2560⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3619,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨(R Z1346 u59 59),Z4067,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),Z2745⟩,⟨⟨Z858,Z3816,Z858,Z858⟩,⟨Z1468,(R Z4157 u115 115),Z1468,Z1468⟩,(R Z2196 u59 59),Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3263 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z3940,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2393⟩,⟨⟨Z480,Z3477,Z480,Z480⟩,⟨(R u57 Z1220 57),Z4012,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1850 u116 116),(R u52 Z2604 52)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1374,Z4086,Z1374,Z1374⟩,Z2049,Z2764⟩,⟨⟨Z894,Z3854,Z894,Z894⟩,(R u32 Z1492 32),Z2225,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3029 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z950 u115 115),Z3883,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1534,(R (R Z2272 u76 76) u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z3962,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z548,Z3547,Z548,Z548⟩,⟨Z1269,Z4034,Z1269,Z1269⟩,(R Z1902 u69 69),(R u52 Z2662 52)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3742,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u32 Z1394 32),Z4120,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 Z2102 121),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z991,Z3907,Z991,Z991⟩,Z1572,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),(R Z3980 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2511⟩,⟨⟨Z616,Z3579,Z616,Z616⟩,⟨Z1306,Z4053,Z1306,Z1306⟩,(R u7 Z1962 7),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3783,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1451 u61 61),Z4138,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u110 110) u122 122),Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3243,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),(R Z3927 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R u32 Z1610 32) u64 64),(R u46 Z2346 46)⟩,⟨⟨Z446,Z3432,Z446,Z446⟩,⟨(R u32 Z1178 32),Z3998,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1826,Z2577⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3633,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨Z1350,Z4072,Z1350,Z1350⟩,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨Z868,Z3825,Z868,Z868⟩,⟨(R Z1478 u125 125),Z4161,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2203,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3301,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),(R Z3944 u76 76),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨(R u57 Z1229 57),(R Z4016 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1864,Z2613⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,Z4102,Z1378,Z1378⟩,(R Z2063 u112 112),Z2771⟩,⟨⟨Z900,Z3861,Z900,Z900⟩,(R u32 Z1497 32),(R u48 Z2229 48),Z2909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465319 ok2465319)
