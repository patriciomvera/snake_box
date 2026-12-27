import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 126458199326806) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 15839568036)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 6376005711) (lf 1957999)) (node (node (lf 84628054252200188107194376) (lf 14227767303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825655833) (lf 53332287348821) (lf 1711434935858593852)) (node (node (lf 6509830169) (lf 102265856147496) (lf 6509830169) (lf 6509830169)) (lf 4228309039) (lf 12913288357932668928030) (lf 3408153))) (node (node (node (lf 172037) (lf 3539287) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 130857387475110)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 16040845519) (lf 16040911023)) (node (node (lf 2214830107) (lf 17046683655) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 66526963769417) (lf 140754603065534)) (node (node (lf 1351717) (lf 14631206964) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 140202699579551) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 972891882211819656) (lf 59930565173291)) (node (node (lf 46731190542357) (lf 14228168788) (lf 46731190542357) (lf 46731190542357)) (lf 33538661720085) (lf 1761427) (lf 17248919761)) (node (node (lf 12684861589) (lf 14362001425) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 14967070875) (lf 3293443)) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 123710025212121) (lf 3375413))) (node (node (node (lf 1679517) (lf 3391859) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 6241787981) (lf 1941613)) (node (node (lf 47832446984211) (lf 17046741118) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947558) (lf 119311307415701) (lf 141303956054201)) (node (node (lf 10805829787) (lf 11274616856) (lf 10805829787) (lf 10805829787)) (lf 499765) (lf 123709890928845) (lf 3293453)) (node (node (lf 127004935774371) (lf 125357748158536) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 6778806307) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 15034171488) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687948871) (lf 1892455)) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 7449731143) (lf 69826438324303)) (node (node (lf 87421711769747) (lf 1785863) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 53332287348809) (lf 69827243532351)) (node (node (lf 123156108116112) (lf 14631108648) (lf 123156108116112) (lf 123156108116112)) (lf 8523341855) (lf 140202833862875) (lf 3162395))) (node (node (node (lf 1220741) (lf 3162463) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 136354877866086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135164195684672269221896) (lf 8121016393)) (node (node (lf 3422740499) (lf 1089560) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 12396576851988690042896) (lf 131407411994831)) (node (node (lf 4093911069) (lf 11274616849) (lf 4093911069) (lf 4093911069)) (lf 136351858475176) (lf 136903762043093) (lf 17249067257)) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 3424553))) (node (node (node (lf 237585) (lf 3342697) (lf 237585) (lf 237585)) (lf 7315234859) (lf 1486230763086635074) (lf 109411845445267746617638954)) (node (node (lf 83418980732527781374738436) (lf 1785989) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 1744981) (lf 140753462198448)) (node (node (lf 1302559) (lf 15033171985) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 1810525) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 117660227125306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644359235) (lf 141302345474265) (lf 3522869))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 15906349229) (lf 7315628109) (lf 7315742765)) (node (node (lf 84023517546408279781031942) (lf 196615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091735) (lf 52232641372183) (lf 16711876792)) (node (node (lf 12819095707) (lf 13422362648) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 1008927827197264028) (lf 3244303)) (node (node (lf 100617059360931) (lf 139651399532616) (lf 100617059360931) (lf 100617059360931)) (lf 97926681079912863791333380) (lf 7181459523) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 16644784248) (lf 101716705222821) (lf 101716705222821)) (lf 127008023060679) (lf 61029808365607)) (node (node (lf 270353) (lf 3441023) (lf 270353) (lf 270353)) (lf 12819226791) (lf 14027448519) (lf 13503584176538450182190)) (node (node (lf 120409073885339) (lf 15301640199) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 48934106505241) (lf 1720444884831944766)) (node (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (lf 69823216672815) (lf 123710025162911) (lf 3522847))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013063) (lf 8120999977)) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 15101206729) (lf 140203773452495)) (node (node (lf 6241624093) (lf 12214255633) (lf 6241624093) (lf 6241624093)) (lf 94905178124558541550665770) (lf 123709622493385) (lf 141304291852512)) (node (node (lf 88253503491431971867082756) (lf 109963377180726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228325409) (lf 53332690018337) (lf 3244331))) (node (node (node (lf 9887797121271134814212) (lf 3195245) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 117110136348821) (lf 15301910628) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 1531274456747122708) (lf 140753327751344)) (node (node (lf 6375612447) (lf 15435874321) (lf 6375612447) (lf 6375612447)) (lf 499771) (lf 6510321741) (lf 3383707)) (node (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (lf 1614019) (lf 8302034753247350751392) (lf 3506487))) (node (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (lf 3288719399) (lf 14027432133) (lf 15906726117)) (node (node (lf 819742003734659206) (lf 12080021511) (lf 819742003734659206) (lf 819742003734659206)) (lf 101167352037526) (lf 12617996333166656798742) (lf 1007675)) (node (node (lf 14966841503) (lf 15033171992) (lf 14966841503) (lf 14966841503)) (lf 103916332548252) (lf 53332690001999) (lf 3178773)) (node (node (lf 6715398561535624495238) (lf 125358553464916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125908377182403) (lf 59930162520101) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 128657893703776) (lf 828759099802173576) (lf 828759099802173576)) (lf 7896134315035445444742) (lf 15973802150)) (node (node (lf 1319057) (lf 57349) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 14966972619) (lf 16040943823)) (node (node (lf 120409073868947) (lf 15704342535) (lf 120409073868947) (lf 120409073868947)) (lf 8120639529) (lf 53332287332377) (lf 141304358887615)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 122610245099679) (lf 3178789))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 119310502109321) (lf 1621361843262521384)) (node (node (lf 29138736029715) (lf 12483338298) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 1745091) (lf 16040960209)) (node (node (lf 14832345243) (lf 13422362641) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 1008925627905638600) (lf 3219847)) (node (node (lf 125905424130211) (lf 123157516910646) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969646010400) (lf 12986944728738600517664) (lf 3211569))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (lf 11611234469) (lf 1679437) (lf 130857723322538)) (node (node (lf 47830433718291) (lf 15704563818) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 14832836821) (lf 203417839222834)) (node (node (lf 4228112407) (lf 16643981329) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 12839366271999003951132) (lf 3178765)) (node (node (lf 88858040197222780681601030) (lf 116561655005256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 9445746396616225063072) (lf 3440955))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 15906611405) (lf 130307900350637)) (node (node (lf 31338296188951) (lf 12482723847) (lf 31338296188951) (lf 31338296188951)) (lf 3825655861) (lf 14967038103) (lf 7315628093)) (node (node (lf 53328528793625) (lf 16643981336) (lf 53328528793625) (lf 53328528793625)) (lf 4228341815) (lf 69825498701855) (lf 3211543)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 59930162274341) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 128657222615126) (lf 3288670247) (lf 3288670247)) (lf 47834058006599) (lf 15369535652)) (node (node (lf 1695879) (lf 3441021) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 7449747535) (lf 69826438324327)) (node (node (lf 1269787) (lf 14228185172) (lf 1269787) (lf 1269787)) (lf 8120639543) (lf 48934106603593) (lf 1711434935858593852)) (node (node (lf 87046200935750735069642768) (lf 109962437656616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228309023) (lf 12913288357382309134366) (lf 3424537))) (node (node (node (lf 303109) (lf 3178845) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 48933166964805) (lf 8121016421)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 1712209) (lf 17114718415)) (node (node (lf 1946378261) (lf 17046757502) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 53332287234073) (lf 140754602934462)) (node (node (lf 29139809902627) (lf 123157382692916) (lf 29139809902627) (lf 29139809902627)) (lf 860289795624386718) (lf 8265145767599913156766) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703019) (lf 972891882211803272) (lf 61030076801067)) (node (node (lf 46732801155093) (lf 14362001413) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 1794243) (lf 17248919729)) (node (node (lf 14832345237) (lf 14362484822) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 122610245001371) (lf 3326211)) (node (node (lf 125906229469349) (lf 139650191573046) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 141302345490653) (lf 3391797))) (node (node (node (lf 1679533) (lf 3424627) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 7315529805) (lf 7315742821)) (node (node (lf 47832447049751) (lf 1187847) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 990910679573102740) (lf 17181909208)) (node (node (lf 12819112095) (lf 12080021528) (lf 12819112095) (lf 12819112095)) (lf 499757) (lf 123709890928797) (lf 3326221)) (node (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 55531042054213) (lf 7181492323) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 15302606948) (lf 97318121824421) (lf 97318121824421)) (lf 98531217785703672605851654) (lf 6913024071)) (node (node (lf 927837191354318982) (lf 3359103) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 7449862223) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 1785991) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 66526963769431) (lf 69826438225983)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 69823216705591) (lf 123710025195679) (lf 3195163))) (node (node (node (lf 1351813) (lf 3277151) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 114912455614661) (lf 8121016361)) (node (node (lf 10134659219) (lf 11274616837) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 15101206735) (lf 131407411994799)) (node (node (lf 6241394717) (lf 11275477032) (lf 6241394717) (lf 6241394717)) (lf 136351858458792) (lf 123709622509769) (lf 141304358969569)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 1144019320927797406) (lf 1843297) (lf 3457321))) (node (node (node (lf 368657) (lf 3359083) (lf 368657) (lf 368657)) (lf 3288703013) (lf 1486246156383649867) (lf 109412288176133265261412394)) (node (node (lf 83418980840616371454885892) (lf 15033171973) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363464596172608667668) (lf 51133264076821) (lf 130857723101360)) (node (node (lf 2214846491) (lf 15033573472) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 53332555767885) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 14631256122) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11880144576919061954627) (lf 123709890961569) (lf 3359031))) (node (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 14027432139) (lf 7315693645)) (node (node (lf 100615985488019) (lf 1105944) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 1540282755513507910) (lf 140754200232120)) (node (node (lf 14966579355) (lf 14227767320) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 995415378645057692) (lf 3260687)) (node (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 7181459491) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 17047437438) (lf 101716705222793) (lf 101716705222793)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 401425) (lf 3473791) (lf 401425) (lf 401425)) (lf 16040452263) (lf 14966989007) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 15301927012) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 66526426882073) (lf 14093884496544365527102)) (node (node (lf 3422871587) (lf 136350717116456) (lf 3422871587) (lf 3422871587)) (lf 69823216672799) (lf 140202833862863) (lf 3178785))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 114912455614601) (lf 6778593321)) (node (node (lf 1237139) (lf 12214255621) (lf 1237139) (lf 1237139)) (lf 3691405347) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 10805813403) (lf 12215001142) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 3162371)) (node (node (lf 88255274378863047984037892) (lf 116560447045686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094107681) (lf 53332689952801) (lf 3260715))) (node (node (node (lf 1286289) (lf 3309933) (lf 1286289) (lf 1286289)) (lf 7315365933) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 954848892909928580) (lf 15435874309) (lf 954848892909928580) (lf 954848892909928580)) (lf 103366442524820) (lf 1531272257522401300) (lf 1007715)) (node (node (lf 2080595991) (lf 15436226662) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 6510321693) (lf 3178761)) (node (node (lf 56628540153895) (lf 128655343566906) (lf 56628540153895) (lf 56628540153895)) (lf 13624729795) (lf 9445746397716005191840) (lf 3522871))) (node (node (node (lf 647199) (lf 3473785) (lf 647199) (lf 647199)) (lf 4228259887) (lf 15906513101) (lf 15906726093)) (node (node (lf 963857191810515078) (lf 12080701492) (lf 963857191810515078) (lf 963857191810515078)) (lf 855785096552431766) (lf 14967054551) (lf 8523833451)) (node (node (lf 8191210140627843104918) (lf 15301640216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916332482716) (lf 69825498701911) (lf 3227925)) (node (node (lf 8486285992611741450374) (lf 126458065109076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840344261) (lf 55531981545509) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802157192) (lf 136354475212896) (lf 828759099802157192) (lf 828759099802157192)) (lf 8486430125394151096454) (lf 130857387475110)) (node (node (lf 1450129) (lf 1105925) (lf 1450129) (lf 1450129)) (lf 3288719401) (lf 16040714443) (lf 16040943791)) (node (node (lf 837756402579759250) (lf 15704580202) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639513) (lf 66526426865737) (lf 141304358756543)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 140202699612367) (lf 3195173))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 972891882211819716) (lf 1925227)) (node (node (lf 46730922074131) (lf 13422362629) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 1745043) (lf 16040960177)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 1117015867454570708) (lf 3227907)) (node (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969645944864) (lf 12986944728738600452128) (lf 3309873))) (node (node (node (lf 1417349) (lf 3309935) (lf 1417349) (lf 1417349)) (lf 12684992683) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 30238650343447) (lf 16643981317) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 14564368581) (lf 2039929)) (node (node (lf 6375596055) (lf 16644186232) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 123709890978005) (lf 3195149)) (node (node (lf 88859811084653856798556166) (lf 117661166649416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 6913040483) (lf 3522875))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 8707854109071898132676) (lf 15906676941)) (node (node (lf 84628054252200188107210772) (lf 12483354682) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813337) (lf 122609976533143) (lf 208915397443676)) (node (node (lf 6509830175) (lf 17046683672) (lf 6509830175) (lf 6509830175)) (lf 4228341807) (lf 69825364418639) (lf 3227927)) (node (node (lf 26940786663461) (lf 14631485526) (lf 26940786663461) (lf 26940786663461)) (lf 8412670170696942895236) (lf 13134568224772871192612) (lf 3424585))))) (node (node (node (node (node (lf 548883) (lf 3440975) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 136353804124246) (lf 26940786647049) (lf 26940786647049)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 6375989323) (lf 61030076833871)) (node (node (lf 1270031589472165906) (lf 14362001415) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 31339772715033) (lf 66526426882133) (lf 208914457788476)) (node (node (lf 88521290514576) (lf 116559507521576) (lf 88521290514576) (lf 88521290514576)) (lf 8523341879) (lf 123710025195735) (lf 3490073))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 139653278580836) (lf 58827831861283) (lf 58827831861283)) (lf 40136939708425) (lf 6913040457)) (node (node (lf 3422724115) (lf 1187973) (lf 3422724115) (lf 3422724115)) (lf 11879686313) (lf 53331750412361) (lf 17114718383)) (node (node (lf 6241361947) (lf 196625) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 66526963769369) (lf 1153061708313116862)) (node (node (lf 55528088969251) (lf 125356405981236) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196298414) (lf 9371954918371161129118) (lf 3309863))) (node (node (node (lf 756683911430455428) (lf 3457383) (lf 756683911430455428) (lf 756683911430455428)) (lf 3020251173) (lf 1663051) (lf 109412288176133265261609034)) (node (node (lf 46732801187861) (lf 14362386518) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782356) (lf 1794195) (lf 17248690353)) (node (node (lf 14832607389) (lf 1785873) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 14698504347) (lf 3350935)) (node (node (lf 125906229502117) (lf 109963645616186) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 123710025179345) (lf 3424565))) (node (node (node (lf 918828892453732484) (lf 3506547) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 6241755205) (lf 59930565189677)) (node (node (lf 84022336846697872777953286) (lf 1105937) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437233557518980268054) (lf 1761367) (lf 17181909176)) (node (node (lf 14966595743) (lf 12214255640) (lf 14966595743) (lf 14966595743)) (lf 499741) (lf 1008927827197329612) (lf 3162383)) (node (node (lf 127005338443943) (lf 128656283091016) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 6913024067) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 15436824678) (lf 101716168335525) (lf 101716168335525)) (lf 127007083520195) (lf 7449927751)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 100949364644900102929465414) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 53332287348761) (lf 1720444884832075870)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 123710025162959) (lf 3244315))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (lf 119310502125765) (lf 6912811049)) (node (node (lf 10403094675) (lf 11275378728) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 14027432137) (lf 140203773485263)) (node (node (lf 4093878293) (lf 12080021521) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 136904298930391) (lf 17249067233)) (node (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (lf 4228358201) (lf 53332690051161) (lf 3162411))) (node (node (node (lf 630801) (lf 3391851) (lf 630801) (lf 630801)) (lf 7315267629) (lf 120410282221763) (lf 109412288167125515646877738)) (node (node (lf 99516339626131) (lf 15033475168) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 51132995510293) (lf 1153052362329948336)) (node (node (lf 2214846487) (lf 15301640209) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 6510321749) (lf 3514795)) (node (node (lf 8412526040113757855876) (lf 123157785346106) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 123709622460577) (lf 3408183))) (node (node (node (lf 385031) (lf 3408249) (lf 385031) (lf 385031)) (lf 1433647) (lf 13758980293) (lf 7315693613)) (node (node (lf 118209782145171) (lf 11274616839) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 1540282755513507862) (lf 1040507)) (node (node (lf 12819095703) (lf 14362001432) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 1008927826794610844) (lf 3293455)) (node (node (lf 127005875298467) (lf 14631469140) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 1876069) (lf 3391811)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 125359358771296) (lf 792726454291169416) (lf 792726454291169416)) (lf 127008023044291) (lf 131407143297191)) (node (node (lf 663569) (lf 3506559) (lf 663569) (lf 663569)) (lf 16040583343) (lf 16040730831) (lf 16040943847)) (node (node (lf 120407194820755) (lf 15435874311) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 53332287332425) (lf 1720444884026638398)) (node (node (lf 3422904355) (lf 139649252048936) (lf 3422904355) (lf 3422904355)) (lf 105015911309487) (lf 140202833862815) (lf 3211553))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 119310502125705) (lf 8120770601)) (node (node (lf 1269907) (lf 12214902838) (lf 1269907) (lf 1269907)) (lf 3691405331) (lf 1761493) (lf 9372022478413690945710)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550600218) (lf 136903762026697) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 117659958689846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4094042145) (lf 53332555800609) (lf 3309867))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 90673421238059478307651620) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 954862087049461892) (lf 15436128358) (lf 954862087049461892) (lf 954862087049461892)) (lf 101167217803412) (lf 1531274456545656852) (lf 1007667)) (node (node (lf 4228112411) (lf 15704342545) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 6241820749) (lf 3211529)) (node (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 1630403) (lf 9445746397716005126304) (lf 3359035))) (node (node (node (lf 647215) (lf 3506553) (lf 647215) (lf 647215)) (lf 7449485359) (lf 14832738501) (lf 15906726061)) (node (node (lf 963870385950048390) (lf 12214255623) (lf 963870385950048390) (lf 963870385950048390)) (lf 104465886920854) (lf 14564384967) (lf 8523833403)) (node (node (lf 1318945) (lf 15435874328) (lf 1318945) (lf 1318945)) (lf 103915929829532) (lf 53332690001951) (lf 3277077)) (node (node (lf 8486322024707362447494) (lf 128657088397396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125908377215173) (lf 7315693605) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 15503769766)) (node (node (lf 1712273) (lf 1089543) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 14966972615) (lf 17114718439)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 48933972287513) (lf 140203773386943)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 936859236700815496) (lf 61030211084387)) (node (node (lf 46732801122323) (lf 13422862408) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1794263) (lf 17248936145)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 1117012018962530504) (lf 3260675)) (node (node (lf 125906229436579) (lf 126456051843126) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969377509408) (lf 12986944728738332016672) (lf 3162419))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (lf 15906218155) (lf 6241755211) (lf 129758144315562)) (node (node (lf 47830836387863) (lf 16644087928) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 14564368533) (lf 8120901689)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 123709890977997) (lf 3244301)) (node (node (lf 96218610196643) (lf 14631370824) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 7181475939) (lf 3350935))) (node (node (node (lf 1695889) (lf 3375485) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 1695823) (lf 15906676909)) (node (node (lf 84628054252196339615170568) (lf 13422362631) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136309) (lf 999917878962077846) (lf 208915397443644)) (node (node (lf 2214830105) (lf 98967321215016) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 69825364418591) (lf 3277079)) (node (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172895966150788) (lf 130307497435301) (lf 3162443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288670217) (lf 139652339056726) (lf 3288670217) (lf 3288670217)) (lf 56630687883331) (lf 129757741613220)) (node (node (lf 1695903) (lf 3506557) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 6375989319) (lf 61030076833839)) (node (node (lf 1270046982634954770) (lf 14362402902) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 66524279136297) (lf 48934106603545) (lf 2089087)) (node (node (lf 123156108132496) (lf 117659019165736) (lf 123156108132496) (lf 123156108132496)) (lf 8523341871) (lf 123710025195727) (lf 3522841))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 128658296356966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 48933703852103) (lf 6913040425)) (node (node (lf 1812127763) (lf 196613) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 2214830101) (lf 1187864) (lf 2214830101) (lf 2214830101)) (lf 101717040857256) (lf 66526426767385) (lf 140203706269886)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196298398) (lf 9371954918370892693662) (lf 3408169))) (node (node (node (lf 900799099506311300) (lf 3211625) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094009387) (lf 58829174300739) (lf 109412288176133265261609002)) (node (node (lf 83417800140907063963435012) (lf 1785861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363446580124630417428) (lf 981902380739608722) (lf 140753462198480)) (node (node (lf 8117414157133615939732) (lf 1786001) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 999920078253801626) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 116560715481146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 123709890961617) (lf 3506485))) (node (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (lf 15906218149) (lf 7315497029) (lf 7315742797)) (node (node (lf 84023517438318590189256710) (lf 1187975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579666835849238) (lf 52232775720983) (lf 140754200232120)) (node (node (lf 10671579287) (lf 12482723864) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 1008927827197329564) (lf 3211535)) (node (node (lf 127005875314855) (lf 136352864600136) (lf 127005875314855) (lf 127005875314855)) (lf 97926090784102505085681668) (lf 6913024035) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 15705260138) (lf 101716705222823) (lf 101716705222823)) (lf 127007486189767) (lf 7449927719)) (node (node (lf 139273) (lf 3408255) (lf 139273) (lf 139273)) (lf 16040452267) (lf 14027448523) (lf 69826438291503)) (node (node (lf 120407060603027) (lf 15033491552) (lf 120407060603027) (lf 120407060603027)) (lf 8120639541) (lf 66526426882121) (lf 1720444884832075838)) (node (node (lf 6644080675) (lf 126455112319016) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 140202833862871) (lf 3277083))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 110514274869385) (lf 8121000009)) (node (node (lf 1220755) (lf 12080021509) (lf 1220755) (lf 1220755)) (lf 3557187603) (lf 15101206733) (lf 140203773485231)) (node (node (lf 6241361941) (lf 12080783412) (lf 6241361941) (lf 6241361941)) (lf 94902964506261946789871642) (lf 136903762043081) (lf 17249018081)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 4228358177) (lf 53332690051105) (lf 3195179))) (node (node (node (lf 368669) (lf 3457387) (lf 368669) (lf 368669)) (lf 4094009381) (lf 129207314784459) (lf 109412288176132714901618730)) (node (node (lf 117110136283283) (lf 15301640197) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 1531274456747122756) (lf 140753461969072)) (node (node (lf 4228128799) (lf 15302008932) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 53332555767837) (lf 3547567)) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 9445746397716005191888) (lf 3424567))) (node (node (node (lf 647175) (lf 3424633) (lf 647175) (lf 647175)) (lf 3288719403) (lf 15906480331) (lf 13429720636300764741676)) (node (node (lf 118209782210711) (lf 11275395112) (lf 118209782210711) (lf 118209782210711)) (lf 104465954168982) (lf 1540279456911376406) (lf 1007723)) (node (node (lf 14966579351) (lf 1785880) (lf 14966579351) (lf 14966579351)) (lf 103916332548268) (lf 1826911) (lf 3326223)) (node (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (lf 125907840311491) (lf 59930162520133) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 126458870415456) (lf 828755251310133384) (lf 828755251310133384)) (lf 127008023109831) (lf 15973802182)) (node (node (lf 1187977) (lf 3539327) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 13893198023) (lf 17114718443)) (node (node (lf 120409073901723) (lf 15436144742) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 66526963769429) (lf 141304358887647)) (node (node (lf 6644129827) (lf 100067638165556) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 140202699612375) (lf 3277089))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 119311039013061) (lf 1621351947657871400)) (node (node (lf 1220629) (lf 12482723845) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 1794261) (lf 17248936173)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 94905178115550791936065562) (lf 136904298930377) (lf 3195139)) (node (node (lf 99517145063587) (lf 14631223350) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969646010416) (lf 12986944728738600517712) (lf 3457325))) (node (node (node (lf 1679505) (lf 3211631) (lf 1679505) (lf 1679505)) (lf 11879686315) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 1237015) (lf 15704342533) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 12544200349672429617172) (lf 811059)) (node (node (lf 6375596059) (lf 15704662122) (lf 6375596059) (lf 6375596059)) (lf 4094124085) (lf 6241820701) (lf 3227913)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 1663171) (lf 9445746397715736690848) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 15906480325) (lf 130307900350669)) (node (node (lf 18143619768341) (lf 12214919222) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 122610110881943) (lf 8255266875)) (node (node (lf 2214846489) (lf 15704342552) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 69825498701903) (lf 3162391)) (node (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377247941) (lf 6778560549) (lf 3162439)))) (node (node (node (node (lf 73733) (lf 3490135) (lf 73733) (lf 73733)) (node (lf 58827026571307) (lf 126459138850916) (lf 58827026571307) (lf 58827026571307)) (lf 1646665) (lf 130857387475110)) (node (node (lf 1204243) (lf 1106053) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 16040714439) (lf 16040911055)) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 66526426865689) (lf 140754603065566)) (node (node (lf 93469629776035) (lf 117659824472116) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833775) (lf 140202699579599) (lf 3309861))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 972888033719779464) (lf 61030211084331)) (node (node (lf 29139004497941) (lf 14227767301) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 1761475) (lf 17248936113)) (node (node (lf 14832378013) (lf 14228267092) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 122610379350171) (lf 3285391)) (node (node (lf 99517413531813) (lf 128655075131446) (lf 99517413531813) (lf 99517413531813)) (lf 1441184869865881632) (lf 12986944727638820388896) (lf 3277107))) (node (node (node (lf 1417373) (lf 3359091) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 5436448837) (lf 130857655943338)) (node (node (lf 47832447000599) (lf 17046683653) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 14295802005) (lf 206716306915384)) (node (node (lf 86441664369572614550798358) (lf 17046839422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 123709890977949) (lf 3260685)) (node (node (lf 100616656707747) (lf 123158724870216) (lf 100616656707747) (lf 100616656707747)) (lf 55531042021443) (lf 6778806339) (lf 3375425))) (node (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 5436465223) (lf 1067481769849749676)) (node (node (lf 84628054252200188107210760) (lf 13422878792) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655849) (lf 1777753) (lf 208915397312572)) (node (node (lf 6509830173) (lf 100066832859176) (lf 6509830173) (lf 6509830173)) (lf 8523341883) (lf 12913153249393488019486) (lf 3375385)) (node (node (lf 2751782949) (lf 125358687682646) (lf 2751782949) (lf 2751782949)) (lf 1630279) (lf 15839568068) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b41fe436f86e2017c1b74b8783320bac16a4b3b895e2cea5c2c1e704312e0e23984710bfd2e0625e84b50ad52dfe35081eb0c312d6e20b8b5a96fb11d41fc4b7b96f6277c29689da96f714bc29b89fc96f311d41fe4b778d421b3a5bac69d12a52dce02a8057013a19fc3684b71805600b445e86330c0623425b7c311008204025b6cb6b13c618cc4c74b6b8c4a189c4c14b69881e185a5b3c30f0dbd2d962828aec96c71b445b0c2890d8d2d7e4368a3c96bb103c5adc69f0c2d2d6633085fe96af0ffc3104b558d3a18625a9c38b165d2d4646b8663119d2d36563886c966b0e143874b21839e0bc258cc751102e13aa580c6fb15e32afc43e4aef8d2e2a1a572c57315c70e143884ad38ae62cbc55ecaa509d52abe438881a9553223440b40f981f2236c18d8aaf01f2236c36f886d0e8e203c5a848ab804600841548ad29057070c414c6710c01120e24084828f8721e4414476f804a0084571474d905e1d1603b87450edd1cfe3b5873f105615fa07ccaaf01ae2c0406f88b301f222ac59a88b3155222bc45586d50046008400f82c70dc61f0c3e387470e9a1e04409810115da22fc2998ae495532bac455c6d50046008400f8af1115e0c3416387c30e8e1e040808181157903e606b8b0101be22cc5908aaf01f222ac59a48bb86ae0cca455c8ab061a22ba455cb4d15ce2a7c17b83171156079c4698aef06ee228444d801d16a622dc1a88b19117e14d402388bb16aa1d444458b2f15512d563ef83bb0532189410d81c3119d2d4e1bb839911be2cbc4458751101a2d4657688bf096e231a590cb0101be22cc06b8aaf16a21b8c0118021164206044658533117e2bac4578aed1687204c3a687c716852c865758b2096a32bbc4598b510dc2060400f802102021e0c3a487e30efe1d4444582ef06ee0ee459788df07320d4445b4b51830222cc5968b21915e0d845904abd957a232a5a7c80f110220ca5a6c2f70dd12c0658088c2965b0c843744aaf965a2aba5a5c11906912d2633d806495ff1c3434086ce955f2abc46d8aff11852d1e33886ca968b1a3438647a990e21ea25a1c36105952d0619186e8955f2c0c461872f155d2cfe27f8ac495e32bc45734b3d87ea17fa59dc67b0da12ce652387c49633153458c8aec966f291c4084b3585ee1b92599c1e70c312cc61cc8342965f15cc3884b2d89fe144c28688db1536232a595c59f16531ac438f4b278822185a592c1e7159d2c8e55f88309643008c010801f02020b2c5898780963f0a440454b1d902216fc58dc74910692c6640986ff0e9a221a534ca6911152c5e58987e0962b15dc2de848389061c32589c8810f8520f6440883c962321d43c2c8390f092c3e20884fc961b0d2c1a14b0b8d06184a557c8cb0a322aba584c7cb111a1f7a583c74910dd1e2643c8788960b21bc43887e2960713fc3714b01897a231a57fc51f155d2bf60b883aa95f71c44245870e8f1721ec3c54af98a6a1ba257bc5730dbe2bd6560871095e713ac244870c95e31bc437688b70732237a577c72f11952bb6012802109a52bae19086e495d3070c3004ae786420bba3d5c3510dfd1d2e3a587aa95cb06044654ae38a9a135a570c69d0e412b7e4368add910221fa56dc5290dd12b6629786e295af1cac3714ad595a20b0a3e4c74f0f912b4e1638ad18f861d1c43686de959f0c7c1784acd8e9a204a565c813159320e43e34ac79102203a562c3250dd12b0e3878ac190d62afe446888a957b1cac37688de957714cc3714ab991161d4455bc86b0dbd1e8e43487a2956b0cc43eac7510fa92ace1558ab1804600841634aaf896a22fa556c3f508852a9e03b8aa70ecd2aae29a86e295531ca446f4aa78e721e2c0824aa5903621c44484aa3881213aa550c69d0d9d2a0e54187c2953f0c841784a9d8a5a2a6e39786e29533104430e47b38f1e21643d94a9785560d5c1614a9584de089a549c6030c0211dc33e80649523180c300847707f12a2624f8a88951f08e432f4a8d8d2a197a545c5dd0cc61912425c87d111a212a544c29501152a1e394871e94cb29943778a18950b1a8c38f4a83910221b2540c0e301c22a02422c85d10892a060ea81d7149b29340034a7f816e134253ec3d90bfd29ee1ce85a10e4d29965328239121e23345338a0894f3037c1714a7794d2205a53ac7470f860b12539c737000d29a63a8880c94b7001c0d78a5a94cf1314261801a94cb243c4a586ed143a29a4532865f14ce2824228808b14df0e6c1a44a698dda2874533839d0691299e4a5890f119a29a409b8a09022e299c536c6590cbe09a4237806494d329a45364a678dda299a536c8cd121e252c1a0816914da196432f846f14de006c504811108a20194045826714e30a440cf4a6f88a62822536c1691296243c14a808b0d5a1bb450e4a6b839e06840cf4a6982322822533ca1d14cb1abc356808a94c71d9c530c0510e721d6a52fc733000d29760038a5b80a21ccc43c875894b321ac52bc88d0f9529563b28879100d294e1c5870e94a30d8437e4a4f87c6277a526c0770e6e21ec3b34a4b8ece01da524c6fb148f1d244414a458822290e0f0861c9483104451fc1e70c3928f618186de9477070c3014a39863225fa51bc303061e265a51ac9ff0a162852519ca33146a27ac28589ee946b145c28289fc946727dc50285011435) (ReplayFast.packedGroup 6 0x18b44958323064a24cc49782a914f12f4639486e297971bbc33186fa968f1bb45e84a678dda1bea407c5490d99091e62284d90ad6027404c805300ae152449f856d0e5e175c27f8537124e24ec4a984050c4a253c04e809b0da21b3c33086710d02255c2f186e5048e220440c84ef01be18b449983231255091e377880f10fe213443084cf09a21c0c32386d907c20f6c0ca82471769136626c8bca91171a5430b4811813a026c34a8b4689b313644a38c450ad6027404b88a500ae15242ad893f1116257c3768c2d127614dc2208443081a0f641fe8a67110621c440884cf0a0e249a616cc4509b2251c27288e700fa107c34a8c2c94cf229447386fb171a19844978a670c01314659b84ce988321c44084c2d8c2e130c20c488b8e561a9c38f44d989b217264a3805300ae1b8c3978c2c89b3014c02b888b0b9213642b6483f90e220fa445c6e512ae1bbc27f8947013a026c2a48bbb0d9e1a0434e895f18a2252c2ad893f124e1bec441887d10e22234408888b09a21c3c061892f06423102628cc450a9215cc6114a67837a299a3c1c8710f05313e19386e8989b12f44a147fb90e21fea622cc451285312e2e08926989318bc4a74c4791062f5417147d38fd61f4a622c4bd128d310e379870e98830e144994c3f87c6135a61ec69d0e3d0fae04e809711ce01f4220844307d6107261dc09d0136198433186cb0d2a255a5a6c1e10c312ab604e809715592b265a684ce9027204c56482c498730dfc3874c37957a1c3261ac0df06022fc41c28c0505c5131e00a8019098d2a061718a8105c11da63b4807698672c8c2dc4c31863a2e644954c2f907220da616c4b70ad930ae34b87269097212c3234c1b85a60b5c0e1832887e30fc42ff4c098e5a2f2a5ffc6610d952f2e02980570ada15a625b8568974714344934b7397960b8a3d5c6610c011d1e28989268b871bc41ab86fe8ad72e8c2b785490ad6170c394894b1836256a366c6f10f5515ae5d1856b0a921b34499874712b6027404d86e30dca1b3c29a83230d3a24ec495862d12a51d1e04e809b18561a7434b895312ae1bbc3688b730cc21bec43f874710da2ffc314893a97ff027404b83f5088613fc5ff86de8d9b15242b586cd12862e8c2b7809d013630b44ad86cf0d2e255c3778303013a026c04b86d116e6198437d887f0e8e21b436f84ff0a1e3022616cc2b0d3a254c37184ff0a6a14cc493893b1296037c0c084050b7213c455488309857027404d86ce97471b342b5807d00f2169c2ad85a88d9b1b345d1895f0ade1524611c6ed013a026c6154c09955a24ea3a8c5290dc51b363668ba30ade152403e80790b86169429f893312be1bb403d807907562b8c445875110fa1bfc1a5835118111b36611895b17fe1b32612caf10dfd1b363668ba31846256c4af86ed0ade152404e809b0dbe3094615c6d10d9e19843408c298df6309e578870c984b308c4ad85c31296149449346cd9746308c4af86ed0ade152404e809b10d621b43a88747111621fc38686fb0d02198436685c30e61308e2b585290dd215ac2948ba312be1bb42b7854900fa01e402a805306420dd449783610dfe21f43a8888b0e220ddc1bf89370dc61cbc2d2853f068530862dc8c1f8dfe307656e883298372c6c4934c1985520b0a1d7c3af0b712c6e2928b1a982f070c10d4c15813a025c609c4110a5e1102608c52f0dd1303e28c8bf6981b085449381a11817030c1634c07870a2b8c1708bfb91222f5643887ce908721c442145c18a3e2f522b5c5c100ae014c2b685850ad5170649f856f0a9201f403c8943180e257c2d385a90b8214fc5fd895b0dda14145ff86df10d621b43a88747111621fc38886ff06ee0dfc1a58c09868624da603c05700a615b42c4856a980b207c41c87d09807206444088609803203c3a388330b7129de20283e309d629dc2674bff8636249a58dc31b03021b7c2dc8b1b10dd2ff61a586fe97f72fec2e186e297f7015c029856c97f3037c0c084ed102e1d4441885b897ef06042dc4bf5955221aa5f9c5ff129d2fc606f84ec97df1d4440b84ec97c32f841624bed87c6133a5f5c37715ce24ca5f4c6810d952f9e2c485d497cb026c04b8be386462e125f0caa90f812f7e19286e497bb05e42de4b998136025c17b830917312f6e311895297b307b43104bd783da18725eac31b0dbd2b4656882ca97a7225c3f4c3b90e9f1d3c3f44bd18ae61c325e7c1a105a92f3604d8b729797037c4934bc985620b8a523ca47107d2f1e19082d0978b026c04b832304352f0e06f8bc186f20b8a5dfc63312752ef63e5888d0efd2eee04e809b177319843684bb78dde198c37e4bb591c6228404680bb01822972212c4ef084a03f2539c17d017e03ea39bc87b0e6d1ce639c83df14e5298e531807697670ffc2774bb1813a026c02b80550d3a19fc3654baf85520b8a5d6c6ef0cc6294259ac6f30d062cd25d5c17b07060ef25d4c32504352e9e06184d2974b0c3c54b4ba38b2e251a3acc75900a12e8604e809b0da12e7e2fb84d297370d841878b9a973b20642774b9b971e1bfa5ccc21903ce24ca5cbc0c309a12e5618a86de94bf257c2c489468e6b1cd452f4b93880a13aa5c8c875159a13425c7c8830e931d2443786de971b0d8437f4b8b81860b125c4c0770d261db4416885a8ffb21e43fe4371879e)) (q (ReplayFast.packedGroup 6 0x226e155830b035a0b0a446c65704ba197a440c181062e0efa43dc259038d21e62818a768037231400d4871918221c2434c8b510d1219e466886690cb2374432486391c2218a430c8d910c1217e45e885e90bb22c442e485991522162428c8d510a120e64688838905b22b441648259172209240fc8c9103d022e452808a900b229440247ff91461ffa01cc027007100be44e802e8fbb00743ee4045804e0112023c027008d010e04780310085022e44f808a8027004c04540118022022a007c00f0115006e483801a90e3240c00d486991ee006a433c90f0035219648f801a90c7248c00d48619236006a42fc8ff00352176479801a90b323ac00d4851922e006a41cc913003520b6477801a904b23ec00d481f9216006a402c8e700351ffe472801a8103020400d407f80fe006a01fc03f003500f601e801a807300e400d402f805e006a3eec89b0035020e041801a807700ec00d40518fba0142003c7dd000d01de41680768e8320b43a0475f90b21d7a3a1c8590e851cf642c873c8e7721a439d479d90d21e723bdc8690ef51dce43487728eaf21a43ab47ed90f621423f5c87b10491f6e43d87fe8f5f21ec3d7479b90f61e6a3b1c8790ec51eb643c87ac8f4321e43d0477790f21dda3b6c8710ed91f5e4408860879722041e547bf91021f5a3b5c88d0ed5057e3f5815e8f7b1fac3ed47878fd61e1a3dbc839103d095642e82548db3219c36c479190ca1b623b6c8630db11dae42f86d8891b201424643cb8fda0f2a15dc7bf05751d8e3de82ba84ab1edc12a415f8f22057a03bc76d00ed1d7e3b5807680a31d8c028475d8eba01423a1c75f00a1001e3a180068e831d04003473d8e7a001a39dc73b000d1f2e18487ca98eb00fc63a473380461cca1f5c53507d529ce1868a7296a71bd45a94b0b8bc62c2a639c03f18e522ae17e88aa96cf142c5b340e78066039a14fc093053d060e04881828193008406440cb8042032a529c6f514a506d601181b48363008c0d841b3804606ca074c03301d1039601980e483b700d40ed41d9806a0762205c03708150fa601283e887cf00941f344a9812a12a2021c01f0085031e01080c699b31bb45284c698dda1c3a545c6ef15152df604e8c6896f300b45be4a95805a2de220ec03f0839106601f8418883700fc20d43fb805a0fea259c09d0965035601480d481a700a406942a781360a9a0c2c0990309061e04c8186808b00e4022418981320622023c039008d2a261218a94949300fc54440f1807603c2079c03b01e503d601d80f483eb00f40fa41f1807a07c21fcc02d07f1073601581cc83ef00f40fb41f3807a07ca1fec02d07f9072e01581ca839300ac0e441c78056071a40bc46d14910dc601683708f97144c06f86df10d622343e5881717670b9c0e78bb30c3d1cce2ed85e50bce001c0d9873310f21e6266bc181061a0ee266ac1450ada334e031837499a3114432b4ccf8d9212543684ccd8c5e2762665c3cd0c39332659185bc909f21744274cc199821b7a663c46f0a8d33162d6870c99672ae45a3484d85861f1643887c48ecf2204426475b8dda32d434480770ece21ec3ad8cb30cd2199c0284cc387e6181a660c87f10d932fe20a8538997b05ac1a14cbb8ce619d40324cb9825e1bfa3b2c76500ed32de2c78722996b154c1b486fe99671bf437d836906ce15440284cb1850209fc1704caf872632b62bc8710995702fc1b482c4995304bc162473f8e7e01da3b0c051105a1d82239c6c908e61b3a653c2990435329656e881899471bb437e47378e6e001a3f9c8690fe53286139827105c11fc6404887b0fe1327e1ff84f0993b06741a04c9b87fe185a64cc0df12d521fe440887f0df9325e30e81cf05c93256341870c992712a452aca5500ed324611c8340991f0fb42ff4c8d8efe03fa588cb1101fd322e4f5851312d5322631489d8990f12c43674bef97de21aa642c3f30bfd29b61a48341026e29b25a4c67d16911fde43c87f69907079c1764c8183da0bd21d3c40f0c390e961d38085074931fe44188350aa61bfc09485b898fb0e4c63dc57d0e2131e606f851109dd31de07e80fb0302262c02089de98eb1064248849f0d9531ce1cb8a8898e30a3c11e4ad58daa2b521d4c171075131be28084ce98db0b54168814101a531ae1a889d295232a44016860298d311cc2594c6785fe31961588c6386f20b82430c8610db1108e21184210b6d31860dc860098bf2db450f89e10c5a263258fc03d163d3176352839b0e41316e15186a50d9d3166485808a98af0e843914c5585560aa44d74c53874216843914c2d923e022a611c62513b5302631289d89807151c1eb845697d7176c2ee8a268ecb21e43b24b998c4a2832524c3cf08ad21be508853513b920de36c8c0309d5206e4a9881b12be027404d869d18121b3a40dc953048e256c4a78c45128e1524376881b1296156c49f85050c6224ac61d86fb110621c443786df1732249a40dc247188a15242d585730e0e1cc461147cf80ee03943b588590ef9172615582c289b30e6417a4247928e091c2ad894b188a13644a9856b0a92172427f8535124e24ec20287cf12be1bb42b981810b7220d4419883710e2220441c881b10fe22542788b8d165e2b8c06b8beb125d1f3e04e809b0e522a1c39186970dca1b441bb89570cc21bbc52482f70f9e) (q (ReplayFast.packedGroup 6 0x36cc3c6464395ba1f3213dc3570dea0aac692837f0c862ce42a685c310fa1f5455f83330e222bec387815704f52ce64b5864386ae0aac59c83110dea369c6d5427b91d22494155887d0faa0cc413d80770ebe1ed43c78642967315346fe8b390b85369e1888dd50dea0aac6d488bf1202369a6fec311171537ee59c82c49bab24f42a680c30a323752692cd251bf312d425b8cfc9a4b132437a8d249bef170c60e85b69beb25846b7c30d1add37ce24b84569be30fd46f7c6710bfd37b63b980c89bd715346b18adf0b8537a643d865c9bcf28b42ee8a229bcb0dfc6f1c34d19ad37860e78b569bbf105430b4ddd83de18626edc75f0f2d37662de84610b7132a665486de86ab0aac1aa4d5185560b141998331017a055c6a84ca990ea30bc688435586aa32a26ebc46914c135be1558d6e9bab0254048808f0b7e04043c188349ba7087432c4a778dea29da6e8c3590dfa09241984d238562348a6e7c37f1b990cd6198833505720412235c46b096537361a88dcb83020ee26e4c92f001e004c008885c9b8f15343664dc59ac6370e4368dc195ba1b326dfcadd0b8536f62a689ec9b770fd43014db9896a27ea6dbc52512dd054e25b89f8814f054c0538104956b05742b88a4a954f2524465890d05560d5c55a888310fa1f143ea8abf058a0ccc387871115f6048c05187bd02ae2a9a55ac2ab06ae170c37e8469156a36d4092812f06660b143e287d89b6b15643a188269b670c344b04db1802220b26d7c01110c936b62928b94915722ac4594dab8f1a1c426d4ccb5167232aa6d3c5770af20aac1ab8da7110621f43e287d5157e0b1419983310e1e02e46a84da78aee15e415583570b861bf42a88ab514c21d8452588531b4e1c3c448888f0f8a1efc6c783329b4f0aac1ab868b04f60cc433787d90f8a232255ac2ab1569369668980c89b47221c61785b89a73154469c4a47948e1bf26d0c0a109d9367e3418a289b3b12942de4d9b8c8208a26ccc021003e03e407e4d978dbe14944924d958c6a24e21a9c5c906a6364e0d18a5c9b23029c2764d8f85560d4c162874301461e3c0824d8d829e16e23dec2ab06ae09ec19887d90f7a1f1444485c911921bf40d087ab1429190e155888310fa1f143b687d506660cc40cb86430452013c0d48105017a0b226c5c2ab06ae1d7c3b2878f1b16170c37e85550aae1d6455ac35304922ad43e04d8b8556220c43e87c50faa0ccc1558d5b058a02f40824d89818a13426c3c0bd09a12bce2bd8af2891312242754d858af62af45a24d658aee35926bfc7651afe292a6c1c5dd1351360606081009aff1d641ee87369afb15cc2764d7b8d0628626bcc30b069a0dfc37a82ab0f821f1c58987d5157e2b343f0833306621c3c38883b9076e055c13d848b02420a743b287450f261d6441781830afe030c28384d108ca134a6bbc3d90c0535d630b8415152135ce3b28a4b0ed21cec3ac8d4d07b935c60ce823a9adf0d3458b4d6d86f2270a6b5c81309a135a631a89e89acf02f45c843dd87ba133a6b2c4830b6d358e28b86de9ac31a0436447b3820a1ecc1144d5f8bd21db258bc0c319ae2c5c1624d5d869a05ec1dc4d5b85560d546acc0c50589355e009800f0079355642d86929a6b180c2ff81991a69354e05181048f1b225c3a7888f0f7e22443e282ab06fe0d343c64d5184f62a9a692c2ab06fe0d341858d250e212e465c886de9a9f0f642694d4d8a9e152c5304d4b86260d4e15583529a9318cc4ee4d478a322e5a6a2c0c312c1350e4a8891514c5350631a89e09a7f18ac5064d3d8c6a277269dc62b142d341668286de9a73129c2db4d378c0617fc69ac267038d34ce5c184b286a70d4c698c1a90585343e2808891112a31045578d0f0ed92c6658c886a9a5f07c400c8199152134b669689ef0a06277a696c5010a122762695cb2f19ae34a63a788969a4f0ac417f82e09a4b224444788970f8a1efc3a7878d858a0ccc66b83b90242028c0a5810501921dcc3c64d2387160b8a690c5e30d061f5c447870c9a3f1dc40644d1d893e106268dcc9b09d534661c7838d14c5345e39e87749a2b0ac4685425583560d3c14e822104a9344e3b9875c9a23025404885bc98b3251c62c4d0f985e13ac1e485b68fdf0fa400387f487930f2423f84d1099e02f4210845f0fdd1fde15587d68ccb1cec3c642558cca09523f7c3e90fde1fdc39a85e70815343648b8d0b8fae223a684c54b1a0f0f942674d058632340e187897c91370d3444d4d018dea272a67fc6f5123533f65098a0919f715cc4fd4cf985620b8267bc493093a110267ac37919e70d441db4cf1847229b2677c0df09e10c1e51c8309060e2582676c9bf0cc626ea675c16b023933a65128ce78c622652672c28f0526067a671c1eb0c41338611c8cbb0cb1337e65d865699bb1bc437789d299b71bbc507491b923629de1bf8710924728bc3318a24923f0d445db491b95c626ba48bc38b0e21244e04285a6921f00ac01482d492171bc437689d6920f05bc07948e791d6239a481c90312fe0c044b04903862e0bfc4b248ff8a1a16e247dc96f01be26da475c8eb13fa144c4b848f781da0bba479c6f1139523be12b865891d7142c292896c914b005445248e794362814286897891cb00fc01e862090f7066c43d48c9835a2a5a452c0cf113f0b5416982650391) (ReplayFast.packedGroup 6 0x204c4588029001a002c004802b1dba3b7e46e8a9b05ae23341a58dcb10b13b7636d88b505c2073c40988b10052009c01582d505ae0d2c1db8299042a0ca2698c35d1a613b6e1ae82c30497092c1db4ed983ca187a76bc54d0b853b563ce81b29da712d44384ed18a361b7a767c2950755204e40988a899d722d402c800d001600241bb83790e461c8441285930b2a16246754a6f846e29ba766c361070a0aa417c8891112e3b2e3e28bd50e9e0b0c17081fb1b270d841db41a98352364a6acc35f1ab12c1636f8b0507713b262bd840309d53a961ef873a9d133a2438848138012002c00688b505f20aa44098865162e2304541c36115052c5e006800b00123a9245ecadf1479204e45a82a905f2003400580091026233458b8ec3070a21c445e88e09d870d84061854d0a3235aa45ec8b5162e0e0c1c08009001600341b08813119a060417c805d096a13fc29a88c5117a3b0c41a88831d5e2e342dc86ef0ade3b1e57788609d8b15c46ce4ec381be0aa4451889d003a1f145ea8aaf1c3e0b0c1728401031a1cdc55a8a4b080633ba58bc009001600341b08813119a060445a82a905f22c5c1dc88710fc612d45ea8a79118933ae675808b1d830a3c1a444258a0e1092409c8b51d82231406f82a905f20d8440984ff0a6614dc46088bd084b030c72482c50f821f1c55487850849204e004800b001a0d8445a8ec1118a0aa417c8ec30a92204c75288709027030c2838813172d3b0e1b088b51d82231406f82a905f200b401484e31182030c2838be1058a15bc3e087c714ae1e1417180fb070a05d4470872b0ba53b06006800b001230fe25e881e8ad3147461f405d80b201742b48e16959b2b34462850711512b36006800900163b0442f88590a322b344664ec18a3a22a275fcdfb0df93af634487649d7700b4015860287270e4c171815b0e213ae61c980db05c53ade36f8bf509dd3abe006800b00122334757881e959b00b401384b10a56110a2fbc7910db22b343e484d30bee0b1a75ac02d004e39d45b84eb38a0a1b7a758c00d001600242968537118a216445e83e31c913abe006800b0012153425b88709d5b0f142244eab95be358a754c2370115398e73187d09b1b15d46c64ea781c613b2752c4b7103d3a8e02180fc9d432ff416b4e9f8c5a22f274ec02d0056181a74dc76b10d535761be8d5c9d331bd41c78cac9d2f0c545414e958a0a1342230c45f08c2133a093ce93077204ac09384d09d2704c409684d09d2316243914e8f86ae3302746c39119621c3a745c2370cb13a2657d873e9d0f0e141704e85870a31a261cc6f5187117be56e85ef0df53a0e26682c69d0318c44164e7f8d2a2c9a2f7cac70fae17bc2674e7d8dbe219273dc62310a139e62ad881e9cef1bb45c64e758962110a739c16b068939c62ca808a9cbf1a9472f4e6f95322dc2736c6170c3a1a840f84e6b8bbe178439a4e69861a2162733c627105939963c88e638f6e31e25f0c50701862f845f84e618a0230060c08c01172d397e351808a9cbb0d842df8c1d0e09396e1f283df14b939663b5887c9caf05a41d14e558ae633fa33cc66d06c61c1233bc6790cee0192729c34b05ad10761ea84910839394620384091499393e3e986d89c7f099471f4e4d8a0e2e9a725c6710d8d392628380c31026134a723c4b1088139161e6841c9c8728ac720c627132938fe09b83749c7b141c5cb4a7594ea1f3212dc34304b60d2213bc2770322089a623c3850552311c66c4e3b85c6388c1c187649c731b5c1614e3787320d021f3c45b07cd38d63788e3394ca2732718c94b0022003c4334e2f8bc20ab43b64a5b834e296a716c3670cda1bf2715c5e1055a1f5a714c32105d9389e01b8a61090e38960ae8a4a9c470b8c13e82e4880310042774e2183ce0c8c10b4e1f81720abc1624e1d8022004c01d4e1b87b2181a70cc6950c31385e014802d09c5385629385111409384e1fb85fe9507147c0618b9515060b12708c50509d930de2018c369c1f063c0d94e0d8a0a13b45fa86de9c172abc2774e09818603f231fc6f50fb22244198863f0e1d1e263c480a697170c345c54e078a6e1b8a702c0b709a5380e0618b6e8ad7380c04c809d0ad61762701c099013a175a700c037006613ba6ffc5e30fad37d6028880a9137226c505415382a626b44be89a31bfe15cc4cf8e010d9a37d44444e018a9a12d44ce4dff86fe1bd44d1897d0e22225c6fac74f12c6376e18b8dce9bab154c1ad86fe9b6714042754dab84a21bf26d4c6690df9369e18b8181077934960e98cf882a709ec50e8d250f9222242e18a130a9a054a692c99506ae0aac6bc8d249b17368c2e14d79896e284a692cd2513f11d5e3ab875c9a4b37f44bd4aa7880213aa3dec17f025e16e213dc2ab0dea09ec48688cb1292262c1ab837f06162a9c4f78d8b0e222bec38787bd1a4a35e4441887d11121f143ea874f1ab60ccc1dc81571b37376c0c14d798dea232c4a4830b06ae243437e86611af2226c54b8a151b1f06843004d8b86160d5c1558891111e225c3e28add0f7e1d3c6ad85c306660ee42aa814b1b1d2a9e185837f154d34961ab82ab062237f43e087d50666055c6c54197832e366a553c4c90dea2a9a59cc7c505891e360928db484f709ec3c6898506fe37d23c6c27b0dea0dfc3c68b2f096a261a3c6c4c90dea)))) (q (q (ReplayFast.packedGroup 6 0x1cd43aa80d91d45399e1ae81af059522e675d88d1001a002c00480290056399c19188b8840303fc10083bc9ccf3aec468800d001600247334ee786ee1c8a772c0ef05e93b761b480bf05953b1e2bd8b449d631a0c6214e7b89460a643654e71913a007415782ad0e692c86251843c962f035c59048b98c462192015c00b0012003475d88d1117221940148027005618c4456821703ce39ea487c18101f52306340865891733b1c466872f1d8e2334006800b001222e442f85370dd522e67348b1711823b1c46688b911c2002c004800d121e21741b08ebb11a20f8c42c80c309a6205462087c911060b2c2fa8cd89173002c004800d121e21741b08ebb11a21cac73888b905563ac43754e7180520e6439082ed0e460a4c7384ec791523b1c470800b00120034487885d00522c5c4608e690186060476e82ef01ae03ec3c08ac71dc715346a34edd80520ddc1cc8d6f11713b1e0058009001a243c42e8b171182153473b88831882351c42c4e9d8712298a734c00b0012003417b890f1cd22172737c54d099d394e0148027005638826e5c6ad0b361c9a46ec14f02a21c4246cc29103e5231637e881395ba1f82138c6ef0dfd064e18f82d4811709f4045418d83260634161408b84e20eda014c029001a002c004802b102622c476e88dd09fe372c432808b11a20b5c1a58e9d0cc219c446c86ef198122d660284ee8117003400580091b96219404588b511ba13fc76e86df10d621dc52b874f1ca60edc1dc82991cde217c77188c51dce3b1c0e78ee49dcf003400580091b963a0674088649dc72374006800b001214ac42c818111993b4e15a87d69d8f009c01582149ca7204c45880290056394a74fc5bf090212a2737c009001600346e5862f10c9397e0508a5c8117204c45880290056394c0454ceb8cc23302045c00d001600246e58865116a237427f8a3d10da2b741c288e10116236437786ff19d63aba045c8b5070a23841bb802d00561a5c390872d01162344338860481170024006800b116a0de4412838511c2204c4588dcb10ca237427f8a3d10da2b741bb802900560b5c757808a9b97372c47088b5070a0034004800b102622c4014802b10b20b5c1a588dd09fe3b747378e5f001a00240058813116200a401582d5064a20b446e85731da5397e37688b5070a0034004800b102622c4014802b10b20b5c1a588dd09fe3b745718891112e2abc3a783b9030223342968bf11189372e46e80290056204c45882d50dc222d402d800d001600246e5837706f220943908c5d0e46397c34b823d02d60d226e5c00d0012002c40988b1005200ac42c82d70696237427f8edd1b9639be00d852d119a060476383b89b970034004800b1cde214440988b1005200ac16a8325105a23746e588cd0a6e3a7a6e5c00d0012002c7378851116a204c458802900560b54192882d03a63b7442c80df05ce2f546e54e6f801a00240058813116200a401582d5064a20b446e8e6f1da7233429b8b709cdf22d476e88dd09fe00a4015881311620b5434e8e6f118a0034004800b10b2037c3708ea11766372e3f182d70696372a5d9cbd5155e2eca750c37715c139be00680090016204c458802900560b5442c82d70696237437084ff1dba14b446681811d8e2b841bb83b891bb204c45888b51cde1b5476e802900563a84470838511ba233416b8eaf06961bfc444874f0772060445448dd902622c4014802b05ae0d2c73786d51dba3b8c40988b1005200ac16b834b05aa0024005800d1da623741928eb510593b4e45a8e6f0a92385c46085550aae3a8447083850daa3b74451889d003a3b4c436886b10ee2b7455f874f0dfa1c3c57d871107720edc13a8151049a298a750c0090016003445a8e6f0562209476e80591d42152470b88c10a9a233440f85891dd20d2c77588651da621dc3a78ee719d71cb46754eeb8e561c8c2e9839d03093b9e2c48ee69dd3204c458802900560b5a773cedd077205d439685d29d4339bc36a8edd102622c4014800d001600240158ea110e2017416b834b1dc73b8c37f4ee590b23b8606f82e69d4339bc36a8813116200a40158ee11d42233476e8ee391062c1c7698a9b11b93b86004800d00163b7440988b1005200ac7708883110e22245838c2f0e9e3b4c46e82d7069621640c08519077216e41bb8ee29dc339bc36a8813116200a40158ea09cdf204c45888b5005a00a4006800b001200ac737837706f20e1441288e11dc20b5c1a58eaf1dca1c1404586610c0a2342772cee10012003400588b51cde01744608eaf119a0e1447083771dba220c4438b07185e3b4c46e8859030214642dc8ee38ade150e394872281170d2c006800b00121c145db866110c2207c34b87270b3a166c0458a6f046e150c32d4ee1916a39bc1c288e10e5a39bc45a838519d623826ffc6ef1bfd39be76e8e6e9ce3164c7384edf8a0e2fc276ec81311620bdc4874e6f902622c4014800d001600240158e6f17aa1f4c3f188771dbe3b4e006800b00121b7c42c85131da539be45a800d001600241718edd0fc62c1c7378865115222d4006800b0012037c769c5c11da6006a737c8b505c2073c1718813116200a4006800b001200ac16a8325105a21640e980df11aa39bc00d4ec7919a1f9c61787e115ba003400580091d5e1bfc2dc86ed0dde15bc76388e09dbb) (ReplayFast.packedGroup 6 0x228403e8a6106c63304675866d0cd209444a789571022254c315892b15d2372478fc0c305953c7606e857d09d9057e579815e8913122c2444af395522afc5794c3b91c602341c3838914952fce26284c301a620143a6c1bd05ad041e36a88e3011a041a05dc0bb0e131bb40afc72d12bd041e06f8bf11c4629e402c815d0e9a1c2205dcc45124e141c04688a10e5e1cb44ad895f063617045c8886d10d621dc05d80c1158e2b7455f84cf0dfe1bec36683d908ce094c330874314c21e3c083815f1e36254c61d8bf29e37238c0468ec714963c661c3868f18d1057e06e857d11ba0e240af4f039122223c6208add1e053c5e4a184bd18b13c5637883510df93c4e06982d69e23070c1684f0f86c60eda786c38514f13c2e3c981829e132ccc4954f07957e295c3888f058daa29e277fc2d50156234277ec24d076d3bee311895a99732c4c56e836905962b5465c4ef98d9a24da6facdf50951346e40484a89893204c1dc4c318c4a254a45cc24711712d663eb87cd14f12ab62a6881b969224fa3a3c74710350aee39e82ba90372ab449d8c491df2254c61886df10d62afc55486ed10363bfc38686811a35251e20c861690371bb477c895318621b7c4358abf10da2b7404e809b0a921bec330881b17d21c3240dc6ed1df2254c40d8c310dbe21ac4368add0a921bec3308947155215cc274894b0ab624fc53e8efc90373be44a98efb127e3c1477d893f1df221b45f78ac715ba3bfc2a4881b099e0f643768b589e0b30c47594f03899e3c061ec8b5996b21bea77dcf01128e156c4a5857317de3bea780ceff1e0213b277dcef91df6254a780caad12763be44a98aaf0f6e224443a862f0c6a253c495881112ae1bcc3868681166628f44994aad9df22ab440d8eff12a6027404b844107fe30c458c86de9dff027404c856f0ae617444a54aad9df2254c04e8097155a1104221893f07fe0f6477e87b710ea3bea77ecef912a6027404c84eb0ade15cc4a585d10a92133c563886d1df71b7c618cc31124d3be62728609013a025c03e86291c8a24ea77bc4a90b7939162208e4508853bd61a889ae9de70c8c37247098e121602778c51b17d938963778add158e15342678d87018a389438248d985e223641774ee9847219720a0c2d505a205047744eef85a23bb61b5836d00c93bae16a82d10c02180c0a084771dd309a40324a718ca2099c53888e09d770c940224eb5808a10f2757c4c5098621a223cc479028a0192754c2850d953a8e25885310b9d07960f28618825334e42db85b9094a04a45314e8192660044007801310d139f673e86ff0b5b16bc2d68b049cfb220c4448b070e9e1b7c2d8c5b1077139e63878afb11ba09d45254e75914e24943b04e698c3239a430b4e718d2a222c30c8e69881a07b401f4e539da60acc39d4e2584a2186c233885580a221543374e1d8be238e270bc501018a33845a784d09ab312ec6abc4b910b1241e05989069a4b249c0088013001e2162678c2a905f20b82670c17f0a9e16e266fc2ed05e205b4079441d8886107421f40d5815e035265dc90705e931b65f382e105c6074c06f897497cf280469289c8972f0b5405788d096e30f0c2754b4980f601e403e84b718b100260048e1c8cef002433b4b438012355a566c00919c12a4e0048cf0810300240404a6d8012337a03fc00900fd00ee004803a81070024041403d801200f201fc009007d239600488e494b700245a448e1801229b246ac009197523460048c6c919b002454940658012019245ccc59013a02645f348b19072189442f48ad88da1152454c31b03022c123a4c7490fc5228e09b811a913b096411d448189023892416c57d07121c523aac5730b6d1d4e1b087048c370f941ef8a5a86bb06142ea405d8d2a186a02dc4b108790166277848709d900ae0ba85d4803b002401e803b05520aac43484d9104900360d382ad058d002e06f80fa80130024566801c8013007427f800d001600244388e171cf213fc02e401d803a22a2014c6ab1d150076014802b1d762344006800b001200744588321063e3a02013c6a70e410076004800d001600740138870805b1ae42ea40279172235475d88d1001a002c0048361004e01644418bb7005a218202cc8b911aa39a4006800b00122c1c73e800d00160024729882d16e214d475a805c805b016c02c82bd06ea00a4006800b0012294466c86f111c2207c4128399166238dc6e581171d51009e75d88d10052003400580090cc2198c430869516661a54014805b001a12d4445861903de0a9c3658c75086212c402e401d81863aec46882bd005639a40168027001a002c004801d06ba399c58987e110da1d4c416832b053a220431988cd10be14dc73a401d81863aec4688e69003a06b45a180c309a63aec468801d00560af40fc832b001a002c00483e310be2e5c3aa85371d5d1d5675d88d1001a002400583e310be00b4013844309623b8c466401d9172235473488ad0ea621b443a878500391d4e006800b001200a4015832310ca39a436f401d81863aec46888a3005a009c006800b003a00245638b130ea60b1c6ac81a71ce20f941f183df14c2217c44e87550036010c2088101087e060429588cc9ce32b1c269475381863aec46888a3003a134c1f283e307be39c43a98759008605f4080489d9146227400e875914c2)) (q (ReplayFast.packedGroup 6 0x1c144418c41110e30bc444874f00a601544a788e3837a01ec03c807d177512063768ae480a72ea4495893f0132252c471808d1142014c1a589270a32060444084d1099e16fc2dc83b905360a74060845f14c21202029c05305ae02bc06947058132252c6188b49127e15340298055129e01ec03c807d0e0a31641a58bf2812f30c417b8055129e026c04b8c4b12b60c6460a4c4b975224ac18b8926986330c403e807b00f237245a4893f0132252c2a68c41188b220c3a94c3180fa01ec03c8dc9169224fc04c894b0a9a351c4934c1d8de23a3a60bc86d15ba1d4a60acc171255303606182fb05892ea602a894f0136025c5d44b458aee2d125f4c87d157e2b8a5d4c1c317512f961ab86fc97b70e146784bcd9bf22b8a5e2c19b03912ec611c8658955b077c176474781322ab44a540bb87720efc139829e80ab01544af80bb0e5201544af85ed013a026c3678697179902ee05d8efb12a502ee02a895f017601544af8bb10d4e2d243a3893b0bda1b6c04c809d012e015c30b8b27081a14ec1fe8442976301544af85ed1761206e06d80fe8e8f01544af862f0177256c39480ba87d719ac53141f7984a1c3a02ac1f707d601544a1456b8a9a299a1f5c3eb127615ac1f5893b103607dc5f28c308ad718cc49543eb89ca206c3a3868103ee15ac1f584bb1cd115ae04c894b124e06042b987470ad624fc34080991296027404d86cb0a9a19842dc8c1d14cd2e8e2b9854d09d63294533456b8132252c5d180991296250c49385190ad5206e4ad881b17b52efe1268253077d2dce23484630b7d206e4ad87470d02206c0fb4aff8aee367240dc6311e111d1e0fb809900aa250c40d895b0e8e2d2429d481b903607dc02a894316e62f944958633127601f403d807915fe37244938099129615cc2a68e6095ff02644a5857306421ba457c84ff124e2bfc49f4b7383ee02644a58055128615cc4a9862512760fac49f8501124e2bfe0c0854d18662d1a02ac5ed00aa2bfc5f4895b177e254c313892b06462f145b981ca977f2fa44ad8be5182a2efc4954be98c62188c317892b12a6290449d4aff8136025c57f895b0c62188c4958953063e2e1257fc3210dd214bc49d86250c66254c5f2892a954314046be493783320722499c891155e13b20fbc1f71256027404d8aff1266198c550895692672bfc3768933070a01ec3838079075630344ab85dd17d21c3c4478add0ece1bf4323834b06a208741a0893697d3027404d8be8981b07dc4958aff013a026c550caa10d952bfe2f6805500ae2bfc33f4bb585361d9257fc93300f201ec38383ab00f201ec03e80991296198462c86ed176a2bfc37e887d157e2b946264aff86960d44648893695431a54313895283ef24cc04e809b00f601e403e81f70d022bfc4ad86cb0cc22a84497832516e62eee62c8bb5898a130c4024aa1870a2a844418cd896e7026c04b821b0332086257fc1f70d021c1c36d8099013a026c39886ce83ef24cc04c894b013a025c0fb895b06062bfc4488b070dbe188c31784ff0a16254c49d84410822250a57fce85126507de499838518d224cc1c2809b012e01ec4488895155e30bc5dd8aa1125e0c9410d8219036e07dc57f8bb512852a865ea8aa116e624fc25a8942977702644a5807b00f201f42b98f1696e70be41548b72976b2b1449384ff17e12bfe04c894b182a24ec25a893f0a2a249c2a68bf695432f543e2809b012e0be41548cf1039e303252fcaaf11222b9245cc12b07711c260de86008133026440d456b896a24fa29ec71102b213b21f0c365048f155c37f42018aaa0f84267410786060b9a05dc09d01362a8204cc927013202ec2e0895a817708044af80bb00f601e403e88b8813302ec04e80990e1215bc2ea8247017608044af886d15ba1c242b7809d013217542a48a5f1266311456389270a0e133c4358aa915fe13bc1e184d10182295c2b584e5099216ac04688a112b614f420f8309020e1bfc37d846704a601445da87f5056617bc1f44aff81be297c499470990d62aa44368add0402257c05d8c45124e141c04e809917e224cc38485d50a92297e39183991df11c2652f82018176027404d80990dda1c242ea856f15fe3114272870700fa01e404e809901761c242ea85a90dda13244478add1776080437e47098176091c3848c4b12b51c262a4809d013621b456e8bb914cd150606b8ae68403014c1a5836106a224bc49b84c5098615040698805068e066c16b40bb81761cbc4ad415f8602030c1b082a914ea3c3205dc92706361c2405d85550aae311449385070b56238c04688a10dbe21b4435887510ee2afc52b8aa90f0a1d3c0af893301be2fc4277805919d60d8c02887590eba20bc71d86d71ca6101c100807107021604173827f18d1080604688e311421d6471d82b30ec21e945308e2714960b9c0bb820103b533ae36f886b1552037c02c8bf10b56330436f88770e9e21ac55f808d114233ac126805114c220bc78d858102ee0e0c5824f1b91c602341c28e79077133ae471808d076e0e041c283830e8a20bc2c0415f988a249c28386df10d61c240af872d188a249c28386df10d62aa455f86db0e1201e403d807d18b21394264895f0e8e3c7429e8ceb18763c6c63489530d0213147344ceb988a249c28386df10da2c4c38480bb0aaa155c046807b00f2) (q (ReplayFast.packedGroup 6 0xec437f83ad1d6621ac43a8abf185e0ebc59743ad8ae60eb41d98c33165d0ec62a686ed0ae6220c43e8887160e2afc6178eb3165e0ec42dc47998a3e2e520fdc36101160edc1618edb03f6076c3cc81b28c231bb41c286110bca397a6ebc3610dda1f8c44188911b260ee466c8b8d049a39e40958dd69ed7197c446889c9ed3130c7b3c4c510a13d9629a8b4082830c7c0a04f6386360c0c4b24f618dee272a7afccdf03be00f27aec53517a1397e1b082f905521c3c448888f112e1f145ea8add0e9e0b841718b8d14a23b6c162818d025e11a472f4f5b873e3ca27acc4b909760fd400d8f578372180a7aac1b705a1347630c8d1d0c3908d611a80109ea71acc3904f51896a12dc4fd4a6b94d60b8265dc39919761c9a7a7c32905a1212e2ee8bb70cc6212a5c4c70f15f62e2277ec2531df9092e127824a83a30bfc15981d11d0d11e623c898d0c56287a23cc6230c62263a029c05308f13aee0298eba8283014c0a04eef80a63bba775c0531dd5002602980088cef014c33b4acd80a62b32549c053152529b60298a6c8023014c008400f80a6003a009c0530025296e0298a5a98e7014c63948e180a6238246ac05311a9233602988cc808b014c022404780a6011a524c0531491019602980649e9b3a6c7594f4b881e187a7a4c69d16aa185c20780789e8f0c3470f4daf80a6004c6d74c2d80a6166c2ce8c2c927f1cdc53082ad127d3d163908bbb05e911de02981c315d2180c23b814081e3014c2c78cb70e3e0e7452484fd098203c2776c0531dd93d0e0a2837285b309a413382d89e83373c79fc8131e2937d62db87bd1be93cf62a68bca9d6b014c75a4db186ee1c9a016c6b7005932f602980131b612f8602982f10c3a2f8430c456382e232f22b0c0530ac2158c0324ba18daa2e8279dc50917253ce61c287149e6f3cd426284c30dda218a61ac6d50ae630d279ac6ed142508ee32e8657051e08ea799c0530022003c00988249e630de41818a809e5f125c1e984549e5b03b417a4ce583723392795c01701e53ca635987269b7b059c6de4f2782220d1a792c623134d3c8e34189a89e4312c42e84d179a2e031a3ccc7a10f313c6e1d0839f1b913c5e36a83db17411e263c487589e1b0a6410c4f098b262a1277dc54d0ae621e428086ed1122223c44a8c41155e2b7461784cf09a213ac53386ff0eaa0f9409684090cda37d2247ce450427014c109804488d7123c2354c298dda30a277cc15313313b163768be914cd3b0e12b82a69d5730e45788f14842f078410b4c278dde309c5e54a7180a6114c22781110232019453880809d1f3c54742caf114ed394e3768ae29ca3114422984189c4b0ac46ea4e1393320ac44cb4bc185f22f026eace590df537460b683a29b7b02c408d4d75932e258c4cc8d7186020de46e64d4380a6003c0044d31934e285c77189749a4336f45044c018a32300267fc1e305d9243e061830d121d332e1918349033a07ca626c501106e1b6420484070fa62a0261dc39f1875312e2cf8c478d5a1c7a61dc6af0e41306617c85010552037c061818114f22ef407d4a7594ea29e25f2c43f088211c41fe4be182da29225ddc29300ad2ea64a5896c80af014c02b42c185822ea24adc3011e19159e154895a8acb15940308566975300847124ba18dae394a5bac51f174d186e011861a968700dc7284b1f8de2374213dc70704f52bfe3798d2095070c6c541495f85f2311a4adc2fb17c1255e5938d7492a7234c6a1494f865a33fa4a5c30d1d85250e2848ec4927f0c2c698493b8de23752497c67b1c2524ae3788be483cb1a840f249178dea245a493c6a70c410f9e1e283e6832f09240cb489d851635c23c3c19b113902760298011001e004c428409996d201f6029800f00260044472407b82de0bd203cc053163d015e0088b4280ab1e1c40a405380a6198402b893f00aa253c30081a1124e01f403d8079013a37241b0809912960c3406182cb15963b8a02bc0571276015459e894e91c715c427548a1871633e2402c54d18dd027602a894f11c602723a3c1bd0c05027602a894f1776180204dc361011b0be460c40578e8e015c4478add16ea256c5dd8ba10e52257c0468e77189624ba02bcb7512b62eec5d0872912be026c04e86cb0d0202644a58c4d083e015c5a38e3b128502365ba895b17762e84394895f0132252c56e8e77125e2ea4495862d12a6201449f85150119201602a894f1776180420f8804902307c430e408d80a601544a7881112ae19a43338b7512b62eec5d0872912be02644a58add1cee1bb404d809d0d961a0404688a10dfe0d2c1b28a61124e0604665877f0f062afc41a870f15fe30ea665c08d1142014c02a894f1022255c33486670e861dd45ba895b125e2ea44958bbb0c0206f4626841f00f6015c020810101fe02dc05082d301960c8426481f119960fe25bacbbb0132027404d86db16ea1cc43684b759776027404d862916ea1b2a71dc3d1096a0fe2402c4b51009367616182cb055e03226bec66714c533ae187836115aa2e32626c055129e2eec2ff4c3189ea1b8a402c07d097612e420c8805182b066430e4bf387320bb25ddc66100a52d264688eff002a2362382c54d1d56299a04bcf03168d014e5a4893f0132252c04b870511062c1c0298d6312b5014e6188b490132252c49f854d012e) (ReplayFast.packedGroup 6 0x2eb64d38bad143d3e4e7c9896b0a4e27620a0c1411fb2411286ac31906362582869c9d10d06274a868c0870b16300a449c84f1125433e33088c18fb22244198870f043a23020a8c15b02a143361ab82ab066105460a880fea19705f453150c98a8e194c1a3508fa11e28c2863c9d90a9a277a862c99b0c5a25f2861cbd519e143062cd8a84a17f0e5c1ca801096032c043874daf801e36ba85ec69b1d1540562ae9014a177114434c8656a13719a452e508ba136145c84550b986860d1c146823ca16f255448c88d71bad42d61328374a1670d844d550b186fe35b2857ca3120c62752856ceed1e2542ae4c281d3136542a65178e77135142468038259212131b64c78a2b20ee31b2853c35113ad427e394909ea14b27144c189e318ce26c2851ce851399412e397904aa14326e42a689b2a0e341c450c509f8b36167439086a5002542762cd90870025228e281850712d1046e451811aa137276429089eea13311a437e509786f2273a84ac54d1d09415682a870ca12726740d689849fb73f6c4f250919dda0d02847c3851381423657189baa117146c4ef4fdb944e280c7ed8b92a1132b8c4df50878e5231722b3c9bf1406159c4bb5085929621c2841c98f0d062642840c385137d41fe08b8348a0fb12742508620a0f73f4c0f58010a0f328ac4ca862d13d141de1c289bca0eb1d9c323507384720d22838c54d13e941be08b858b0a8d3f4e7e98010a0db273c4c0862713a141ae82680f292270224489506998ce190c3664fe79a5a276c7f389eaa0cf40cc4f94e918e563a42742ce850d99419648586fea0c71b345788c388837106c27e506192161bfc1a889d71cee2662633c1d318cd417e37f8351171a266282ec35106c2266282dc0df1a4540968128e150a26276a82cca191cde27d282ac71120aa407a82bc0571a860bca82ac683209d41062629040816302c401d4d6d9ada275a829c9cd20a315344e3504f86fe2742826c16f20993ece7d98a30a09b059c2a3504b8b16412c2a350179872405c4e6504b82c21752824c9cd0ae62722823cf3314ee3e12822c31f05a1410617a8057208200f2821c9ef13462e9c4b8500b991628144fb850712f1322e8058c8a84530cdc1998279045108be32a822f0a8e04340324be7939226d41bc8be6a08307a417a503f93e627ac4f78f3b13b140f66888948a07727f42a689eaa0733dfc0d8503786f226ca81ac2b11381338e03e8ce311c940ce2a68a16a063195c147865c922f274448b89bca05f07740cf4fe9801e027400886231071045608a807e801300240f18fe905e940b63598ed8a057126c40b5029870a26ba709c2350cb1046e08d82d698ab315470950279406286480f8b2ea04b25b428789688013003c004805705e9408e50d89790a3227da810c37f139d407e1bf89d2a03b00540e4501ba0121bfc5e58c6aa03326ec17e89a4a02f2d1c4e450158abe0192809c9f513f23ac44f950118286051416b500f9392037c4b3500d852a1c7a805c51f0a0a25b2804c6cd139d2b065608c68a00f3bb416b5005898a01fa801c9bb061225ca800c18d03f53ffe4f4862914553ff623683cf07f12f9e4da8be7130d3fee4ea89ab05560cca6cccd99114d3fe64e289d11fef18b44c04deb861e37aa7fac15313ad2ace55988b69fe727e44eb89ad12f628c41558a829fe302241d14f239e46269a7f7c9c305fa26b27f6c66319813f5e7eb8a769fd70f3420c4fe9816203ca7f3c51513f93f9618782f913813f8e26184c501053f867f086f50de6274a7f0c9d70dee28ba08dc0ad02353f7e26184c501013f763128a2a9fb7279428d89f49fb3018403183729c87390c5124fd79a52376a7eac2911fa708cc0cf4fd187360e740084fcf93e227cc31389849f9b0a5414686589f9705c40b485469f930e841cf8010823704d408d423f80be08fa45dc2ab11753f1e50b89d1134e378c4ba4fc593ea178c4f94faf9f5e27c27e1c59b0a8d367e6cf8a2c9f8328843418a1e9eab0c947aa4fbf864a0b427d8cfb113fd3ef650b857314013eee5f58a210bc6287a7dcca1d13f214045034fb59f6a281a7dbc6ed0dde28ba7daca1d100a27e27d9ca050ae6286a51aca3514453ec62b98a149f5f153450a4fad9f5a3ebc4b5850d13dd3ebe280850712e13eb64fe89eb0a3225b27d5c2a905c13ea621b8fa788e20fe27d2c065089e29b27d1c6590ce62354793ceed1e4d3e860b6816706913e7e14883aa9f0b00447c2447588e211d42ec4f9d90322fc210bc1b7042d3e6e15c876a9f331a9c3934f9783722a427cac4110c3d3b960f782f51dca13ec6714f8983c60bd27b7c39f0742004a7a5c6b11e953b9677282f51e5a3dbc7c4803a9f27147c28d89689dcb0e847724f9186c20ee27c7c41718e60e541cb807c9f0f3e0c7c34f8d977618727c5c875185e16f27c4c4150c413e1e0b884a1052a3e16007801310c53e0e2508171052a00426c0c17d1b011aae35586a91a853e0636786c704c60a9a7bfc79d0eb93df618f8c829ef7004c0078011003503a605080e89ef31ab43934f77863e33fa7bac8d101a6017c0e44f738c3207bc04c4491892210627b8c2a718e93dbe35886b31a853db64ca89ad1476289275ec3990e4d397e34d82a30d9530ce3458ebc8767317439086a31a850ec60f382f0875b142c2b986ed0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x31048bb91b307423c6c7718d24a367315472c517790fa271c4ce911113e942ae4f88a8b13e9234617b8321064a234485550698556459a1f5c4bd07d53be6771897a91a3153446889c320d22652468c54d0d9a220c4448bd50e9e373c4b28c6712c10fae1f582f723362344465890d129228544e68a1d1c6a27f42ed837f1df2268c88491238eda375a77cc321137246ec4b848d191a246dc2a6912302a646cc77c5123864645da468c2f706420c948bb90530a9a42aa1f5c8d122460faa5e0cdd717aa2f028dec30d01862ce659c8dd6a247139450b8a150dd22dee3128b7a87d7234450b8a1d142a176c71a89cd13de252448688cb13fa46f44d1910922461db44478883202e3b1c53b8a5107c2438c347857d07d546f64688a1d142e28542ed89fd1c6a27344b891bb026a26e28ddc2b10fae1f344ad51b9a35626b28dac2ab2355234625e88d12337419c8cd519f94ee448c44748d191a246d48cf86e8a36f46d448589c713e227ac4ce82ab06fe176c6858b2ea36b242c4eb89f9144a26b4155854d171a176c72c519fa07e15346b785db235e46cc4cc503f938e27c44f5919f06a215cc2a985511d1e19b481f48d191a228ac833904f21f2242c43e8abf165e12f450048d1897a2344829903b1f5e15342a9855113f215cc1a88e8f0cda1ba481fc8bf127a014440587610f7627e481d857314ee225c3a78895185e2244557837f09fe40fc20f8fd712d607e40c085bd077612a403a829e91a345dc09ac4c50986337c8bc88d0815b02b409a80d294ff29fc1694c09981227c28d9d19f116e24d44e489d7139e14042b98efb1216417c3868b2f11061a3c1c48c41155e38bc6c39199968613aa8bbd19f22ee46628d7d1af12f626b48d8c2ab129546be48591ad0556468a8d6d19d133d46ae4a5897aa33f467c4e351a9a0be469e59b8ee2a34b18944b451a39cb2417a8d0c9cf0c4e2602855c9f9206e26144b590ab1612376a8cac9670ae639828bbd19522ee467a8caca251386242c8ca5177a2ee0dfc8d08e850d9a15cc444896d0e9e0c046e651a1916624c44da8efb1ca9467e4fc89eb233b15cc7425199916e24d48cc89c8a33727445158fbd1d0946664eb89cf135e465e77d8480a32b1b342ed82b11cb13f5e4fc898513d63f5c4b55193934e2694312899aa32327a431989949adf273c4d28a2513e228544b9837f1add463e50a918d8c4e262a603c6f50562074c17f8c06a31706dc468454186ee15028c4c00f1071461e31289c485b3071416c8604a30b00ec54f518387c627a28c0c25f04c20b5a8a5c00f229545fe2678b3721f13f5e2b98fd6a21f2fec173430598f2037c182910f104139961588e64a2f71edc3c84b4986421314261917b169145f6281851112d545ee66f9179833200f28bbcfb11d0945d62028ad2a2e7409c3419016a2e3271c4fa89f113f245ac3318eaaa2df281c3418a02a2db3f04512516b93ea1a0c4fc516993b218b44c248b1813a00440078013116143b615b90eca253031489451678a9a37528b2ca19030225da0c9c1c30325458e18189bea2c313444e34ff1810e3fc23d9c39f0e4d09be1db83b904de052c3d9515f934a176c4d3515d86f23a02668c6ad19a1456e2f19110a2b317942f3873716862ad4275488d88a22232798c2b11e61455e4f9903321f142ae4e390ab19f226ca8aacdc906ae3cca866c6f12199454e56f905ea2a33f3432c87870c09453e46a90baa29b0d443788add0f7e3c5419886611ba5444637b91109e8b0c4c46443b387320ecc7a2514b8022004c41c5141a282280a8a4cbcb0dde2e344d2514793a227245c989c4a28b0ac41995143873e1c8248fccdd2036414c7d7891f20e1450650c8977137e0604005513f87362a4c040513d8d2e1c7a89dd0c721ed44e639090c11f9144de2dc912aa26b165c38f5133a0761b344e45131873a3f44009912f801e21c2896c9fd1b9a2722895c6cd139944a605e861a97a72f4c7584a8186060e0c54051278a4a147c4f7512593320c544b351238dea1fda79cc5731e71448618789a69ebf12f47af511f942e142c500511d93e2147c4b94f5f898613147af4baf85fa2eba88dc239033d44662a88a66a22f0c3c4b151158d9a259a7cdcf9b0e6943d633990f4a1c31d645308765101205ec8705113851a0d0a888c2ab0ed5443e3e982e6a21b004c7184c958de63252885c4c510e144264e682ab1345441e4a4873ea20b025404885bea20729dc4cc51018aa219ac53341bf8cea06fa87fc66d06b2328a87ece2d0eb1384e85d80110d36384a87dc69b002143e636689d0a1ef1b344e250f5889e3ba286dc8710a9a219a793cf2700c909ae25790da837f0dac1528231037e09aa879cce10b6e298423f85bb901216ea878c6ed1106375c74ec3871d392f760288a611016292c2548bdca1df0e5c1ca8dae8b77292c254817b0b75439677690e4a1db0ae45a150eb8122024c1de4cbd801e32f2874c8070951439e81e893d0a2e2522872c3430682044486e4e338dea38ca871c66d06c6328a870c4a90b7d437e37685770af2292c530855306ca1bfa86ec23100c9436e339844f0aba11ea45cc8770e9e21b456e836511721bfa787c29d1e1d091e1b48246978b09645e24e9d87c23a72749c5571d261bfa86cc4851d5905860b090d782660612822c2770c9d) (ReplayFast.packedGroup 6 0x287283ccb8b12e13fe639486e49bd311bc2ff4d61837a3baa636d06712ea170c59b8e3c94eb030c17d8a7487d71a0c6ff888f188508ee2f1876a83eb471c6f440d587d6035411d81f50e5e451c85b8ff917cf2bac85b90791216240c6b08bd517ce42944de82b118d942de0e183251dd5429648190b71ac22f543c690a50c5a25fa6b0c37f06a21f8c4418891076e3c5438782990cc2358285bc9690c5a25820face910e561c7c575829503ea0e8a5d3c0c30a0e31043e28ba71bfa0b2a5e0c5d521ae151a11dc0d507d61cbc11d914717823bcc37282f71bd242dc4e888d3122a25444f989a714562dac4ba50b7a16e3fdc4e250b7a16e45a26f4c6710bfe18047fe8de8a16f0d4448590cf218a0aac5c587c10f8a1dac2f18a2f203e42da867c96312f60aac1bf90ce978308ec8a38c5522b62f044e888d3122a25444f989a7145626f41a88379237a25d28adcc5513d627244618941120a26d44cf8a0706a20de48de896c96d70dfc5b5515585f20c044b14bc18e5e1b9417b8327238e31544858bc1138e275c4cc8e25935e057c4b34bc186a22f048aa88b3126223d44e189971c4a25928aac379219e1e343e68b131bfe2e2c4d450cf92c625ec45388e9124a25dc8678dd6978322fc49e890113f226744d9903712d6037c5e051478e5e381a11dc72f1d222bbc5438bd10dca4304352853704760e847e48f1b1ede45546928f33001e21c400e886117161f048ad809c84770e8c19384c509863e5c03f40d5847603548cd48c1937a1e344ba423ba35e46fc48588c11fce0fac11d91c1139a27244eb857322e62a948a351c187d623048d791bf238647028e2c90b1fce27bc4f589f913b20dfc8ba51c184763f9c8e28e6f13720ac48e4423b8ce217fc3008ffd038a06f411d4e6f8a9a242c3668883238231043388a7d1cdd472650e890b22e628646ff888ea38f19c42ff86011ffa07040dc823aa38b242c7f389ef13d627e44ec903722e9470e19085390dd146fe46091b78a722f428b0c1bd152140c67fe8e55a0621e1c32e48c1883e035448591af237e23044e6905313ae46dc4e485730a0224d445b891b1122223c44a8c41155e2b74617916118de13ac37f875508be10241b18df4918346bc8db83eb01aa46bc8df8e65121639544fe8a1d13720d441bc91bb0f1a0ac42f18bd5143219c44604e559f5a470c33885ff0c020fb40de854d1216131478188631caa006a8e1c54d12161b348e0c87d233a2afc1589173138546fe4e3823f236f0c8409a51af81aa46bc8cac9c7139a414c4e489d7232a26628d9ce6112cd46be06a908507d54676441887d157e45cc51790cf8bc61db2842c90b1f5a38c473290852212433a842c90b0a9a421433885ff07b2308a867c351119624344a489a31c4a2872842c90b0a9a41848d7887d0bc62afc8138a2e9ccb25c44b6897b1cc715348ce4e3193de27ac4fc899d12d60dfc6f28d29165d37f60d08d769847314482f4c099fe21c9a11fd037136625ac1808c0881ab0fac54387290d4a1a8c391837701aa271c4e689c91e66259c1d081f5135e30644cc40d58e521c8c54386a30d4a03545758fc91ede0e8478d8e311a4a003c155908481ab1ca4391837707d61b9417b8bd109fe2a1c3528aef0746058c0b48c0901aa07d63948a870d4a2bbc5ef81f5098a130c03f81bd119a08fc0cf40d599ba0dbc1a88327098a130c06a807f037223343008603028e19841ec854918a21c0a604c9ef13d626cc4b58dcd17872c243c64bc185620be45e04b6d85620d5c17d8e4896d70d4415591bc8f1b0ac41808bc2891f14dc37443eb87d61cbc247852d0dc5123e1f58c090e5e123c191878d139e26043198e0713891e36604848f06420d44378832307d61e345b588cf122225344b989a5131a0aac6fe87c10ed63eec5778a25204246f25b5c3eb0e5e1b8c604848f06460fac29b8b6c891f0fac604878d16d6273c24789ae97d7260431989c4891f27244e8872f12ce2fac4e285370962123c2eb8e91150e43040b186a51e652fae28383e3080a18b463c898110320c945638ba713312dae60482f716d6287c4de8a0106f20ac45f58a7912e92fae1a886f10f9a2f5456e87d717d62bbc51590cf19452dae37883eb18121e345b589bb06f20ac417b89ff16f625cc28380df14f21f343e887d70f6e3eec2778aef080a123c4f04b7b8a6e27844b984051cc629e25b5c3eb18122dec5b58c230e5e12c424785d71d222a1c86081630d4a3dea5b5c5db0de20bdc5e8848f16d64692247c72f0962175c2e7813f202a06140438085091e1b4436786750d692dee1f58c090b562dec29b86f1234a176c17b91b316d739941bf8b6aa3670bdc748837716d745dc62a832516d545de2ed87d70f9a29e431289b08f1b2a6c29b878c9ccb27a4503897b138610147324e2586fe46f2604c3eb0e5e1b923c6cc0913e5133658f878d06650fae1f587290e461b9417b837715de3eec66e84cd06420c9471289cd142e26e44c582b11c9e319a712cfbb19ba45dc4e88a1f20ce289c4de86631c4945de7dd8cdd123e21f4444874f0ed64684821c2b11b9a2592266c3eb0e522f4427f86e505ee2bbc7dd8cdd22ee28544f789cd143244244d183510cc61dac406887d0f82410c38184cd058945de1f587290e46430454386a515de3eec66e891f1106)) (q (ReplayFast.packedGroup 6 0x1ba48e28fd7194e070c21c81410c0d159e4fc89ef0bda40fc46886e8889703542ce859b08964672266c3210269112e8de839f047d0f261e58665079216244ea89f7145215bc22585db0bca179c518837f069a0aac48e895911b63a3c7428a7708d2155c448888f0f8a2b743df8b1f2369112e8cf8a3087930f2c514844b0bb627dc50286650ade286c1e489d4889744fc1e5c6650ade159c2c585870b120f2c36984cd13a23ccc2ed85e3139e274c4e382bd03eb112c0fa44cd8dae1b4c2c485870b1616ac2b784cd1006234c4a8809d145609b48278e851d1e1c442aa8557111e2b743df8b1f219a1d843da8196900715bc2d58589099a1b4c15e85db0bc6200c0facbb91d0e07d480f8a031b162792743d02113fe27846c5c711154a42c25dcca2503ea28ba401c56f0b56162426685870b16178c2ed82bd10062ee46c586611d1d362e29b872f0dd612c46fb86d10c02004412f8211038d2ee62ed894d1222233c5b589728c23184474348039f0a2894517844b8ce237da1e5c6650ace16242b783cb238227421e5c6650ace16242c3858b0ade2ee44e48f3313ae271c1368935116e23e44568d8b138a101428190b1106e361440c8aaf055a0abc563889104021c4464a83890e8a292c401873708960f6c1e54d8b8a6e22b415e872f1bee19843758cd9110621f43b68abf18aa4154191867123412ee633285670b12161c2c5856f055616ac2668d8b140e1bd45dc4d8b85561bc43c8876b0fae1edc43e888f21623c5482386611bee362a718cb8b12f537de3978b6389622d8a6c5ca7713d131b65c589728f8f0a8c36444cd855624f445f89f9069a1bd4742837f1d1e29dc234888f15ba1efc26645678cca1f1c2b38a0113e631b44e845678ace0af48ca85670bb60af48428d6e984738c44e343c98da60af4280854d20be308c6fb8883004a310455783c909d5159e8e3859d0b3615bc2b390531b1627222b3c5e30bb61b5c2b34b7d8d9e2df43644567a39246f41cf83510ace46fc4b9894b14294726886894b1a49471e2ce859b0bb63f144f8919d237f45448de47c78cca1f1c4e8856f237e47068cf8a2aa37f28042ce859b013a285c4f991bd06ee0e7c4de8c1912e946760078013233946f639486a50e4146ee00780130022217a8d9c2f923630c344b2519d802221c23e3c7c70cc945463388fcca27326c431289ba8f8f1f1c4e489c720a6362e4e6856f23651f1e2b782ab0de21f1c6c5876d2362224453b8a1ca25f40ec7428a069b171bc4155856f13f22ee66858a768f8f1f1c2cd859d1772362a83cc6610d91362e39486970e4208fc34b8c3b22723dbc89747c78de20aac15e87c7233a421448f47c78ade1ca45e884ff0f8e2ee61a886f105561dac8d887c120f11f1e37282f70de20aac4f58bb9120222fc4f7893d06a225ac11f81811de6362c3e389850aa6154470f83529773101c41b47c793de0d4437887c716261f1461787e1110616f41df8a5109460a645dc4a83911e30e2332ca8301aa28a42f18a2d0bb6035451180d513aa19948a88a3113ee256446d891d16d625e28dac7590eba1cd43ce80bd058a0b2418581b2a2a319c439686970e4a1b1c32b915109623ff28bac78f014d2a0e06a89d513ee0d3437882ab0ed61f045c589788ccb03544ea82bd0cca1c1c541454f818a153c268513f943627dc8d889d4a1e700dc8794df5804237d289ac36123791d6e345875a86fb142c1be4a758dea46ea538c2a914e904d625e81348c430e7c53840278d4e44d40138b2b0e3e168431051078d4e1cac38f85890b261c840b8862180f2188403e828d0cbe3f342378f2ea1e734448794d51891635425eecd1117b916ce04885b29beb34446fa41299a2204a274ec6ed1d393fa60098fe88c2300d43084e79812639e21e4c037079143662849174a037337480d4d8588123612772c90d220d22a628588a894e31acc77246538ca629c270bc54f1c2d42460319090a083130c8204f9780323e5a425c6ef10953d6625a8f58921f14644874c358a1a30d2858c50317254096357913e91771bc445d4f87865a42c222dc45b21b13ab636d9024920f116c75648ad8e0e242a38ec71d1f0d13e627c8906879f0f3c456405384d2014a8d8c2ab0a9a1bc472c85c286fb0df40bd8b04a35f03142a78e94a333024404983be8b6705ec2d99198a2a715d40bd85b8a24b0e1c34787149ff728ac3118a248ccb28cc46d891d145227dc50d8a05135628c47d982ab069a1bd41bf8a771122223c44a8aaf0eda1efc6178aa10bca179c7fd8ce1014e364433250bb8ae6325274dcadd171a0b046754deb8ce242ea6d8c0a304512a0e06a90a51d3637ac34b8db10de22a0a6d8ca3313ee27bc4b583511b6222a274dca3313aa271c892905312ce26640618b909bd7337474d8a839bd6286c4d19109150625c26f5cdeb236226ac2e0854d22a53a6e51989f7133a25ac7e28b9505563a6a6f5c9791bd6258a8c8c9df133637944b45031a06218028b9cfbb0fad456e4f5896b0f1a26ca86bca0713ae25ec4e182b11c9e1e32867d191144943163688ccf0965326664c89ea9b9f1b344098dce9fef3fdc4e250a5a14a27e206ac4bd01a93fde4e890b71fed329e4e389f313de25ac4fc89f522d60d441bf8c3903022f4c44b83170e9e26141dd81c3194d42964d689d7236a) (q (ReplayFast.packedGroup 6 0x22bc4d3899f133a268c4d289ad1df61bb45978b4706ee1a0479184c51526130c42e4009803a21943768b49001240ec5ffc9fd171a16ee4418c411dc625b2004cb49003a21940048a151f623ebc600897280131bb436d81410012285c8338501171a220c43e8c411c5e2afc57985b3900a361c59783e3070e16ea004c6ed0bb616cc465890d12920d845dc89b9001228642618bff098a436c11c90bf06922a4c08b90fa980b1c4438683770d022a4a5ffcb8d1106310471e897080131bb43418bb7109621f410e8abf0c4e1c3c4c583770692045c0044bb98dda0aa41c282f9224516ce2b985010a9a1bb45c6888310fa221c6208aaf1c5e2afc617876f1b0e44942db85b30b712d2600e88650dda1b6c0a089eb13e627bc4f885db10722d242618bb9111e2b745288b8d0cc2131486d8be79c2608e41cb907e97731bb45978b4706ee1a042628a9310e12d264f589ef0dda26cc1548d0b090121964fc8a1d10ca1b548d54a7f93f23ee450e854d1ad625744908c410f8a3ed489482c290cb27e450e854d171a0dce4418c411df1007636d8141210e1ca486083730b3a42746e4800f233a004400e91c886e71ca48438723073a0dcc6e4483993de45ac4fa8361168e2bc45db47399f6e27e450e89c3124615341548dd48b7715cc280854d1cee220c4438c41155e30bc684880515da380468887390b7514ee007809d233a004c008910d1ef63a0441c87dd0ffe465a283c453047201fa225c9eb13de26cc4fc848115e239da1b9c729210e1c8c5778fd1073a3eec0078013003a20e443090db0cc61bbc6ea41f583ea0dcc4cc43c9935e3b7c4b3437381aa0dcc2c383c91fed0dce06a858713a2273c1e4918683eb07d41b980d50b12161c3978be707931cbc29b84b10dd63aec722437383ea0dcc4f98a1f01aa162451586f50b16161c04e895111a624542b78e851d1e15542ab86610cc619b43ac8a270e5e1a6c70984c30f8e02045a4809f1cd6112a1b9c1f501aa16242c3858b0ade0dcc50389ff1ef63a3c53b86610cc622443978a0317aa1a6c3e38b49130e319c4da437381aa162437883c90ade0dcc36b85db0bc628944a688cf1d0a3a3c1bf8a770aaa155c4478add0f7e2c7c42a4373879203542c485870b1615bc3978aeb1f0e435c388837311223a045578e8f216219846fb89b0879303542c58587233a16244fc856f22e23a3c397869b0cc21f1c6fb916883eb03542c485870b1615bc4d3899d1b9226b437a83c90bb6178c8af81f513510f2606a8589135a162c2c38dc904da267c4d3856f133a24b445791031122258c28386f5155e1db42758f1d21d90dce37a82b11a190b662a68ac715ba3c0440241418282286c1e489ab13aa28a450289f705b2176c511854d098a1b34261888310ca31040de8d7710090b661e4814113ee27545198a05143626ac514891d11b61bc4401854d0d9a15bc2b88883110e31043b68c2f100a134415c82b705620f6405b89c11772288c1b98def05b10dce1ec831f06e6264c31689e686e728cc50d831f12f214ec02281810886128c2df42d994fe358416c8fd906e63d0c09b8fe318052ee62a686cd110e30bc4418c4110fa1bc468483e307be3e6c3b88807095216fc0c0817f018d159e32c87870c01112e4e889bd1a2a245a0a0c3c90282269c50089f3142e14044e880d50ade40cc8cd86cd0b3616743948bb922fe220c443888917be26f46208aaf185e1d3c4c7837909a213ac2db82ff1e1e108c23083a388fe37d20a0c3c902822664266844a82830e8c1e48140875314042f385e50bb61b4c1a8854d0dfe220c4438c41155e30bc4028aed09a242c470084ed0b6e028423087ee8283176c06a856f17fe244c1d48567028230148978c07064238a46b0847703e5301e2ed8c050bc631345748ca7143a26e4603898a994f14047374c4d8cc219c47478a2e980b289484a8a148acf159c4ce4bff8bc603542b7859b0b3a30145dc872917be178c6268bff140646fc7bd4bff97a213fc65391bf137e2ffc4bb4ca79d022ffc6924c4d8bb61b5c7dd89bb131a425c34b8c67229a1f32602d15f135246fc6e443a387920e8c4e88a0113e6285c06a856f10050e8e06a83c90746266422583211392271c4e6850120a6301448989d707522b9c06b8aa110322b1c56e9065069629fa602c59b0b3a2344799444b935e27244e389cd0a0203542b7905317f2259a1d1c3c90746112a5ffcbf1180a1e325fecac715ba2ff453f48038a02153437886cd1106221c6208aaf0eda30bc576880509a238045b882b9056e33842dc873503021dc4063471d8e3633fc82b46658302368a1d1c0d50746244c1d4856f0ace1994573816f1a86124c2508ae71c520c8489780d70dd213fc2768eff1032066456e81f31e2a082c5ff46658ade3eb43788e65225e19944e190a11d091996158917b17e1159e4d689a30a9a46b21d1c0d50b3a166c2b380d50e521b9417b859b0b3a2ee439487070ade1bc41d191bd213e4434007801122ba3a043ff802f0fba200c7bd43a386ee1c741d1828720f219925dcc8d11a86015c54f48d1873e46f2401c2b11899199678a86f1110622243b6874f0562410c4dc4567934637248de86f10a9a3c6c62a91a288970f244ce844b028110e60f981c31dfd05064f7856713e205043388ae91fad05064f7823f0642) (ReplayFast.packedGroup 6 0x2bb440284d107be02dc052889f03160aea1f3ca150a02301a1e0c08d001213347dd860d1f6e0f044f988bf127a27bc4f889f922d627d42b98b470cc6309c448888f0aa2154c41f8add0ece189437e90e321560d2c3ae8fbf0fe606841f385fa8c1b1ca45ef43c1989a023426683c10a77287c5158a27137a419c7de86631d890f0600484cd1f6e3134192808d0c1a232c4868949142a287450c89b9070a1a0c331870f07d6223c15a82b315ba299c37e83e121c615541a5875d098a3d5439d83c10a7518367db8fbb0a02301c653854d22ce2ff437d88191066223c44188851c0231044278aed1a12201426883df014a18344ae8a2f1386454c159873b10022a8c54586850d0e1da2551c44908b62a8a653c50110f115065fe8819111e2a842a08b2e8c1b2e8c3068b4690f3301c43c8c858cc6286243ccc071f6e248c331866b0cda15342b988d712aa2ff443c8efb103220cc89290f309d5301e7db8a15144a45b42a6868d168d133636d814100122ea4266883919961ca457784c3218215bc2ce8373001e443486d850117f235da5d4c23917523e8c34c8011022e0d1c87a8eec980b0a9c3654be78dda1c325d3c39701d62b9a266c4c50db6050400484cd011a2e9a5d4c69b046e3e8a29dc8630102020c29d4ba78986301c43180810a7701fc29d4867907200447e88c66899b1314261803d2309023636d8141001202348438729236e430426688669597198470d486790a2130c432882d00ca115c0de8011202204442ce854690cb19ec64244cd8e522f442618def0d2e3ea4725408d8db6050400484cd09b2023242fc54d17f10236428808d003206f4466806120220db40888f27068608cc1d5808708ae3f2a046c8511f6e0234416485180be0714466482d9dda019408890b8811b19ec2ff882d10a219ec046485187de442a416c3ef098a218a346cbfd111d02362ff83ef07e613147f3886910ce436c04644d98642358426c45bb9dde19ec66144d9864242dc26288d9098600ea266c6db028200242668def0ce242f430081bd09b243942619005075513661f983ef098a219c434886310be2144376838521b10236781848080131b6c0a0800913d627f44cf808d207613644da82a9175115168438729218234547bd44d986c227f41cc84d9140609c44418c411b15136641c8dcb18ce3dea046c00913d6267c4fe8a07207616ec73b40098db605046028009134e0234833836109b2289c432827089b320e426c839d013a1ab42288a8f1ed1136641c8dcb18ce0272046ca170a0228ac04690670dda2e3443e8abf15e62cbc140882c811b28ac50b9067194d002600486db02821514340808d09b228748438729150e43042ce910c89b31a043418a190ce237ac85e86570cb23434886408d8db605042a28681180a0234698854d150e15bc7308d7686e7015c6a184d91d01023660286db028200242a2868d135a0d841b98acb110631043e288051bfa02321b9c37317cd1a36340868d0d1e20b479186711bd642f432b86591a1a3722416c6ed0ae615342808e771cc2220c43e888718822abc55f8c2f1b0e38045508ae322a634443e74545974e22444418c051b46268c36d81410a8a375450e45459292243446586db02822994416870f1d8e0ddc1c38a4b098a39dc66c83e108d219845308669098628644338ee90a8a41ca709c25b0479368e36d81411c2634c436d81411c262e9c4418da31809384e5d388911c262d1c4d64be793860d842a6875304e21bfc3308a2f17ce3cda709cc05174e22444418b471ad735ac4bd4acb86c215343a98b8d0cc23edc6f7860107b206844028acb0119368e6bb8d6b8a9a252c36a8b8c974f30140048da3174e268c4d685010a9a2d1c3768f02974f368c60280091c260d846b5898b06162e9c4b84e139b4630145ea8d6b119624344a48a1d0c2231344dc4d6b988235aa6d1cc050db605046d18dd5a10e1ca48608d152219368e6208d311b173b8c6bbd0870e52430468a8d248c230aa417c8611177135ae2a68ee3194e25ea698d0870e5243046e48d158b3a342e1ce8722980b002436d814113e626744f78ccb13f21bb42b98d0b1106224473b8b4722d6130c60284c521b5342e6658d0b0d0245ac3388deb217a195c32c919d1a1b13142834d0b90862abc3e289ef199627e42b986ed06c2240449e88bf168e223c44a889715ba30bc3a78e7719b232d42a88d0b130a0c2c316896b1f5a060470f888119ae16f45df829b04060e245ee915908fe184a685cccb13f22d1c4478add19b2198426184c50c0206e44384ccba10e1ca486085b3233a16743914ca79cee2bc45a34c01873a319a537cc0118ce452c41cc839023229ba633c11720e62172600c39b1fa20e74009918890cb220c6208d3090bb130c80248398d5e08dc81284530cbd16ce1cd9130803b44a404640098db6050400e80090b6624b445789a7133e26744d189a5135a3bec5a38c011e4516ce00e88650dda217400e8865001220e42d98a151f623ebc73089728b6711f42d98a17119624344a485db177226e4313898b189b0c8c7af4c0788a21a642618a8f010516ce376854d0a022e34441887d188238bc55f85b29073007443280090db605044f989f110723006228869917ff2a3c7f14b4985de332c17a485da0762ffc4f54009803a1b6c0a08009125a)))) (q (q (ReplayFast.packedGroup 6 0x300c2368de881e7106401e861c81ab03cc004872b1c0e0024079858901aa1cac748839d073604f486088b084d745548d8413d801203cc2c480d51d221cac25e826b218204f2135c0f30012162406a8e91073a0e6c395871f216e3a9424d84951aee2f0209ec39d07360ddc6e485b306e63dec09e8d2484d30c8c43340f380122a74004914701e509862f1864684bb113423d41f591222abc76f413d86c229c2079c0090db603cc1e581f481e703cc09e8c5e84af3bb419d8053198d0866376871104232bc465141f7870a33b20eec6ed03ed0706153825704c20d0209ec0090e5e3bcc023813d0ade161c2c581dd0546070419286eb0432171414986ce838300243978ef3027a15bc2c3858b03ba0a8c02381c11d9e13e436741c185461cbc37185c503821b3a0eecf7b2376467404e8f851d020e1437688a317262a94388413d808e04f41518211064a08640ee8fde842304f4151808500121cbc0238ef301e608441bb8ecf1f3e1f1c23982150432099c17b901500ca19fc08890c906960d743714211827a0974088821104d23bfc1a042118546002439780470421097677f834884231f1c0e0c08501120a3c5dd83490682085408890b4827b00243978bdf00121cbc77981c1075637f4255813d0abe40541528ccf04ba09a41a041c180121cbc04381170382058c10886b5153608bc2ea86c70d9e098c80a422f895e171c8684211801207040b18377022e1cbc77980f3042219d480a85d321920d2c37282f706b9084600481c1098600243978ef301e61b8c37282f7045e0a94108820f202a131483790050a0e067a117c00909860fec1358377022e1cbc36486d10b8e4014117834706960d761ae89f9140e270c73789ac86bb0d742e689f3117e24f448089f1133a176c5dc45cd8b9a230c4a08905133e2a8c4b645cd8b9a0aa48c945cd8dda1734469891512a2269c89a89748b9b2dec8bb91a486bb44e44de41c1822e021c3978ef3098a319c07a86b502e61b8c2e585cd2096434423786c681e7002439780f306ba161c2c581c11d4a38bc5b08ecf050e0a3459d86c90cfa3c9a5b0ce61022202b452d909100ca12bc5b08b3a9cc30d0c1a48eed05062cea5bcc0191a6d070600480f306ba162c2c38047216e37f415181c11f3e08540dc8fde83830024079835d0e5e011c85b858b0b0e37f41518b3b038204443978dfd05461b8c2e28ec10d9d13e62e286e286bb03cc004872f09f20d7404484ab075613145bc813d0aba157c80a8e610a892de6255872f027a157c80a8a5b054a333a09ec5d502c2061409e834286bb002427c80f316f238bc752835d1aef15742af9015098a39821aec72f098a0d746bb81bd1df13bfe26282331df3130c040435d9dda0db4257835c9c5f1cbc2a24b7980122de43978047216e37f41518b3b0382157c0888c0283830a8c52d80650f8e07045dd82149bfb3dec8ce8f851d0234940af8dc896f31cbc6f78ffd09862de41fc84af178113e6004872f010e021437184f91c5e1ad42af85c714b61b1a27ccdef0986319c7fe8b791f9503ce004872f1de603cc2c3858b1d4a0e5427c904081e700243978ef31bfa03cc04484ab1f02126c5e0855f202a296c3688eef84be2332079c0091bfa1cbc77980f3072a3a92079c4c501e64102752d1bb013a3a1e3168cbc9cdf29c44bd4e658dda2c02606c2a9181939860e290ac9c9723741dc4e418c06099c2ff4e2f822e41bc8688ffd1bd137f608b8085072e2d241a4825b098a0d0c80a84c320d601fc283819d21a238a4030837494c7235c48c895514c537ee4678911129a298a17dc2fb1815375615181e30431368e2a69115030244da6c5cadd123d35de78981111a61301e2a68c069a63444c1a34d11930a3b344ce4d0d8da21b1c14482a6989b15346264cff8cc626a2665c0ef1a85329e37f8ca320e2198c7d74c4da34e39da613c80b0951301e5338e772152198c4d2487990f226b2004c4bd0011145628a89d90a3225a228ac5150a4625aa551c2a9226929a65c68996926725ac18089b290f30aa48dc4867872a33fa42ec2f905fe25f23f9c3cd1a6d09a613483748d0b00ec01e82f08a8b0c9c37245419bf61bfa29dc6ed0a9a15cc3888a6909a1136606f8970811b24cc64a40098db60504046854500110aee433885d1ef5002604689fd140227ac36d81410012281c15d8a0322de178c37984d913fe3cf4331888510fa213c55f86470e1e08741bb8385098a0d244da811701e62b9a26cc08d13d640ec50382bb14061bcc50085e313fa24144a088c300120af426c89b5070a3ac4448888f18822f544218add1da615ac37f83e10cce19a41a5875d0ee614ec4c381d303a22c2c39d83c309aa133c28c80c68a77070c7df44cd870a1bb46578ae31496437c530888902fe0d943f443c198821db426782b505663a9215dc08d0db605040048ba90037130c262801a811b02341e08fcf0782023436d81410576421c39490c11a2a02748a5862719790aee1e0808d099a0aec29d8fb7231e0f9c2a685410df621f455f8e410ae642ec84445418cc6248c46b89550ae63bec84443e78a0228944dd8fb110be25ca15dc009099a3edc1e0808d0db6050419683210576285c51590670a02150215dc32107ce0b6c8c683e71f6e3eec15e850110f215348b386fb17fa220c40c8c411c02) (q (ReplayFast.packedGroup 6 0x2fd426284b70b2e3b047668a330d4a28d46828eb303c628da51aca35096e15bc2cb8ec11d9a21b44358aa91fb62eb47374bf5940218a44ed4bad8dde0b6251acec1180e12dc760856f0b2e3b343528a35098a11e40f1c1e3197528d65198bad146e431c81d9033146a2fd48584ecd93ee322664489f29d832dfc7ef423f847e271a752c86d10d62b7455484eb22653a464fb89f513e21bbc7f64d419a8226326c5cd8b10d937864f88631130935365ea8aaf05c237842754bb997722732230cd4d14c211842db4e6f942e27bc4ef90b113f9398626889ee9c4b29841bd8ab4946b28d436f4e138d860a0c32c4e0784be1b2a6fec1e71e9537a63118b9512e528d651a8623223d07a60f48296949329245db4d779fca28dc4d54c1d934e30744e84d11873e3e22005c1810602002a325c62b19791926324864a98073bb46014ce388ca117c2db4c01980236ba60ccc190c5218ac3388ae91305334e6b88978998f1e344bc4ca799ba417c4418b070dbe4484314830f1335317e5138bcb143d2eb651b86df10da2b745d6914913ca18945104c198c463062622c6a507361c9a612c623144130266048a1f183318a44f04c098c4618bc4f14c0793ce28a43128a22975b2eb45134c03802208cc7e883408c931b4c3244bc39ec61b7a5e0cbb713a52ee663289b8975328b43318a22973b18bc318898296f718c44c54b6182fe0ee259dc3d30c2d1ac63588c0896131a745434abd8bc63d9a551c30b12c11c762cd859d0e3929fe2cd859d0025292656e8f9c916327f44dc89cd1c6a25c43c6835110fe1f3242ec53515891f1e5e18d708f6318b44e2473985c62c247c846bb8d4a46f41438b7c8bab10641fd45cd952234dc0e3806307f116c60f383230b332f84641456d933238944e344ad9eea227a1e4c9c90792271a0c4c0d504ae12b4043859d073a045c7cc8e91098a141c1a18349097a112c0ce836d0311141e08b839d045d12b612b80d50e52421c86084958d3a01f2217c39b1e510cee35884130c2d08be042822e86732dfc00842bf8dda30943864257803a15bc06a80f30f8e00645bf80110b16166408b817102de158c1a490730a0e32041a5821d03360674340861d07fe106415f8eed10ca3eb412b8495109628ba15fcfb704ae27e45038a1d1f721ce416c881909d5095e7db8be7111e2b7465387ab0df908c627589b4845f384c1a4421585120a1430c416185160a3c30c40f3893a128430b401d803a0354079872f0d3e12ac1e586cf0d8e098c80a85d502c2151a0b1c83f0bf60afc3b640f3803a035439782150f8e005400c8b7f0022045c25e86e50dc614dc11780f3083218745eb819d068e0d240b183270baa157477642158e5e222c26184bd042908b611886750cb108563718537083105160ce8618803b03540a287c716fe0074043835d03da0eaa00ec01d01aa1f1c5bf8019028a0ddc23990bf022e12f410a833b07fe106421781430ada0ce4776836b04ae12b4153822d0c2a1b2a116c34b1f6e1864340819f059a08b44fc8a07143a3ee44e1897b0a9a037c5fe8b9c8adb00541a3819b1e2601848088c028287219409e81bd0ada050c803442f802a0c948c5433b9f6e062c1968617148618743408199033a0d1c1a5836d119a08b44fc8a1d11be24847dc89c3145e265451289230a9a0bfc37e85dd1096220c44483c10e9e1ec454483b6845b3edc387888f15ba329a10ac7c7028a42fc06a8473097a045c00e8fb716fe00641bb844b068e0874116819b033a187430c84190d020854153833b0e722924387888f15ba10d46038d108677180435b833a842b1864340861d07fe3edc7d682150e72125438785cd111e198c2ee9074842b186430e86030c0210bc35d821488973354601821980c2334a00ec7c701aa05141bb8ba90d2a08e456688b10c32196408890bf039e07843308671068e0d2c25e801d13f228744d689c3144a2174154854d14fe311200ecaa30896007427f86e905ee1bb437d8219110622245ea874f0b6229a200ec6ed0df608644418fb118821f145ea84d1099e29a42b98941120a26d400e899e94d329a44dc4aa3a0761bb437e82192142220c5ea857314d333c44d14a4994ca26e44c589a31d9a1c3a24ac49514291ce64d68a2f144a177439c48b188a21aa454748a38936125c5ec4893845a0d1a21ad0a114d10cee37286e30032005419d8327148607840dc84350429219e26184c50ba511ce1fd8079149218620e0c6f30c8a224c6214145897a131406a8145010e022434f835d0132185c2098083152607840f6819d193a0d24088834b07fe070463a866114b6433c7db8fe7194e220c43e8c41155e2afc2398867114627f44ef89b918f225c2451c54d1746133c1f189da90cf27ac4f78ae51365051626280d50f8e2dfc28380110d2a045c12d8343069206744338061028a300a433c375031338a407a818902e51f1e26280d50986174a33fc3d3007d174e01e803f0c3917364fa8a19140642044df89a9183225da1f3c9f107ce28522e3c013002200fc2e2444b889626722e2cf8d19c5141e30c81eb033a41fc03e449593fe28944dd8573092913e61918c82892b2af479c447393fe28947d884ea87f718745dd861681e7106452180f28677106419d8a908797126c24b861686bb186424f861c867745e430e413d8a8e) (ReplayFast.packedGroup 6 0x29522cbc3031cf90f760948c4483cb28f443a8c2f10da2b7456383030dde07947a685710aea0ad41598a4b0e6e09c41f083dd06c6438224acc2716951186352872688bf15d4753429182523ca435982910c310ea64e389b306a20c0c51e82b11d224534436434f8f9a331a197c34f076e090c1974129896e166c2ce81290752125406a43a98b3a166c094801114fe003c3ff87dd005e44342cb8f7b096e46742b78c2d08be027486d846106e63ccc1bec3a906fa200a230c4b7233a02742808011001e00fc01c8a3d10da21ac43a8ac7155230bc40290b10b6e0f6459091ba86fb0aac2808e1716ce0c3c1a6886d10d621d443b837d1d2e2b1c5898aa9185e1d3c1628e1109d602f420487cf01ca0dec3bc8edb08c128e66e48acf1979117e094859b0b3a12520f2c6ef0a020c0c58d8b9b147a2e44436886b10ea2c1c5638add155230bc63f880504e236842db80c708be0d8c6894129825207948de483980661f3a0f2c4b701aa16742cd8472825312dc2cb8a3303ca15bc09488390282182c1cf8a391402272481d86f11736267c3158f77130d28e625b8597146607942b78129107205045ca860b05b609b46018a3919261b7c18785c112e20ea462f4c93896e15bc2cb826d025220e451981e50282182c16d8b95180628e4436886b15ba2aa470880d70c56371c688898a9473273451c862316ce18ac4e789991056260251cc9cd20a62c6c49a88f910da21ac43a8ea5158e2aa4617840909a238448a98a389807285c8338b1b12e92e5625b856f0b2e04a441c81410c160e7c4f789f30c4618ac4f889850ce23ddc72f896b133a128c5ca81811f15182e31d8c070c1622f689988bd1369182e13687451912324c01b8409080e300c36f860b061e317a601c86d10d621d45638add14ae30bc57690e71805324e75284eb0dbe20641818add16f932268ab8c27917a26f23a2c9cd11f224d44e89053135e28f443688751d4a2b1c6178409080a20148a985b70e8a338c6134c0793d6271c4d983510de240dc1818a3d056222e4436886b10ee2b743df8a5715521d3c58f8331066633e40c88d9104dd300e7988b7da1421b3251ccda10f9d079625b8597146604a435788390ade079450d89f713aa1534366887d1bba2df20f2c12911160ffc0f286af1072165c2b784b71d4a1b7c181861903de28e25becaa914ae28144e084eb06f20ffc493902d039e349c4c9471d860633e2094c59b096e1a9409480d5237a1ca414882870dc6187c5be843116ed04a62cb856f096e3b0409481410e3a27f481d8b1b12d91c767608597096e04a40a08a330ade1c7415e8c03180e30942e08c5f12e2178c1d489d298bf17044b8880312cd30962e08974980f0af466e886d10d621d47528add155230bc8ab8e1121ce301c50c89d30752200a603c40708122b1c576803715ba09b42f187d70152301c2a6880504e2338c2a68ce122a61d941b18758980f27348958f15056e0f842aa909a9807337445f893d120227bc4fa8fc513e6271c12e8bf58dbe28d618d896a84bb21b44358b0715ba2aa463f8f150cd2199c3ac87d709d60ae415b825c8e3b12dc76085970252050451986a50ade108c0f18d051d660bdc51b871d2285078e436886b15ba455c0f18a1913a63b5c4d441e399ba178c0f1854d20bd152e31189ce83c7268c88889cc825304a420f85971d8212dc519826d0ade078c48e8959145a286c5028a2913ee178c2a686ef0a9626ac51a8a231e7a220c4438c41155e30bc68484eb0b6e454c2048c928a9715345148a0512b2247446d8b8d1106221c557876d185e152c27541e3896e04a476085971466078c5008a0320761bbc5cd899f146a14fe31189fe83c712dc09485971d8228cc352856f0a7e131451a8bf508f2078c5e14bf594aa09b4436886b10ea2b745548c2f09d62d2c2048c2515ba2b1c3778623142a3ebc1f0880504e2454c67183631bf52d2e8198c5e94ab27cc31189f0946b16742cd886510a2300c416453f896e165c7608a330b3a166c2b784230a7e341475982f7146e1c741d9453f896e15bc2cb8a331d82108c094841f04da21b44358875158e2aa46178aed09d6384470090e70a7e153440285b70b72338c23f84a9029a29522a5c40708120abc1568b430e6a454c0bd88070a963bda29fcadd142e28644d18a65080e29446ff82470cd2199c15782ad14b9108e45f893d120227bc4fa8fc513e626741b0830f16ce1bbc660886b160e19a43338aa918fe1d643b584eb055e0ab412ec4070e6904a676084b70b2e04a40a08bf5096e15bc2cb8ec1146a04a40a08c891812097475982f71ac23f7a12ec86d10d62b74554913b22ae3cec7374129896e3b042cb8a3304da15bc603825d11b624745168a1b140a28a44f3854d21621bbc40c8aaf15ba20d437f915306c604a212ecec10b2e2fd46038a35073612dc2cb8ec11466166c2b78c0908463acc17b8d61194a2d2c1a0834901023bb429f8d330cf60fbc12e4ca594660a2c5f98bc2884721b44358875158e2b745548c2f1fb639bc275854d100a1bbc37d85b709a2338c21186690745301e25b8ec11d9928d62cb8ec1096e28cc2b78a350282322466e8ca717ea431c83890330a9a10142f19109106d28d676085970ade12dc7668a35145a286c5028a2913ce42cc858854d194a09c251ac5971d82))) (q (ReplayFast.packedGroup 6 0x22e25b8a33000e27dc50d854d135628b43778b8d110631046c38a050a9e1f1485981290522031c41991530fc21f344ac891d11b61a7475e872713823f941bb82a919e2353476d818d011615c46b940c7945a1bbc25b89f70a9a2b1c56e84d1171a1bfc37d86cd016e26ac1a58ba913aa0b5c0a181bd1fc636ba003c4b7018e0794003913311062c1c005c5c112d9001e063825d03ca002c25b8a330522078c21c8583000e188c2e0862b12e60f744b040078b0611f436f8cdd05b612dc4698915142e419c8ab89d105b2170418c888310fa2064419898f1882454c74a84cf016e064c7dd8a1f0ed618bc1ef82b9056e001c39e87f90efa102c07284ee887328cc36f82f7092a160c6b086b105da10e417746b187423dbc00786848b071b7c2e09116892b309431185c112e5078e0f280c704ba002c25b886d03c62b748ab891f05b215341ee862b13150b6625b8add123e337416c912a88ef180c0de8fe287bb0c7c23b425d80160a4434e81290e4e0e8403e861903da3f8a0f2c0c719ba12dc51988bf127a24044f789eb13ea271c0f289f31f8a0f742a88553146a0d4436f8cc104ba19a47128e7c87bb1b344418b0717e9079625b89c706a227bc094869d0e4e0ddc454896a818f002c16d84b7052204a475e83990d3a1a8c1b98507022e050c1a4844b06da066c0ce88cd17e60c7c23c400b896e28cc063800b03ca41c44df89d31b822d7a0f2c60b1466039c3bc81e52142200c4d741e5892a29fa073c9c7206e0f72005c0c7096e28cc14887070016230c4a0890513d627f481d89b51406280451e83030dde178c436886b10ea21dc56e8ed314ae30bc3a7827107c21bec1a583630cc2199c3ae80510eb21dec41781431ef611f435181e50eca160c1c081d71636039c17341e582f62eac73d85be8287045c1ce83428017031c25b8a33001607940a189b9137e1bbc16c886d1785050e25b8a33018e002c0f283031d6621b44358875158e2aa46178a4f028615344028b9107b202dc8828495144e18ac4c8859b1352070c303867b200d166e2a68e9a892b0c0c7598bad10d9050e759886d158e12dc50c8a650286130c7f181bd1522180c43283d91c0a401a0a1c291025212dc8868507022e00640de81431521079624a81e50677188c4dd41e5892a3eec25b83031d6621b4439886b158e2b744228a5715522bb452786290c46288450a894d1f5e1bbc13881e507c21bec1b1833a8847049c5ca400b896e04a44f789f313660c0c51e88750f0a166c3158629130a2764358882d06ee3f8c0dc8423133a21944b59007016e002a211c9f50dde27bc15e83611cfa108a416c6a30e4d1ac61488129096e16cc8ce8507022e0d0c0a18cd5027910d637782710df6454c1b18d7c8677199c3ae81d707021a1c47140c7896e28cc1488129018e3374358860b0d3a1c9c1bb8e5707ba0cec4368d8b15ba0b6409e854922550cee36f88670c32078418340c7896e28cc14881290d3a1c9c1ce80c713d627f481d89b514063dec51e86ef10da2e6c56e899f1e7a27fc12cc0991805031e094869d0e4e0e741bb84b714660a445a5807d0676031c04c861904b2073c51b8eb310da21ac52b84350daa1bbc17089be886b2b741bb8b671f5610d2063c69d02521c9c1bb80c7137e1f2c4bb40c785221a740948727073a01f406389bb0c6225fc4168eae818f1bbc14881290e4e0e7403e847d06ee0c0c51e87cb117221b44358877158e2b7452b8aa90e9e2bb48758c270a9a3cf422f82711d2a2e6c37d83630cce1d0c6fd8775018e038415a8e22984f2854318898b105a3f8a601c33b04b12e5656e8ac71a1219e41ef87430eba1dd45d082e314f203840634b6785b2268a12cc4b704b12d2e094869d0e4e0e741bb84b7052226cc2d98a3d10d6295c5a589f10c6218bc4c289d91fc607847a54b4b8d3a12dc04c86190676073c678899d04b32a440de8866847b096411e4b21860225e2567ca3718aa3d3253fca17139a178c37b82b106063d32471c61305c2101c5d044098812238a532ca1714ca26e44d185e314fb0aa47a64a4f806e00cc2778904917b1d9439a80e100b120b60f0835c8f67002c4b546b393ce0f8c511446193de293c50a4291896e0a4406a86b302522a1a148c12908c20e7c14884b713ee286c2a6812908c20e6c4ea86cd11121d3c66989c08f13188c50a460b946622f21eeccdd117e24f44e389f513660d4451e82b1060621b443588b919821efc52b86670cd20ccc3c482e2852312dc094829107ba12f451986a50f6622f2148c129096e1394148860b188a05023a2c1bd10591cde51686ef0bc615344ac891d11b6288c5d48f3d22ce220c15a82b3155e0f0422f87691686238a305c4e5052212dc519812907ba182c39b86a50f663224197854d0e8a200e6e18bc28f9f20143388a7c8e8b1a943d98c8909ca09b445b88f9126a26bc3a28a3d0ae215d44368769158e20141ec87cf1bde274a3e7ca3d10da2b1c402854d0bc6079478b8dfe865f27344dc82b1147a0de44368dff229a2862053c0a7065d1cde27288bf127a24044f789f3138e1bc435287b3206e26cc51e8351060639f460385e304b9182e148812907ba139425b8a330e6e1a943d987790c16322431189cf142a26ec378835106060de473e47799b16125431190030dbd1cde148859b896e) (q (ReplayFast.packedGroup 6 0xb8a15ccc8b0dbd08964488b071d65002e4fc91831449001e25b800b01aa001c2c48b08844319d447786c88017001c2c4800b044a44f20a5c1c50c0104f66a1805714710486574892c80170894860800a80e7052c0908d9a801712f400582b91b5e089468a89d5044227041588a05145a0aec5148dff069d002e11290c1097a0dcc66e82250572002c50182fd13a608844df82b1096e27d428289551232235c003858922c60de451e88b910da21ac56e87bf14ae2aa43668b1f0e3e1554039869d144d039e4b38c0d1331002e1b98cdd044a12dc15c82bb00160884799919d0026015c6a180111ef6027455e82f105ee3d341558dc9063e192a005c4b701ce27ac4e48a01136a0ac46ff886d0015039e00385890e4612dc073850506fa1a0466e83771cae04f44d789bd06a2178c5678eaf05ba3d8c66042dd8cc21c24676413d8a0a0c0c51e886d10e621ac43b8ac715ba211452b8aa90e9e2d9470090eb067604f42f182dd1bfd04f656e80070b1233744e890f90562152409e917286fb001c2c4871e8577089415d40e79916039a1b9c4bd06e6089415c8d1521820bf21b9c2b9044a0aec68a90c10dde12dc04e8f7b233a0dcc009800f0022178c28283030ffe1f740178a3d1e9a21b456e833b1742101c75b80df1a490cee37783e1065e330437d83630aaa1d72197c6670cd21d7216ec5051742238c20382dd1d6d0bf6009800f0022218216cc18307790aee003858918790ae60038589044a0a46352871e84bb403465b425986a23302112c72d000d01ce2828f4d0bca179c0638073150108862ce8c5683f71a948a14129847e3eb4267880d1882295c44191331e2a1bec88a8f05135d001e0948007096e2c2406a41d593fa26e450c8971142a0ac437b878d0bba393a0a0c9eb138e26cc64c88b522b5046e3db84ee81c319f436540a7a24e25ac28b897080fb07845aa4007897a12dc00381fb014e050435381d5000e07ec09484b7014e05047cc83770d4e2754502829100fa2704158914d069d029e0fd8007096e28cc14880a70d5a11440708deb03aa13147b58cd10236198411082250dbe21b456e8f150a95089617b8cde8443448460e411b88a21ab4043865f229e1e1c262901102350756228822081c3029c00381fb1fe2372a053c1290522001c053807d05b612dc0fd8c2b06ee130c7e483a11ef63ccc8ce800f221a027437887ff0fba00bc1a8837d1cfa0bdc34240a7800e038425b81fb0c7628cc305825903aa322412e8225096e029c17b8a3706063584757425d8d2e0cba112c9cd135e28f44368ac70f9d075600381fb01c20a4435386710acd03860948291000e038403e8c2b07423fa2070c4b703f6001c31d82251466182c644878904b2152c05383030675029e36f886d10d621dc5638add0f7e295c554874f15da2df4527840908be0ac41bc8c6321d6049c17181d703aa292c070878b014e35ca12cc9ef180e271c4d990370de20d442cb4225896e07ec0038a3302523e6435383770752182c30c81cf044a0af412c8bc310da21ac56e8a570e3a2df212cc9cd116e23e449a9053135e273c51e830310da21ac43b8b91158e295c3a784231009089662a8a370dbe21b44358add14ae29a4170854d0d9a26ba111c19d03e1046e08d8fc28443223432f889d0c31087e4f7899d1bc625aa03ecf990d4e0e8403e41fb800e0a440fd821f180107ee0038291044207ec10f82ba84430b6c1cc8dcb18ce0dca0fdc00703f6087e356845117fd07ee0fd839d096e0a440038a331d02003c0098011221a436c1ce84b70b6628f44368ac7100a0f64181837710ee1d3c093886b14ae2e44007801100261ffc01787dd0b362e546f78a6e83f704a4615800683cb18ac4c241e38bba050e17e8a7c8247073c30c40c78eba1d6439d88bd01c2388a045c105066d001e1488129096e001c0458a290282031c4e08ebd0d4636bc0f181170896050a063c4b71466022c00389f70522286c50280c7103228a42048a2d0bc6050442088330f9a1bbc2a68959123a236c09189ab03ca17b40fd88831882133c1ec88510bfe180c33d874483f7178c377854d0dfe1bec1f0843506c6199c1c081d70d0e29843098809108e101425486390b6e0bfc27482e683cb28b42f186ef0a9a247446d8a230e6e3cf43438883110a31041e0884f099e20044838a8a83c728b437784b713ee286c2a68291025236bc2838117073a050c1a4834b06da08740cd8271110a1c9c427868104c223345d44123971a0aa472c408b82520a4425b8a33000e286c06387cd145a1bbc4fb854d03ca0ddc04582bd03c627541a886cd110621f462087d509a2133c1ec8123074236bc23b83a11e921aca091ca05123a236c4e0878d05620ccc1988d5f0246028c1128d1683c7022c09481e506ee12dc5198007140a286c4fb854d0522031c41991530fc20e641ce89c11b5e11f40fd8b2103c507ee34e825883c728b4377854d12b2247446d8a2317523cf42ee8883110a0f04620884f10021da426781271a12241c3ae821f0c99022e09481e506ee182425b8a33000e281450d89f70a9a0a44063883322a61f843e68a2d0dde256448e88db13562e34441887d18821f143ea854f1b0e022c4ea81e3074243346d78223044a088423e8d7283cb1a7439341e3855627047f2911118c60de42ee85eb03f5) (ReplayFast.packedGroup 6 0x172c0b9413b99f2403c17340d3815a034c09d8172825302bc39786e317be14dc09442319416198c507421191f627ea0a3c9b319320b9a094ca0b1a922622084cbeb139d02be0578019037a18040a386170d6e1b8c08485370a662a42084c1470c2e1a740578d61064200640de86010d6e08c437184ff0ce23edc340867b0b06233433082f72022180c26c8211021204a405b80ad060a15bc2a38cfa860b2f9c448888f0f062b742b589b30f6627aa094d007047e192c094888e84631d4456c8a90842313846bc82d7200e192c1a58210828f0ffc118872f028d08c605781bd0c0642dc5bf80190dc610b45488751092210640c3c69f1f01051e05781bd0c0219ec33886611ac20c8417b88cd16fe006439486b71f6e18640e7819d028e12d44ab4147828e03446bc82d7200e37e41a582111235051e30183d9216e2a4404c8109028e262c35889b8828f3eb40a38257200e042c6908cfd016e0cfc1bb8711112222546208783155e30bc26b82310f6607fa0a3cfad047e11dc7c3814719f23d044b241478f9a04a656e856a82130f6450e89f9078235b42a68128815f02bc00b83050e5e10c40848b2d028e185c7348cbe828f0c1439780af0d6e1a12084c0af08ca10540578465079a28ec18285ff0d6e18640f881cf0cc21ca41ff847108621cbc2f682bd0aca1ba417b8913030e00741e28109028d0f1618280af08ca0f342ff86b70c321cbc1e289b8821308fc2a6856b0d0e042444144658c2e11947364565860a1cbc0578471086214e2238c3ed081a28ec7364431897202ba182c0af15d62f7c10ac3d51cd907fe4b68bf713f9061e50989fb136e26244ee896f070a0c120a3c9e91eda270c503897b1ada0c12084cbd5155e02d44b389c518f2272205acf8719f102be85b86b3015e2bac3718e6d016a14d429b8108816b124420c80b503e20d72084c5d3216e02bc5758e6d0dca1b8c27f86b310a214e44328065085a103c2188def0c060b3405a800f03e204245aa8fb7098a42e467e8d210e0102d610a8b76815f1acc2e990b710a21cbc25d80af14b601942ff83f308e2470c33e869f0d42106440840af8e5e174c25d84c51a421acc3948cfd1e6e02cc85b80af0c2e187426c86810d4207c45738fad06ee284c3898895185e16e4781818112d502be39785d30976131469085650d661ca467e8f37016a02bc0ff86f70c2a061c7d6814706da1c9c16a83210e011c9e690856519fa061c7d68147059a1ba429c809903de1c0611f8a131e06246a0ffc72f0ba612ec2628d210d661ca467e8f37016a02cc05790b7010e021420c81ff03e22cb41908ae7085a0b4c1bb85ff069619845098711111e2b74380447793922e8c4e341ff8e5e3eb469085650e5233f44288619153e1a5435b86010bfe0f6421681ff0dd20b340a390b902ea08fc2dc847710691c7604482a68def18641ae86a1001d1afe30b869f07f51ace26085d28d0f26e44e189651b9e26ba19fc36d067d1a162ff86a115d20f3430e81f1165a12fc34344d98c2e1a7c30e8bbb0d3a1a0444589fd143a07fc26c89b915d607b435b85ff20561a1c1ec832109fe1a140758ba715ce405c4488c4109b627bc26785491f963482343c3f107da14e226cc6170d3a28747198465131618740e78681070a0bfc4b880df221e1c3a232cbdf0d6e2ba21e2c1cf13fa0b6c00c83cd081a104c51d85ff1a66262c0f88a5b05fe09b410a8b770e5228741c283c509b20b9a1e2ca1d070a38d408f82ff13be27f44a4890d11961f345ea8ac70fc622447878ae315f631f467e8a4b096e29844f78d2d040107fe371872f1c6a2cb44dc86e912e227f406f8bd1143a0e1417b86810d6e1afc387889117aa2abc17381cf03a217fc30e83ff079a31d427783f51f590746371872f1c6a2cb44dc86e912e227f406f8bd1143a0e14562898b1292243446582f7142a1a1c340869503fe1c3c50c8891111e198c2ee8bd515ba2c040e081d114f2438c5db813108ca0f1415a8a5c8d0f1b8c39786e9158a262c59689b917a20bdc34386b19c6a25c44fe80df143a0e144a4890d11963eb44f78bb30fc6220c4488f0f15c62bec63e8cfd0312273489583510aaa159a343ce35137225c44fe80df143a0e1430c81cf05ce2f544488bcc83ff38d434086950e1e286444886630bba20fc5ea85fb03fe0b9a33ec6190d9608540f84675864a3d5416980cf007d19361b08ebe8c7318e44dc464b987240a43874639932e25946f289ae8c371bcc507460b870a26da2f5c0d5142516ce0cc8d1c883b110c25a84bb0d7a39a420e45a787ea14d427180b70c06068416545a38f8a27e45c582ab0b3b0f044eb459b96de0a7405f8a608a2b14544ef851d12e1165e2f587d68b130d8459c45838796115a2b3c3b707720a6c865454f82de141a2a5c86d111e1c545188fef0dbd10f620683ed087914fe29f8a008a0f168c00385a6892b348426844779882133a22fc29b06f6369a225c4b90976218a21cc7c7138510de1538283050e0d02205c4350bfe0224144840b0d8d10d62ff8ccf0da2102e21b8d3288131ba41918a1304ae35b419289ad138627e44bd89d7069a29c425e8a068783062450943a98c36134a1bec91b15e241821b9c0d513950d3e1b083851cee375c76588888677001c4e542dd861a0e144ad82bb97aa375a0a6c14f029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6044bd896b1d0a259c1e580ab1efa079c1d88269072e0e9c6a143cb83da08b65f082ec815702ac44f8ae7016e0ddc29d4217803a1394374801b0a7202bc27f8ff9007a20d44198c4115ba1b3410b8a2513f2275c5e584d1145e02dc34a8e71045a0b542d8901c842f20c455f883315ba1bb437f8b2f06960ddc1688c831c522b9c0cc80aa83eb07d410b897b10be27e210bc6ed09b21204346896a83eb28744b88e3513de07d4571401b8dd213fc7fc803d003a02bc294842d003626e450a8a1d12e238d44fe838501be0c0410b8ec515c6198c4488a190d2a2eca10bc9fd1c6a25c450e89b919fa108c24984cd0c8644aa00dcaf9008e0f2c10b86e90a523fe400e85cb19fa006c2b9844a8b9710b4374852909fe3fe401e801d0b9617bc4e18bf912f517be00e803d1ff21ba427f8529085a172c57c80470796085c37685ef0b7219d44478add0dfe0d2c0c082d3019e355a33acb2f096e182a2f7c6ed007a02bc419883115ba2afc8468b2f17961bfc840834b111612e433a45cb940e26d40ff86ed16462b8a216c5b10797007425b8a090db602bc00e803d0dd23fe457c8529096e0f2c67e8f3509fe433c21685b90acb06044b7442d906a20c43c18abf0e220ddc7148ae703da035c44f80b70b950f2e2168a08847f26e44b8878d1399034e59d83cb128d00f611f84b701a60c84057823f0aca2294596852915f23fe400e8f3519fa27ec50985ef17c207b425c803c8bdf2cb427f83211c522b9c0f680d7113e02dc2e5877f157e2aa438684f10d02326a2e5c96f13120c5c63b45658b62034a28ac4c310ce07b468e423f803a034c19081351a4102ae44f80ab0959034e00e80d3158a08fc29484e1897a3482232c4c3098a174c0f08d1c847f007411f8465214108fe057801d01a61834270823f0a2a06246904515958a13fc192885d008e085c2b2851512de130c26288588acb006c4fd4515889615cc26cc4d9090108fe057801d01a6183419284e1047e217428a8047042d08fe2a6823e8a2b2b1427f860d0a2a281c4bd87c713ad14566ac88ad0a2a27242b984d915c914564568f5115ca2fec3c644e1958a13fc4dc8a1d12e238d44fe8423137225c44fe8a1d14120e1471a8a15099a1f345ea87bf11221c3c5718681092622c44e686610df2198c15883311ba62862266ca090f1a2fc44e684939bf20622211c0df06020e144108aaf0fa62244173870f0207073c340861881a702bc21180d302062f42218ca871f020e7424985068207001c36d886f0206282a069c42301a6074400e8431099a3cd467e8a13136e27ec4b7860b0e22143426cc891155e2fc2266c4b7084511de30b86bd088110c625a842283a302bc25a81d081a7108c069843109ba0b5a232c4b7136d10c621185290a6a02bc25c8430885b33f421644319a3a24dc0cc825f04ce31d473640d3884614d429480af01a61b8421882cf04ca227c49b846180323472218c42301a61b8426e82d4885b284c4db896f0c160c0421640d386961b9417b84230a6a14a427f801d015e12dc25c8df901a6222c21889b9142a28644b88a4913f910c629486db1426182c216c4ff10de284c4db89fb12de262447d80411e0e06046464423803a055c1e4c0071a4105ce0038a0882af05cc0ab83c91e6a284c4b78903003a348405789b7008a27b41c281810a320f9c57d870f1212231c50589451312108c2df883310762b743a786fb0cf20ef433582750999108e2518c131a910f9e448888f112a225c6208add185e1d3c3b783e10df616e42df9105077a118c5df85770af21d644848bb513110f2625e817283ab25ac4fc89331b9e271a0abc01d015e05cc27288cb121a252450e898b12e226e44f78a151c660c041c283c903122734158835103aa15541f387d90fc622441998f0f12362bec0ab856687cf26e44b88301142a2f545dc81cf153218cc4ef41d593720ac41808e3303aa3a14831888309162f5475c8cb11dc90f2600e8a08874b27bc2308515099d075689586fb1796198450c869500521864111865882e700740ea897103aa25b40b9818903aa3cd44bd89b7003a348405782bd15ca0e14448888f112e31045ea874f1f5a23a449288a712d625cc48184cf08461342182c9f1179627d20eac173031202bc79a801d1a4233f40ea82159f5a06042dc8831157e08545038ae3136908560c08fad0b7220c455f883315ba20d462083e717f223d445989311366270c5798d090cf23a7459741d5803a05cc0c3c189141105ce057801d047e061c0b9897b12ce398c4b64187815e00744c589b9139a075448186950d6105ce11f8fad078a05cc1f381871386275c485854d1ae20ac42f787e0830f08fc4568573165e22444478aaf15ba0f2476f8b7c82e740ec50389c91206373a094c8fb09dd007600e872f15d62f7c00c8214820718cc4c4401d8e5e1b8c29b8bdf153a034c00e8c150e5e2bac5ef8a9d0dc614dc0698e6c81eb0d1c1a081691d9d034e20c84910112061a00ec01d0e5e2f7c5758e6c803b222c39786e505ee1b8c2998aeb153a02bc00a80f50c2e1874340869d0d3e2eec0e781290b1600741d280d305ae0d2c7ec858302e6040c18283c59ada3e1c8144305860a0f144e18eab135d0f167db813b0f9a2b743df91451782273a182cfb7124633b409d8bd51122192a0b9c58b0a8e) (ReplayFast.packedGroup 6 0x4c008800f05aa1bb44358abf002600440078d4300ae2b8c388886906ee0bd2266c2f510d112b601c8daf07962b041dd42d58ae60b5221fc0391b5e0f2c1dd44198e1e34a46c94039807212d426640398022004c007803f007210648dd8431221a10fc7408f7b095a3d747c281c91a4912b621f8e811ef60044009800f007e00e420c91bb0862443443884ad1a49133620c91bb0022004c007803f007210c46a18057153214bc06a84fd17a21692256c4950847108c7c2449581be30d452f8aa0883334940088013001e00fc35f809d083212d47bd8e8708463e1420c843f1d02004c008800f0ffe1f7401781c9221a1cbc29986eb064a3724249c2a905b907262b981c8887f106421f84778e5e2aea21fc4231a4a44340c08419096a3dec6a18057153e37241868f850dda0bd41bb8b2f1a523e4220cc0110026003c01f85c5083110c629b8e46885b0e1417c82a90b11108e0038c588833035462c43cb89fe0044009800f007e00e420a809d083236bc31186290795106627f80110026003c01f8039083246ec2118be5096a10648dd84ff0022004c007803f00721104258910d1ef614346924423883246ec27f80110026003c01f8039088212c4886843f082a350c1fa8bd101aa21c42d2850109fa3dea20cc4ff0dc6349439785232219105600785c68797452c8dd843f08820fd425888710a2e44321ddc0130022003c36f8a3d06320c3c09e8868874b1a0430f43058bd21f5a16acc3f1ef509a6192801a842f14ac58741ff8606358a0fac54d13f1075600d832102ad074679f8cf4830f01142214185947e10540f3835d16663cb42e98c8119ca332a09fce45010e33dc2e785d7027e06120b9c945000e2572055c573007b270c00389b6804f0074055802702e62872013c01b064a0c8400e80270ade2c246fc8156804f02ac00d83250642061c0138157096a281a013c18703aa00f405780070e5207444fd8a0b004e2f2c50741d197a213fc33241878156061c0e841d5815607464bd800712dd061e28684e50156006c1928321007a00740c085b910662b743668187138626bc394869d210e10c43904187906a2abc2868bf0826b248c07ac007046102ae00d832506420074057870702ae03d409a8187015627fc4b989bb0393143426c41358e0e37e2055c0f500360c94190870702ae1bb401e8187015625944da81810a1a16e4419883115ba2afc5e581c881571c1c00d8321030e03d4192815701561bb417b803d003a2fa437f8bcb0696072444888950f062f5461781d10d2a18640e78135078a04ea09ac5350dc6006c75d832105ee007425d813483a3459450188ff12ed04d630c8477081a45e416b80b701a207d409a41c98e221c3448d908906ee1a0454984b9097623920c3c01b064a0c8438384b502ad03d600d832506421c1c0ab80ab0a6a0742055c03d00360c84192870702ae02ac25b801d0976061c5bf80190e0e12d46fc8d1d033a072404384190c2e1a0407a834b057d07260ce83ab193a0d241b6811c830f006c19083250e0e055c25c85d2826b280c4bb850d228102ae00d832506421c1c0ab84b70e0e006c190832502ae0bdc01e801d015e12d438383c50dda33f448d8891111e225c56e874f0dfe406c88a90f7225a3bd434a851101be2eca00dc01d1ff202ac0c3813519fa284c4b7801b139504d625e8134803702bc00d803d0d9a22243a7887d157e220c620835106fe3fe40c3801d0dd20724297804703aa13fc0c08ddb1ae20eec14c81ff13762fb44d841ff970a260c4c68569187202dc340889f03da18620eac9f9138e07544b586cd06fe0d446e7818111120c5c3a789850776079c78641359ff2007405580af007a1ba400d8187039204d42b989d70d9a2b743e681fe826b0074374801b1ff202bc01e81870392281c4e4896d1b9e0c0409a89b483ff02bc00e803d0dd23fe400d80ab030e07242b9897b13ae1e3409a89c2839344ac4418bd5141207244fe8135047d0726620852f0749061e055801b1ff21ba401e801d015e062467e852f042e3cd411886fb110620fc62089ed13ba282c4b78a0f0ad20f8c2ee80b7179e17ea055c0af00361ba427f803d003a02ac0c389ef13d625ac0c085b910662b7410b8304830f3fe401e801d03922874851801d0036061a0e4c03d0dd23fe400d84ff039225ec0c085b910662b74366859c8393007401e86e909fe07245638c411066220c5338da3015e007401e86e9003602ac27f818903fe08c410bc4f511150856797865683ff2b1c41981fe8393007401e86e9003602ac37684ff039208540c48495016e0b4c1a58c1f03fd085674289c8839302bc00e803d0dd2006c37684ff0a5e085426b81c9016e223c56e86ff06960b4a10ac215031227741f18a0a842b08541f189690cca44ea10ac9730cca40220e4c4d7016e1c441bb81c912362b9c6418e2911ee2e1c25641c986ee062416982d50c160dac64183cb039107d64458695159a19fc53640ab89ca02bc00d86e909fe3fe401e801d0a7207d405589b9143a3a144e683cb042a220c6208aaf1cc213b405b80d7164a227a10acff9003a28740578a15007a299c5e58661143200a434a8e71174e0262055c0af003a00f47fc86e909fe006c0fa84e50156270c4b286ed042902ae057801d007a3fe437484ff0036139429c82170b72)) (q (ReplayFast.packedGroup 6 0x2872087c10f00fd1c666b080cd05a51b9e0dc902e8d67141458c8eb28d5341cc7c18a8e8d0b1414579464d8aaa0d8443b874f10da2c4c58390f10eca2efc3c9803f0305150e2828ac91d6513f603986a901310aee15d8cf085ff0bfc15481ad09e7375c1b0884c88e705c423944bf8342388220dca171af62872204c4d70c3d0b768aa8965061a265a135c3851359095e4dc80ab815626d20e5c4b7001712f420d80d5000e095c1a78409008e002c0b1c32303ce38845c2846104be072a005cc55001622fc49e890113f227ac4b5826b1339002e00589ad1332258c3ff899f14ea265a005c3c502c6275c4bd800b140e2db44e1416398aa058c45f893d120227ac4b5826b85ba26ca0b1cc5504d6058c06184bf19da19320b1c8e9124a229c4bb896912e6375c2c485dd0cc60f8c0b144bf86c2030c5c5815f0c9a1f14501863f1391102620d8409000e095c1a79147097d083e30c820f0d9d12fe6b7891f110621f455f90270bba198c25f8c2309e627f4626899e89e72afc620876d22123b8c2b99102897f25ac4b3897120d2258a204c00704ae102429b90a4893f14dc204441b84d2035220bc537008d0d3e66d80071f6d0ba61ce807284770aa4185834e813b2a7404e84b5097a28244f689a11a4208ec4bd8d6b166e351a11dc9a1189a25ba078c0f11546258a078c30d062e25f204ec4bf0982105c2a18729047614b42c7809d0e3e03c47e4849f05d103c62c780f11ba23fc420d42e989fa0ba4373423b898212f425a84170a861ca42d08fc91fa21b8c2798aef047628322d0c59f1509150e2d0859f0a8508ee6908c550ff2417c43e823b141d16862a185a1237a01ca11ac4c1046a1aca20bc4170e521a1227ac10b0691105e26088230e32105c5a684f4882f3f2420b8bd889eb208c38c8c4f09ea185a411c4c116563f242a284c11862290a40fc0d513d9204e1bc86e09023021c04286b49013189c506480386fe272a073c9af01ce271a3ffcd83134903ae03985070d4a2a1a01dc0eb00751fe67b08a0e886b0a4c14286c8881710d420586008fbb2644331898c8fb328940038a0a8f9f312c61d8c5300e51ece4cf89a10ae6001c4d64791952613023c4c01922c11e1e1f780648efb05c4283440b88161de612f82a6819b033403f47459706343239bc42b1f4d16662c985988e4f128428345998b2a01ca24ec49d02de01ca225c1e70b320bdc191897b08960bd406b8a310c3a18641ff84d701de281c389c5131d6d046e08d879088971b0c2cc8323146228944d684d9145e17740f383770c3a186463989d71fc20d34155876d0ed61f643e08331174a38c410e81a113f2067c225459983ce1662361c1e7063e2f847be421b861a3bcc7b283230e5e27a40238a1d06c2060410d8a251fba13645c28a2f05322edc40983be84373bcc1918f65008e1c4c10d86c30c011c4e0dc844a879f17fc3008e5510f60f3c24d86588e0303fc08080a101950d761ae861d1a3a3fac5bc46998d321a6c03942d5810e0b5237bc8fb12be26da370c2b11c9e33e235ec65909361972359c4bf097a11be32c865f08de1152260c4c1097e01fa358c17100e51a861b08f1e8d1b0d1c1a0816907551a1659587231ea619fe2d0807285f70aa417d467d86422364042816d03e638a233ac239068d1996347838d0e1d190e3968f088bdf12ec25c807f0baf0fd47ab45d39d5a28144bc851113cd171e26285c712f212ec25c84b500fe38540de8dbb13cd171e2e384c48b9718042ff81c507ee01922e3c4bb097212d403f8ead037a36ea262c4ff2016171c26284bf098201fc2e581bd14862c9c30080450d7211022e5c4ff2016171c26284c1097e01fc5f2861d03c20112053c0a72045171e8058411098b3e4c4bc89f70a3a279a094c4c5098601fa040cd010e1901fe03f808081072aa409440818106020403945c59c3207844338a128b4b190c78a459d839e38622b4c3bb12f514ee512862f13d1148e44e8e1889b3079c70c44d78d421a7c03944cd800e27ea256c5dd0bb625dc8838974887f23044e84423857e28c20d3c007142104b64e482b1136900360d38003001a0b0c0968da4882b0e7c1d08dfd00e5003e2d0859f001d0f5638682810e210f2e0398593188d0eee28986de85fb0e8403942f39136262216ac089075509762868bf8837f34741ea861c813b163c12e4073801e105404e40578cd20d9c651402f8aaa004e3338a66801f003c65e80390c5636ba008c5311c8d003e21180130022003c6a18057077600ba01fc82308d21d642ac82511e3d00be0098011001e00bc3ee87ff007236bc21f8b07027a1c1c01f8073075504f61878dd680e707e409e403f807236bc256803f013a1a3c376843f10d62afc57d871110ee1d3c52b886d0f7e0b541e580130022003c3ff87dd005e0bcc7408303037e2094158835107260ee4199873f09ae01ca0dfc0391b5e10fc58380130022003c3ff87dd005e0bcc74083031bae37242568681099a0bf40df881f21ca01847d244d79552295c53c80df056a0acc5a184ee85e710fc58380130022003c3ff87dd005e350c02b82f305ee0c7c6eb8dc8899b10fc4358abf099a3ac401f809c899b004c008800f1a86015c1ddc377070a133201fc43f10d62afc0088013001e00fc02b805d05fa187c3408c4285ab00e46d783cb0776) (q (ReplayFast.packedGroup 6 0x1fa20fbc01103ee33b418186ed05d622e41d842eb802233b418182eb11222c1c2f983b18776170445984b511610a7e14f83bc85d700440fb86ed08862bec175806700d22302175c01103ee33b418183b1147a0bac43b874f1df90ec600881f718d21a041d88843164e22cc28985f285d7110c376847516a229843ca87590f8600446768ae303ee2bec6348303147a21ac43b8a570e9e0bac038827f04ea041c1de818301be15fa175c0110dda07dc57d8443118222341754475802233b423a8a3d10d62afc07a892309020baa23ac5250be5110e3358667144110ce2c6859100e510c65ec84c087fb079c30f42eb85d622ca1d8c5270be50bae25e82308023004420f8515046100464218b5d002105261dd85f28023052400841798a1632ca0a4c4c3046100460088bd7025208c2008c84302da22cc0a4877d0fba17cc00888d70a1a0bac5d483bb10d621d45838abf185e08c40038923116a18c40bc42eb91ae1b041d8872482cb12dc1184011829201142f9866109620bac0088ba91bee14dc397847700e6110c0b2847507f900462b784b1002205b445981490efa198421886c70e5a0eec4918fb710d62afc388837705ea08c40f7858b00e50bae2588149008a17cc1ff801102da22cc3be866105d62ea421886c70d961cb414c83bb124621dc3a78433116214c4254837719020bbc17a832b03de01fc8c082a689530ef411881750ab61742219c3bb10ee1d3c2898eb70d66030406e857b113e23041c383bd076e03dc37c8b90886300440b688b302921df4340869d0c2a248c7db82f506ee2b0c1dd42eb896214dc3978477086500460b688b302921df4330801107fe10342f9804505d62ea43608725086237dc29b84b10e5e11dc24e843388862a542e7443191ae0ec647b810904620dc625b818885d7035c389401182da05243be86bf008a185c30e869d05d617cc06b88b3076210c4008805b175222c41b883d90a86152482682308763248c46b88b50a1a2fbc36f823117522be4254416d88222f5c260414982922904459414996661a747db89230d0219841d8814902da0c8c5d4831f0e4a17cc17b851307762e6c435887508d22afc3c2870f0e1a0ddc1c3857b114a230406b8a72876305b419181e7074e01cc26b82a30d961b247ca84b10e62141c7ad416d83ce0e9c64183b102da01cc26b82871baa3b6421986ca91c7238c36f48f98d92333c35a48f7846223dc15e85ab000e054a331ca1f0cc6289a47bc1cb046123be11884a9800e03540ea81890016054c08441799442199c33486ef129a233c63f80510eb2202c0bc84a9090604d20bcc94d122228842de81790462001c4918c33168d165e159859691cb290c26048e3863617ca46bcc851429230645e8a210cda298a45ec6690cc637ea45ac4e50ae632147d8453d8afa14f2459ca030cc627fa458c9f50cc627c2421c9e50cc627823d8c4c901aa08c23bec7dd062e17ca392ccff134917ce4bb866312e502c62cc8724802f220c58386df1421005600b81670029005e0588167002d15b62828a3c897f0e1409e43738be63a0a19dc4990ef904264b3810915361ec2084c10912ce14dc3d841098ada271c1b9833b12ce011c421801d0a5a26644e48e3d102a1f24458810920ba1a8425f80e691630cec421801d13320dcc4b3856d138e14b44e48e3d1882220c40a87c9114e41743508703115306843d5484392ce1ec64e688a70ada271c1b9833b004e46a44cc47a5834236ea360c32100350dce1b989c70adb12dc4e544db8332071a1b9c4c920a20cec4e6801d06e50156269805501f90dce4e6914706e602744e44373a28e132419d89cb000e275c28a856c86770dcc19d898113a21ec419d88a90a6a2aac1fa804508861b0459e433b867612d44e4433b8676136c1928999135e259c45b893511f2124c3d244db867626bc3728adb13921ca439789d71162273219dcb4106463d9419d8533139a14a44e489d70ae627444e2840509fe22a442189d30ce2136c2ff4843992a2244557884309e22c5c58548a9867622a2456c7291de522a645489af115a27244eb8373116e24d447c88b3139a14cc397906d0dd6259c1928493133122ce45488ad13ae26bc4e488b18392259a454c9d106e6273c4548535230d22b625a837291532d0483648a79216001c47948a583ce0bd2245c48b04ea1d923f8c3e90fe212a2060c55701822e4244fceb310da2b742aa854308ce299a44dc3e1005e1d6474e8c330e1d21c63478870911b0e2463d4871870e1c3a2bcc57911ba16e2434c5990e451e9619d89d683b71e940ed44278842109c26743e78dda0f9a2b3c3170acd219e6ad8d5086fb242c1be42bb85f20aea39cc2a90e7100e6067803890c714045694471803211c2430c1c9142502d616d80b482af09a40ab46658dea1992350c30d0d41145625e851488cb12f423248598512384a426cb03146508be089822e89771a5453641d584d2075208ec6a70cad033e25c811c80ff033c03f4113822601fa076c0ed00fd046608c807e823b12ec03f40b3816601fa04fc09f00fd005e00b811c802b005408e4847931e18d44f1483b8c562622416c94b12dd09ae1358996807317341e88d36801f003c6858038904b042c83943cb98760e841e5419f837a067a357c72b0e461c84357859890473c5482947f983ea) (ReplayFast.packedGroup 6 0xaac1ab82c915ba1bc437f812f125611a401085c901d61b843eb8003062a02e448e8a231cd643f2001c6f105561f5c56e892b002218ec589835705921bfc09784690042172410d80eb0dc21efc15e8003144624445128855062640641248b1f1a06136419b8a1f0146179c2f2873d0e821e3c3da808a80072b7437883570dfe04bc495846900421b843df82ab1c5a38ac3a187610f1e1dd43da800304522b74378824712561efc15580bd0fae04140aa843881170e341c78197011510e686688bb0e56065a10dc21b000e03ac5898add125619845058a110872363c54b4439800e0c544b7421b800e03ac5898add142224ac2fa8ba481d710e410d8add125600443df826f0cc203aa24cc2511efe1b72075c1410e522bbc34b872106ee05c4866821d0cb6126425a80ea887310e40068a1284df10e40068a1308722b740a0826e8873086c0068b1306ae001c1a984b713f2001c01c844b138630344bd4353896e035210dc353000e003431c8dbf07f6281c58983570556170c2998a1d12f610e4003821b0071170e71889f886a72b742e18353136e003431c8a1302822824690852913f611ce3e3896e81e703cc2394353801a284c0a08729115a1b9417b8a09060b2c4c54b81a110520d5c1558ab10dc22b743788b8d131224244b78a0f125632d42348f47060a0d4a31ccb1315ba1ba417b892b11522a5a198c331066e05546a942f386ae0aac1628a97057a23246a2909284df34842e1400d8f7e2b7466c837f0cc2433410e863f0bda00443d883a1103e12dc31f800d0bda2c4c179400d896a11dc56e8cd90cc21efc1bf90cd043a18fc2f6801107421c1c15e832d19fa27ec53b88970e9e00347b28fc70c4a4642006c63f15ba33641558b130de20d5c00682f71c3a1f5a006ca77112e1d3c4488aaf0f062b7466c86610f7e0dfc866821d0c7e17b400887b106ae2edc73b88bb024a11a41558b1f0dc22c4c15e832d0dd213fc8d986391b322fc46c8800d04dd1ec65898357055613245c5896f0742035231fcadd1cee1efc1bf88bb024a3364234866105562c7c3708b130c7e2ac454b87610342214c337863b0efb1804008463f95ba39dc66c830d0f7e0dfc45d812508d243341558b1f0de20d5c73a88530cde18fc320876c8e5701c408247258c46254a370c6e1127a1c4e25b89448dc32c4c492835705562e2a36ec5f11c1d1b6600389088da318ac4ca46bf807226541898a308d5f0c544bd467f8a2e2e6a270c74d09810f0615b876a807335e41e08039135a02bc2f5403980720d846bc87f901ba2e342708882878319fc01c8d7907823fd233fc0271c85198e0c48671206217fa06ec0dd121517ce0ea85ea8973060418b80fe807311dc39786e30bd626548a389e912f601042968a0709fe27e40ea89ad219e030c188835d1a6a0f6402a80df138607b401c449b8972033c11c84550d7a17ca22ac6590cba126c22a45f3843217561a08397072a01ca2d1c089010a16a206ec1891e69036606e80d9149913862d1897a882b105427c44ad895a1862217c089010a141c21744ad87ea033c0cc8602888722345528f1c88330e240bb8f9087f714a429684e087431a5432c42e98bda33a431185c51455084e1b38dab1c710326185829b070e1a2c20c40038192000c6d84165880a1444677416182c23b0c36541358b3204d20a0cad707f600741fd82130e5605041cf83a10b322ca403941418baa0fec883834f05d2042410983770d3a3fe430c82f7039e05044b28973095a1b820a0c007136e084c1fd869d0c2e0ffc7fc82f70baa0ba462a9107069e04241bb852d0a6613fc0a08443069a29c40b24443933e1ffc06f84428bab0fec17482130a5a14dc39586e51fe20c9c34e8b550c2e0834266cfeb0c050fee296800713f6084c1fd839f074201cc3958ef309561a8c7c043fb800e26dc0038a0d0a6e001c4ee84050a5a13fc00383fb05d2042400388210fa613321fdc21109dd0ba6109839d073601cc39585991509084e10982e883d70d742e88089010a07ac2ea87f307f51746697835c88871b6408d87d307fe325a174c6af000e283c221800705d22832221c72b15c10ba608481650d5e0d3c299872b000e178c174844305ee0c844d082ab22220d343e082c50b4325bc06189ec88871cac37242e98bc6001c17484430db21f4c4db8109099b1e344b7444382123154158860d12fd0ba63728109000e0bdc2f189b703a6204a109c72b210e21a20b2c52d0999058e3608162827f1a8c09ac2e90e450046008816481eb12c429b86d10dd6084c09f401181ea2ea400887b081eb03d409a4149871232b207ac0f50dda05244358abf10e221cc422886d0ece00447dd8b510886188c510894d1f8219a47588c9518720e242d087591182389c3d68485208a2c2a2d0c6ed029221b456e83e102cb0594458429f91ba0a7a0a4c149116217042f9414991c61b740a48f508a8b0e24725451598921bfa007c729210e168400744a98b3e19fa0fbc5611d45072e25886d081eb198c008c23103ee2ea428a84a90e5e235c07a8923002233b42f981c9116614a437481cb004e0c9a28ac1f7175212a439788ee895307dc5d484a903ee2ea400882bd0462072c2a244a9804e1c920fbc1f702691206396847598ba0ec62cc871e83ef07dc2f942eb86ca31a40ee88970256)))) (q (q (ReplayFast.packedGroup 6 0x7441b08935125a070c068900682430c4404b81cf011e24c40e68093012204844ae833106ee0ef43f18bd518ca0b22090c00f12520c4c09043318e5a10d4434402d8d021ae401685d90ade13fc55c870c85bf073416f86df0a3e2492189c097039e023c49881f3070a430c3f142df862221dc3a7886b14ae025c0e7808f1262073463281f305bd0c464a48173039a07cc3f18b071b2d0b7e4ae82c9826a24d20f9c08f126207340498091070a0ef204bc0971272003c494862912a211944a24097812e25440f9894905922a644a042c98a160b22104c95d05be298a0f9c04b00d60134034804900ce003c494809712a2386453181f312ba082434082df811e24c40e6838521d634a46214209801e24a404b895103e6257404789311f2a25041c287cb124907ce258872d0d3a316c1d8409783e625240b9808f12620734035806900ce0134024804b070a43ac3f187df160e2afc6b18b35127a25546f8809683e712c40e6800f125207cc3f187e10fbe2f545838add157e1b7c27f820912ba1cb462d81350b3224d440785ce8413188c4a6808f1262003c4948385166a31a44aa860f0ce233c409041358e5a120462e86a3026907ce0478931039a024c04883bd19ea0ddc1c2893512ba1cb462e8868811f082449681cd03e61b7c43b874f011d0b2613381cd1951099e2b9817284930c7c0e18b968413012c026806700d201ac024800f12520f746fd8725001e1b0c49441f3924a147c2898f511279073618d892482ab1bcc38840978c4637ea007c06700d2012c0358049009a025c4a9800f0c562562047c3612331003e00783171249003e0aa892d00ce01a4025806b0092013404b895303f2023c8cc90eb06960d441bb8935039a24c41c2895d001e050439487230e42158c39341cd978e38a40cc81f301120a2c2ea408f82aa24b40338069009601ac024804d012e254c049808f0fc61f7c3f387a9157e30bc3168627127225348a381cd17a225741248b2d034224c40e982088493019c034804b00d60124026809712a620a45318197166a24c20e6c9490122025427f82670a6a0f242df419786423baa0aac06700d2012c0358049009a025c4a981550c4e37ea0aac19712aa0d8418591990fc22b743f187c500ce01a4025806b0092013404b895310520684161862d0daa24e40aa8b8c832f0d8418591990fc22b743f187c500ce01a4025806b0092013404b89530dde0d5445e8b8d02aa18b449c41558a92451c2d380d51a41025e025806b009a01a40248067012e37ec0aa819700960134033806900d6012404b8a63117a065c1a7802706aa24b204bc2c912b202bc4968313071a0b244ac8313062206840e680af125a025c12482de862702bc185892c85bf25240e6895d015e24b40cb834f127207e4049808f012208240e7861906ba18741ff82df09fe099c2948835127a24943c18e0285bf1a04057892d011e025437186b70bfe0d841ec91990fc61f843ef87fb15ba2afc2148cc51ced09264ae87a7001a092449a42c99b2a025e04b83110c3a06641644097882225042068311032e07e416f8959069e451c057894905d224f404b86191a6a06642fe87371c0e071a04bc54d0a021a0434e809712b90ba655584ad0d6e2cf216fc713127a0c4416f82e912590b7e20889410a0a0ffc18881a10126023c189833110e621ac3a58abf1552082427781cf01ae18645aa868112ba31a41bb82df05ea24c2198c79912490c460cb834f062224b4025806b009a01a4024806714c60cc41aa438d811e02448a38477124a24e449e80c30a3a04043c086e1126a06244a2435586c20c2c19bc8c523310cc6035806900ce013402486610c0222f2188c311004e2562188c04b009a019c034806b00920cc419b80b70622023c0488eeb05ee1b7c43a87850202249219bc925063a0c440cb804b00d60134034804900ce298c37782d706963304330877c866318c46fd43118db618c42e3894c84cf13fc4a4895d207a44142b983fb1281065e0cb8267129a19c430082e9837a0b26094894484cf05540138196839b1c1c0b94197832e0734414894c839b24b470c81cf039a0d843a587e506164662124c371128907360d68093011e08241888924832f07e443d8197039a099c1d042298ce20e820cbc1f910f637bc2fe83a082ab18c44ac412f8af627ea092ce9f0b71041650e851713f1028e1748a248073049401c8105093e028a092c0a30e5e1b9401c8ef31386028c4bd81050dc614b450380df13f227a417b8325135a0aa41b08424820b11dc051cd79020a028c01c41058be626b2051c0a3138627e450e82bd10f1028e2d885ea800703ac15e821b024a28c405181530b562c4c1ab82ab0d7e0b1400189950346352c7a2892100461b8456e86f112561bfc234812f0e86215441381050ab217a48da40a382aa07e40514155843604940758a3116262b7437883570dfe1abc1aa412595ba24ac37883570dfe11a4001825100461b843df82ab06fe433445d81250ec2214c3eb82510be2190433741058de21fda051c6f105561b84001802315ba0d5c37f892b08d212643eb408b92de3a5c4f6400396260aac1ab82c900421b843df8add0de224ac37f8469025e000c2f6808b0e8621543c787d70c820cc2045c2ab15ba086c07587bf163e022c5898ba481170dfc51840039626) (ReplayFast.packedGroup 6 0x20cc0c089ed1aba117c4408dd90b7a21bc29a84a5062507460a0867103a21f3c19d8aee83a319c44db82910d2e0742148c9fb02822824326871f0e461ab4148839d08e60422326c67102820cee34b833a8c8327ec5048aab13da25bc7d6885e86771c8419d86568b67026c4d044b98b661802074c181062e12e407481008c7f1ca4575463980a21fd2283c7fd0399025e4cb8097133d0a46283829100e5184606784b503da06fa259cd0d218a1c7425945f387ee17ca303c9df0c5a285a230c1e108c1038602f8eef01c10bf61cf82fc8bfb2d6c26b8ddd00e516ee0e1831f0b7517ce33d86068be325d42898a008bd725cc28989fe8bb304c41c645cf80221bea2e4c0ff0e210a3633486670399069e0d38fb280f301cc03c828d033d170e4308a088b4f37bc505459b941a2e4c4ee44f1847e27f221fc43f14010d7e1af8b6085f30be42148bd509e116460af89a08b130b7c0e644bf8c5a2772007c00f10a9007600e800f097d036600e800f01b1159e00e800f1d11158e007801d0c99122e007801d09150bfe007801d05fd0aee00e800f057513ce007801d09e508ee00e800f047514e600e800f113506a6007801d035104f6007801d027914d6007859a8a5700740078e5a8753003c00e83a8885b0074007842c8a5300740078588807f003c01f451d803a003c2b34493801e0074249450d801e40e2063c01d001e031a197c00f065d142600788388a03007400791b489f300743f744f1803a003c30844e7803a003c5b544ad803a3e6a24fc01d001e43c224cc01d17b91206007801d0e7d119600e800f1d391106007801d21bd10e6007801d171110a6007801d1bad109600e800f186510560078efa87c7003c00e893e8583007400782c08793007473c43b1801e389a1d0c00f003a219a1c7c00f003a34621c6c00f1b690d5600e800f1afd0cde00e800f15690cc600e873a863b007439a4313803a003c5254311803a003c3b442df801e00743b242c9803a003c3af4077803a003c03b4267801e1d0a10bc00f0ec1014600780508413003c3ae41f3801e29820e6c00f0eb103fe00e8d0e81df007439940b1801e00743ad40978392258a04ac97d01d62a0a049c4a10b5101be41186fa80db2e746a040558d2e30ec1e580b0807b40d44ea4035922e28aa019cd3b131500c6376803c803b015400e891d012624540188033120201bc47688e90a3e0c6c36f886b10ea2aa43c2809501fa01b405b88f1006a23d40f38193164a2444077809711fa135c7ca4035803a247436c8921120223a428f831b0dbe21ac52b8035006603fa090c59109ad03fe1c28106812f0074317891c80df007448e863511fa01bc0fc8901012624544748045039a1704486886b09622aa404a84110a56110204ac01d123a24142828a4e8123135c7b9406f803a247418e88e880db007448e80310066147c70440378822239200ec06d121a00745548095120a024401b4055896e242200ec77f012a241402a88f5003a243403788e8806f00cc01b84f10ae6025a037c03100660604180850d01fd007602a88f50126245404a85ab02822484037801d11e101be00783850f821f7c43e8035006622645ed8e7719b20aa417c836100ce1f440958efd08d20b143db8db50996293a02ac05511fa451c03789010efe024c48a805511fa0254482803100662434280812111e223a425c88ed082a0752090c06f12021dfc019812080df1dfc02a88fd012a241401880331eca23b4474806d121a143425c406d80aa451c47e4055812e003c04a890500aa024c48a8477121a1424037806d0066226401b85730dda13c440c8aaf15ba20d44488d39168e07cc488802718fe23c47168a6106c2215c5db869283e7024c48a80af11e203ac104810880ab23a420f809500aa0bdc37486e50e5e14e202ac095120a24042818093122a015448881f3006200cc06180fd0efe2aa47004055812a2414480850301262454018803307c6015406188f10c6609a4476420986e224220f9c0af11e10746390871f1f9a12a20e6c031006614940c08b110dbd05ce30081a10135048648788e8812f1b6449040938126241404ac4bd1211024e4848093123a001c49084e5006a00cc01b84b7120214145278eb70c56188c40e88ed1222211458589190ce22ba418788f0812718241a940918a1a23a2047cb77050e2b82035c9fb1b6627b2034c7b31345013604280870baa1a32025ca5304ae1c32024c603079a2a42021c5551a0d007e007801f0eae010a007c04912b2003c1a98944801f003c494804912b2012c134892c8097003c494804912b201a449883230dca1cbc0248959001e24a40348931168213fc026894102e61bb44a4804b06ee13e2034c173009a2504048838500ce037c492406785f21ce2026c4bd1289012e048809504ce332459740498622012c026806700d201ac02481211bf618bc49c84b1011e24c40e680930412025c4ae872d026a1b1c49a866103a1025e025804d00ce01a40358049024237ec31189510c5e24e404b81cf011e24c40e681f3070a1bb43f187df17aa2c1c55f82e70dbe2b8c06b856f09ce085c4a0420980960134033806900d601240908dfb0c462544340869d0d2a0822090c08f126207340078929012601ac0348067009a012402582df127a048433086710cf6296c53186ef066e)) (q (ReplayFast.packedGroup 6 0x21dc3a78a1307123cd44358abf11ba0ef438888750f0a25bc103815081eb011c50883190dbe3cd42d58a1310d62afc4fd80f5090221c41c38a0d0e1e1a045938d3c81eb011c50883190dbe21b456e8f35142621ac55f88c714ee1c4438683d513960ddc34080f51342046c22c802f1dda283c64884c082370ddc79a8a13008e284436f886d15ba231c2328363198219a43c88a0e81eb1b7c4368add07c22e6c2b18cd881e70d8c5df8cc081e33acc4358abf111a21b456e83e10a0a2bcc5838b9b027a33641c385628193188c505409d88ea3cd2023c047131202745058627141a046c04e804700ce2624505863313ba1ca44b78f5d15b205044268d21019227b2033c0671412011c4c4809d141618cc0b740679e6a16ac02380f10212019c0a940f180721b6c04e8a0b015e27b4023898900ce26840d6836101e603c450782310bba2edc02288830c6620fc4ee886f0bf61b8c1ec841c81e7027450580471312231c4db860b05fd03c603389a106c200e404e8a0b015e27b4023898912de12d44fd8d2b06ee189c50686951526033a033c02700cd02be01c84c90b56348405789b7013a282c0238989118e08ec4d08157101102be2d584c912de146469080c913420c8400d8067808e262404e88091415011e0788a0d00ce02bc6908141007227b404e8269134225bc07983fb0a6e27ec023816302be26da079c0f1141a09a44d08067015e3484397814100722d0409f89b681e3019c0578d21028200e44f688c70e5e2f7c4b789a1018603c44fd83fb0dd60c8c07940f180ce02bc690814100721cbc5ef89a10c12139407889dd0a6e03d4375866106461bda078c09d0c4a282a033c96f013a282c0978aab13ba2e6409780f117be16c44d08751136e27ec1088181039200e47508066825f0274505816b13420c940978b9902d609a44d0416b81e216ac25a89fb02d628342d889b70e52170a0b5c4b513f6027450588c70e5200e424989b70646189409740f3885a26da078c477141102be05789ed01e225bc77987510dc626dc4fd85330b8628243e380f30ade0972078c0f1134202bc4f687290e5e00e450483611cee221c4448c2f0e9e25bc0c08cd70c160c8c5a08adb09fe33f42dc412f8db621bc37440f1815e27b442e80f113b902be4b780af1342183405789a1025e2774562852f0a6e33f479a8a09167e0c945fe8833181d04be05789a101e302745058269173102be46380c3015e13fc28c8a09028200e42168b41136d032606180c9110639dc01c814114122e3436a882c8193310426840af8186134440a8c410f92220c73b83610072303445689b6813b032404e872900710276064872f025e03c405782e91342184404e40f1825e25bc078816b0e0e28340a98109131226840cb81a9141e07443308cd910fa2afc6fc8c9483a328340788989167a12fa0d4c6710935065e46389b70c16074c15d416b8e0e03c40b589b70b8636e20b5ca0d13121b6c596862d10dd04be383896f141206040788989062e27b46908c4d0a3226840ea8a0d025e065c0de816b064219f460888d91e5602ca0cbc0f1131225bc504870713da31344d081d5097e28320b5c9b7092a13044fd412f81e2065c414860b141e0f9c75840f1825e03c44f680c912de31343978a0881e31c1c79a896f01e20c8c5a083dd15b614cc4d089fb14120d846958377155a033a078c0f1013a04be85b89a0813b25bc4db88c7057a124c04e89fa81e3231c4b780f113420c3409789b70c160aa421684f30f4a1682097c0f1134225bc1918f65091e27b46268a0881e325bc3838f35064a2b1442e848f18223c4427f8a091a4233f41a58181184103260978a0d12de032407880390dca04fc4d08325131205ac4fd85c30c5a05be8a389dc82d703c401c80c9027e268456c87510f12130209fc96f118e124c21689fb0ea21682097c96f019203c401c86e3025e27ec0e48a090a6627b40138590825f03c4371852d14121d444f6896f0072313408dc027134103264db80f100721bb47798989118e1b943718aeb05ee13fc4b789a106c2046c504914708ee2a744ee89ed13f6010422180c9110631043c187c51c9a08046c08e1f0d420f6c0d440c981e200e44fd89ed13421b8c27f86ed1312231c66c8e7707c211a40b580c9051a04fc09782de82d717b44638a0f001e20a412084c7038d04fe37680c9051a109461b82de82371b8c27f86e505ee262407880390db6231c2d58c4d13da21bc3a889fb19fa046c66c86610815046e3768361030230842a98551110621f444387c5155e2afc6178e1f154e0f540a4894307c60c4a078c141141207441a780f10dca0bdc4b7818101e60d4408d89fb0ea227b469086ff0a2a220c1bc8c41136e3b8c31f89a0823703c40798351028228244b781810dca0bdc5e884ff03a2283c36d88c70f8e26dc779863f13122684155894b060a27b43c087e1106621bc5b788811aba117c4a180bf053a0b7c0e6828d0aa2129c72e40f38212421c09f871e81e303c40798ae081e328342b7814101e2046c56c84a90b3e1aea08dc14117a213fc4db81d1141e178c1a789fb0c822774202862d131218344d082110552046a078c56f01e204241cc8721094223441d9816f02d62d22078cef31312050450486db118e2f4431f84ff134203c41a8821b12de0aac4a587810fc2) (q (ReplayFast.packedGroup 6 0x15bc2d588c7005a272c04088031122223c44b8b0715ba1d3c13482eb06a21b3475583b70cc23bf42348299071a3b440e589dc805b01ec305802d0ade1a0438a8891160e0d72016c35300f626dc2b78681008e2844305871511222c1c44b874f111e1d9c56e87c506061284507861b005a1b7c0998a0b04622edc2ee864709ae0d2c10e8e728267011c50886090606231c2f680930b8e2682049c36105760aa4800402d8c36011c50883030e0e283435a8289051e011c50886810c4618a450589dd0396198452d8e6519b215244d0802d02660cfa03dc04714221c1c25086810ade1bb4134870d11222c1c36f84ff06ba01ec50688110d6a188c3148093141627747c48ce5096213ec076837187da10ea03dc1e700f6135a1aec69b08660a421a9c7171e6a1c5c50986810ade1c344488b07031f011c50882690dbe0a442728f51031e27b219dc2950d610c9e86e84548613284c352859884e709cc36f430589621b1a17fc27905f7191c32485e908ba1214283844885e7011c3148a1085d3011c50886350c5618c44ee8a0d0216282a172c66b03e50b8e023863514210b663148a0c859318bc4ee42c7861225ba14ec62314190a460238a1113f6046c134c04704d22842145ca09008e36dc508408f811e34fc4c442738a4e25ba045c34d05560cb40238a1104e63d440454273808e284418782730237046c36f427b9b5a25ba139c9cb000621b2137cb1b12dd093e0238a110c62188c4c484d9141906d60238a1112de17044368add158e02740d081b514a22b2c5ba41b58bda08ec04e8047142225bc2e0886d15ba0f8418d88c704de093c10b879f036a062c260426f813a06840238a110f56330204ec09d11e508ee0238a110436011c50885550476268418787530dbe119c564423b808e284411d8269863625ba11dc0471422155436689cb0dbe21b4563823b1426299c12ec467099d08ee0238a110dbe21b45638555172202dc38384591dda010c27087d8845b14142aa830f0a861b7c2338c168437220c58381fd8b8225ba0e8c0471422063e28f896e82bb038c171815d1c19061e36f886b0dda2bcc44f858881fb0aa437686df10d6295c55f8e8d10da2c4c56e87d70426091c17282e301fa25b444f8eb70762383207ec6df10ea1e144368b130552030c17d8b9101fa07f40c74139973627da085c22d030e17bc1fa8e410c06086c26d86190d020e9c43d84b5096e033c0d08b3d0cc2107c34a8a5b05d22d5419c8cdb0272138c27f85311bf2054c0e8810b068e0d241a5837710fe152a0e8c9d513ae26644e989c912ce273445b81d0827319842a4856100a604e46fc8153068e30a44eb422d8bde086c11682e90655061e59e85ef07ea3904301821b09b6186426e83f50d72061a116c22d044707b4067421b87ea1d1c06741a98d2a1b2a002c00b08ee26ca000c005000206a2107c6fb0dfe0f841298467001d075e0eb838105c1083646381f2840f231c4f6855503e5053643b874f10d6295c1c1814d0771053e1db814f077d027679a8cdb0e5a1a5c04e418f8aae15545898ac709a60b1c1628373031e0d9c76a8208840318bc50541eb84e60efa0b0c2290d2a05820efc8770e9e21ac55f886d15ba1bb423281cd03e61c3c245879505b1028618182a910da2c4c16288770e9e21ac52b8edb175e335c10480a11bd907564488897160e1d3c36f85b50771074e1fa8531096217bc0c341d18de636b418a886d10ea33040bc8add197230bc1b3868b0d12004c24c41ad90ea30bc4358abf0af105460058151103d004e2a88012832f05dc1c48bd2831311dc03340dd870a0aea06ac385136502be1988800812b0284171400b832e011c00580af0e5e3bcc04a81ad099203540c48a9b0dca042429682f701ba41740088f1511061f140e889a512fa18cc4cd41d189920aac1798c6c81bb1a5470c888b044222747288a8c801706b426480af00161cbc371852d008e0354372869511160c9c10784c30921002e04a84c9015e011c0058e2e812b011c0d684c9015e050406e803901aa0624331810903a241740e981d506ba07b469a85cd079a185c340809503be09bc54141df899222bc4cd89a9133e258c1bf8c3920c63aac8be84431122225c2aa8669155e1d3c764851c83ab2a7405741d3815e06b426480d503a22a740f541d1815e13240c4810901aa06b40a080390e5e2a7477986e503a61a040e88c3883a7186430b820d00910746448888f17aa09bc4cf89630f1a265a0d6d147015d04be15584e7061a009472488c2815f04bc05741a98c720fa20b1c621095102be02380af099203540c481d50212058c0a940af899206a405781890212035401c80dd0a9a07541be905f20ba0dfc441887d111207743e287d50e9e0b741d08d748353232c2648197134625c40978039008e06242738108832f1324033812f099207520b7c2e3177a03f2089c113068505ae0ef911a82c716c406a40eb81d6060a0abc4250399040e24182df21d103ae164879680cf04bc06a806680d30a2c111404b8f5e0c4a004c009008d005609b80148013001c01c86ed06e20424004825706a6009c03480eb0f9a223c5ed810300950026003803906e2042400483530d8209ec0344009896e16c40044151896e011a09fc371008d04be00380468237144c4b740f581ea011c50883190dbe) (ReplayFast.packedGroup 6 0xbf41dc84ab005502060388a130e5a00543914071810201c4505826900aa26dc0168047142203c4506816d13ba3b4431a886d13122b740c28a3f1f1e023a040c081141e02740238a11005a231c4fd829110da21ac56e8abf0d0a223429c83631b5103c60388a0b013a09a40238055136e00b42d58a11118e18a431589dd131203d409089fb052203c404785bb134104860388a0b008e01544db802d142225bc2e0851f10da023c0da8b130b761a844d040f5808e00b410d8a108103011c508802d043601c450586710c7602741348047005a132450888c707c2020457489a106c239dc66c8555001e09444b785a10a3e2b42040c04700aa26dc0388a0b0102283441d8a10811f21dc3a7886b157e027401683e104d213244e5880306a2023a040c6710d2a136430b8161095e0852038c09d04d2011c02a89b7142200b446380710dbe21b44358add157e020407a8a1321c61a144468539049e283a07ac047142201544db826900e21b7c4368add0bda0054396813501ea272c08dc0111e2903d61e587228103011c5088055136e27ec0408a0d02da0b22040c0470c462842038c04700aa26dc0168a110a0a146c4fd89dd02da0a7202ac081070a011c5088303005a015436f88770e9e21ac52b8abf10da2b7426485ab118e02741f08c6915c62bec047836300e2139463e889f02e2077c076c27f1dc101c60238a11005a132418180550dbe21b456e886b157e21dc3a78081070a02741f0808f06c62bec57187070b56231c4fd80f5047607340f987c30f7215fc038829e811f0ee465183b70dfe3bf410383c88103284c04089dd0e5a011c50880150c5230f4506408194261cb40238a110606015436f88770e9e21b456e8015096202041a886cd06f20ee42a4802a80ab0744016c269005a27740238a1104e609a402a8a13010221b456e809d04d20154509872d002a16ac46383510d9a3b9c07640558e0e3cd44b7808f141601544db811b13120f744d0804714220d8401689dd0b56231c29386df17363304436887708d22b74589874f02420e3402b8a0f09b20b62090c361009e05f476e8cab01760ab43dc879b0365046e0238a11005a34f2047c02d13ba011c3178a1080ab0e140238a11060600b44ee89ed118e0274047811b10da2c1c56e813d134201540998a670cc218bc0908601141504ce1b1834b13da00b44ee85ab118e176422c806501a20b5c090c047142218bc1748a0b0386262202ac04714220e14181802d13ba16ac46380ed00a9046e0238a110dbe143c7a840ed90da21dc08d8add0e9e3bf437e408f811e03b4120809d008e28441c28303005a27742d588c704e6046e43688b915ba42641c6408f808e284416d802d011e2772076c09d008e284416d802d13ba0154047c34b06c22684100805f14b607145748f4e80ab011c508838506061bfc44188890c5e18a43e28b070e9e282c50681330dbd00b64f6802d14160ba42f78988805b011c508829d13da011c508810b096a27ec02a8269013a023c26c823101da00b444140ed94a21b0c4d0408f810627b202ac9ed002a12c402a8a130e5a1a7436381f704c61b3a041c2e9131101ee17489ec80ab26dc04e8047096a27ec508860b00aa21ac55f8a570e1e1a044b782110a26041c0e78b57010501560238a11060612d408d89fa805b2c1c08d4015808e284400a89fb04d2046c2b7802d002a0154509809d011e03b450681651416168c4fd807b10da21ac56e8abf21c62b8c44683d5136e05c44f68121093a072e64080ce82e309a40238a1113f6231c28283e1030d05961348047142227ec08589ed19361aca076c047142215bc04e8055142600540b2862b01d905964db8ae311222c1c14840ed81da2684047898904d2011c5088055142600544fd856f12de0eec4358abf14ee272c2dd80c881db2624047809d04d2011c5088055142600544fd85ab118e03c44f686230bde282a047c0471422277416c80551426011c5088269002a27ec4ee850f0dbe15bc04e886b157e2b8c4db802d05c62ccc4c44055802a27ec0238a1100aa26dc181808f13ba143c36f886b155200544fd808f13ba01544db872d00f615bc5708a0d02ca25ba047c04714221cb40478598810304d44e540558e5a16542cc8593002a27ec03d802d0ade011c50883b300aa336c4e5826906a2022c4d08f7713120ba44f685051d661acc660886b07fe19845548617060a166a00ac0471422163c50986ed0ade00544db81cb15c5005613480471422163c509856f0b56231c00a89cb100629dc1a88e851d1e224444b8469160e1d3c36f83b91dfa25bc28f817d07190056219807b002a011c5088f8905ea26240f78d3e802b1634219807b005a011c50884fb09ee005404084310466282c50680ed0c5227742588370802b175400a834880f701ec0238a1102e21c6c0fe89dd011f12c462d808e83fb011c508802d00f605c438d858f13f608040238a11073e26dc181839b13960a1c8a88cdd190e277428786c90cc209620b8c04714220ddc509856f00f605c404485a90dda1c440e5c891160e13947a881fd13d901ee1bb856f0b3210cc03d8a128243282c040c047142218c4311898907fa283203dc6ed15ea0a42016c4a106760c240168989008e2844340856f0dda1c34448862b160e28340908290805b011c50883530d02))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c66d409586c2005c134804714220054504807b15aa1b7c4368add0ea6094433086d516260b1443b874f10d6295c5638f3511e6231c05080c906ee0e641ce8f9106be0edc66b89b718b205ec6508cf1012a11f40c6835505be347a064c047142209a400b807b0dbe21b456e87530cc2028479a8cdb019227ec2548c2a8193005c66d804714220054504826900f61b7c4368add0ea6107c1b08ad504a21b5458982c510ea30bc4358aa91e6a30ac2b785b709d6118c1d140a1802e336c74588f2813b0d841878b9b0dbe33042a9855110d62c1c3348abf085207cc0a48387013901ae3388b3d0cae11ac363402d993601aa00bc04714220054504896f0a4a0c6c55b8015141225bc0c0804714220c6c292802d118e2afc0a48017070e1b7c436887510ee2c1c56e8c2f0e9e2c5407982df014231fc6ec81cc802f00b44b787110e1e00545048181008e284418d8525005a231c36f8e7d002e21d443b8363185e1d3c1de8275014311045b99118812b029404a409b86fe0f241da878b03e6090c19a408386fe07542d68a76805b005401689a10136282c0c7886d15ba03243668f151a42198404180d10b95020e00a802d1342026c50580a1031e21b456e80c90d9a34840c98082819300b44d0809b1416284c050818f10da2b740238a11002a28244e5839912de006469086ff16360d2c2b78e3716623af461580ad21221d3463840af8a4a1d246b840a1803209a40238a11005a268404d8a0b002a28244f68d211ac621b456e86ff0696028405b8c1a8143011c5088269002a282428b8b90813700644f6804714220054504896f0b8221dc3a78875185e21b456e81810636145c4638d2107c203cc37d866b00a2202c317812480330064067408b815e1122016c0c9005900a60238a11002a282418785210dbe21b45898661160e283c1b0808b1396284c4638a0d00aa047401489b7088a0aa404d80a1029a09441bb8381042e07cc615831310b615bc25484a513f6100c348848c805b035c0168a0e81b70abc19840c9808e284400a8a0904f60d8450980c9141a011c508830f002a2824463886d10ee2b743a78b8d14a232d42a88669042e1eec31585650175032631d8361008e28441878055136e0324118807b1981032606480d7808e284400a8a0913da348433f40c986c2011c508830f002a282408589dd0a421b7c660886d0cc22c4c0b9409d811e15dc189408f90da21ac56e8abf01621c32016c02d019d02063348359198100660168a0f0316005450480471422231c25a8f5111d6336c13486df10da21ac56e8aa9013a154c2a8808109da13ac00c86fd14a20d8c0e682090f3a03240478a0a819320f446385dd0fae02a418e83c30bf60ba40d8408f808e284400a84b511d609a436f886d15ba00b466d801914a2268437e834b0e9a06f426f86028033231c0238a11002a28240c5802d141e3d4425a88eb19b609a404e80810dbe21ac55480190cc208c459e84b90b35020636f886d15ba15c42ba8081011d02760238a11002a12d447582690dbe21b456e802d19b6283c2e786fb04e22e34330834b13421d340de84df0c09023e36f88770e9e21b43b385530aa216bc07981cd0f5a0b7c04786f9013a0ef42458a8905f5027614082fe811f07ac73e408192760d443668f151cfa1544334837b03e60cda016c07b008e2844134802d0dbd01ee00a828a80e321ac52b886d162609a40238a1106ee1b544798399136e18ac1708989039e446c0d081b70b6500b60238a11005a283406488770e9e09a4040807106ee0054504808f00f6272a047c2391fa219c435e408180e20ddc00a8a09008e28445098f3504d212d47a888eb15ed01c60168a0d008e2844064801900e2272c6489073026e19dc19383f71bdd01c6196802d141a00545048047142209a4047886d0dbe18a4040850b0ce201c41e7408f80062684040c02d141a011c50882e90c4630644c485d7141501c67ac89dc805b00b4353807101022a3c7b58618810300b43538019092e05142374071805a1a9c30b402d802a011c5088a13005a0ddc79a826900e21b7c4358abf1bf21c42016c047142200b44db82c7142601c401689b7008e02044e58a110dbe21ac00a8a09157e2d4c7a840818d2a2a4a016ca1300e232040f682ed0102272c54982390059020617b80471422005450486df10da21dc001874f13423df44c48ddb12dd01c600a8047142212d4475405580aa15bc0b189fb008e284400a88eb04d21b7c4358aa900e2035c276407185b601542b7816313f6011c508801511d602044d0808f00e2272c1cc81ca811f011c00a8a1104d21b7c43a8c2f10d62aa44368add158e282446389ed1a4246bc771822d1c22359c3a98ceb22a603941288777039902060238a11002a01542b78a0901023484137408180e2272c1cc8f7d010501c60238a11002a01540b188eb04d21b7c43b874f141201c41bb807b9b9a25ba038c015008e284402a816311d609a436f886d15ba01c464081ed20fa153a02ac04714222d540f3898906322d540f38989002a28240238a1100aa21b46b1807a80ab2d540f6805513962b74038c0150d9a033c69040558d3a3af2016cfa10d5500ae0bb80db01f5005602a89b700e2284c09a89cb06a21cb41348047142200b400a896f0b8221b443b8add0e9e1b342a4808106ee) (ReplayFast.packedGroup 6 0x43608680148223044400a4117822e0052106c44d0029081e2c580148403161c00a41ff8b0a00520fec55f002907de2ae801483d7156c00a41e788a200520efc4530029075e2278014825304a400a41d5800e32d20e8c0070dfd00fe0038b8c80371b5c00d4021804200fa0e5c38505f106d68508686813b1bbc04e41618ce20582097c34d025d06c636982128013001c00440818dde020209cc0070271030628f80c081f33eb482c402b860200aa06cc0f901b10096012852a8047008c28641a7804a13e20d1c5eb00c1064e45580f0831f17c4033418b80e217120c4cce9002d06161e6873682ff2d94078417b861e05ea0bec547002905ee18d896282e7031c3634005800a367a0b8c005183504e6002813882cb00140d3403d800a00f20b1c0051bcd054600290ae829b00142114145800a174a0a0c005098904fe00285c6826f00145d44135800a43ba099c005211d048600290b2823b00148054119800a3fca084c005065103ee002832a81ef00144c940f5800a286a078c00511b5035e0028a2c819300144e040c7800a1cc205cc00513cd029e0028a04814700144fb40a1800a26aa04bc00512f1019e0028a2880c30014511402d805a00c625e8014805b001450d89f70a9a01c400b88db000e18ec5198a05034e00c47428019002a014c1b1802d00c2116422781cd097628a46c280671122223c20a8c4115ba083c402406782920f5416f40538a9a1bfc610888310fa06040bd8c41155e2afc57984d109da368457183d50a1100b6002854d11b642cc1b190e506ee1c444318891112a3104617880519c616dc210847f005900e600288e680630d940bf8c20804f0014053401b8bbe1784063400d800a3d8c59089c080170014516884b1445001e1a78015000e242c00681170986046411c800b0cbe23845d8865308a242fc1d5400b800e242c005800d800e242c00686ed002e04a45d8867101450036003890b001a113c22886550ca20d241a38fcd06ee0d2c7768073096e0e5c00384bd025200146bb86d50dda00c400b89f9140e26b42b6850510d62b5452b8a6a801b001c485800d0a8e04a411c865d00a619d2006c00712161aa4094400b822e1a62004c99917360062002c071027e042400d800502a6001401c800b027e042400d8009133a000c1bf87e1043d00260a885b1007212d400d800d000a04fc0848009012e02844a7401b804e0542006c005001627bc25a8005001200344488071027e006c084400d800a04fc084800d13fa2f5411f83211346000c447800900e2006e53b8038801b001400589ef003600344c58af90c0d006e0068005027e042400d8ff902a500360068005001612d44f7400d80ce0032050c003111d019e00289fd027e04241918325014208fa006c005001627bc004813f021227f40068a170dca1ba457c872909fe277c01c8a7711222abc5c9400d80e200144fe813f021200e40048a771122223c5ea8003047e1b044d14005801611dc002899d004e019a002c0b9001611dc45f818912d604fc0848141007200343f087cd06a20dfc18683b707720a6406480051682105c5f140c9861a348c07b842c8173002c23b896b001611dc09f8109130a03244ce8141007200343f0914713b20dfc1a8830b076e0a6c1dc888f10320aac45f86f108322a744f58afb09e614a42888311034602e407b84010661032601381888143268c00187cc812b066c11e404b8096089a03dc01700e3001c00a405582320052023c4b7002900a605982f48043008401182ca803304244ea4017807228c200ac0171e6a336c34b8029002e23cc79a8cdb008e284400a8a0900320e74615856f04dd00a600a807a803300a400c89ec805b07cc68d4029805a00a4039402d802e23cc79a8cdb046e0e6c4704029802e011c50880151412145c1348d6310da2b1c2678875185e21ac5548add172200b45068f3511e611f402a89fb005226dc75e856f0b6e3cec6718b711bea19e43f84029802a282413480471422358c43a8c2f0a2e454c4358a57005a283401489a1002e336c36a81d70c562624038882b141501c616f8807062600545048269008e28446b18875185e21b456e8ac70a2e3bc433c8d09024a05fc1064055802a282413480471422358c0168a0d002e3cd466d859f1ef201c4260402d802e3cd466d80151412011c50880550d4e26dc00c89ed1a4207fc4368ac7005a028404a8234814300b40238a11002e3cd402a89b7002a282400c89ed03fe21b45638d2119b61a9c479842f00e602560238a11002a282428b84cf07b22da44ee8ef10b4d00b60238a11002e3cd402a89b7002a282400c89ed03fe21ac5548cdb0d4e23cc53d839d185615bc0164029802a00a403dc0191a4100a60238a1104d2005c03d86df10d6295c4368add1e6a336c47987530cc20324050809513ba035c62c80290ade3af44db8629141a3e6408e8377092e33c40e78926805301ec0648047142200545048269002e1b7c4368add0ea602544ee836115aa1b5458982c510ea30bc37786ed1a721ef416082f30051035e03d80c9008e284400a8a0904d2005c36f886d15ba1d4c04a89dd06c21b5458982c510ea30bc4358aa9158e3cd437788f30dda29ec4fd80d70ade34e43de85b709d63cec213802881af005c79a88f3073a336c0238a111f320b62064c0171e6a)) (q (ReplayFast.packedGroup 6 0x2fe30086cb01c20a8c1418285086e02161a482ed059a38fa031c4b10bfe0f4404286cb05060a140314085851e0a4c031c2f505da018c0594029808200e401e80670cc2021405f802916c602e2014c62d01ee18042ff843503720f440144089811230e205fc287052a1b22042c05f002e001406b86f300ce01cc35a8305017202141bb81350e1e0064044c88f000602fc050408580be23e430085ff04be0a9c1e8820b037203fa02fc72d0c8607ec17e8868808304dc1378041037604a2020c661007200f409b826f0132021c0208085012a052c2ff881700be02245eb8015840e05f408687870029022604388170c2a059c1cb80890689059e103817d021a36f40b482f482970264042808716660a9c36584b1095e17fc71d814a8133135c5998ddd00e612ac3bc86ca8113059c17a4041826e19843008137007a00e433082650112010404c85fe808300f409b8265010a02540208153810e0dbc0b78374811302240b68b5b0bfa054c2ff416f826a13d20a9ce3b1fb208641f781350f1208ba0a6c2cd05dd026626b8b330c2e377404c8feb08263dc2044c1d30c21017e01c805f095600f43308137029a022434f8b330d960384153414d807207ac0b780b901e2035c02f847d00e2005c334866700ce028c03d8c410a9200140a88137007216ac0fb80dd02a6005c07880a1024205340ee83870712120416f85031b120a320b7c0d700ce01c400b80050cce19a409b803900be11f42a485ab01e2074c051815100f631040fb80dd02a60284090814d03ba0e241c384811c7a025a0a9c549038a180c80383d9016e135203dc883112209a202fc05f00f5032e1e084ac80bf054c02f8137014e028c2a4803d007207dc06e80cb1cee1b340508019038a04d480380ad04b5032e01e80d7031a15ec2be8707110621f4620816f0032054431e9111019505be0788661026a096c08b807304da08ac16f85d5051a099477680a1018a05ba0c6c7071d0a006409a825b022e01cc11582a10baa0d2c0a68681000a07bc14b405f8072017c06e4063833e1b9c07d405f80c6017c5c0416f9c3613520a9c1eb0071052e2ff8feb0c2d03760fb81fd00c9024e103820100e5013608b8342807b04dc064804d05ba01c409980d7002e00f405185ed01420aa437980f10cd2199c090842901ba10b43e28d5f031a0314280404d807201340fb81fd02960192026c04d0cc200e40498137007a3bb40a9816f0bfd065e3d6826d044d05be1f9846d07de05bc3c4805482df01c41a4817d02522bf40de8fd482a73bb419e85ff08da05f40948207040206f40ce8fd2809b198401c8093026e01c40a58153068201341a382d500f2044402a8065041a12bc1f7847a82a7052c3308093026e18042ff819b046e04443c38054829719840a58136824b0e4416f4103821a05f2065c8510141027e1e98df28127027c16e80a1019200641bc80d7026e17b400187e1111e01c406480f1002e10a475887c50125027e09b866100ff1804020c1bd025100f606480d701e219842648103017204dc09282bd125e180457483f10b9606f407b890300fe047c04f84b502e20cbc05381451dda025c3b980df003200f402080cb06f205ba092c13701420b7403d80c9055203c433083851b1e13ca081c13703a600e601c807a81ff00ec17a40398426018433080ff01421c24109803901ae011c051802700c219842ff83d9020609cc26781531019040e2a680f481ff084c06b8039008e00c405186f301ea03c405381651f5a093c0a9880d10621534637812501fe16dc6c6870d07aa040c210863d106d054e3798abf0ed618f4386412581ea03c405381650b9104060b28afe81d318b407b404b84f2012a05fc62d15d203da01cc0d7012e01c400b826301ee09d405f8101007203d40c086d501e204941c283870712199c334815301d220cc56e827108820d9411840e98302054c2df85b91aca040c2b9844106220104441877b0f0603a20a9c88f112a2b7461784410b71049615e84c9062e03d40c086d501e2199c334851506ca08240e680510ee6087c4058891112a1e0c617870100820492080c21300c2090c23480bf04ea025c13180f7062e01c436a80f501ae03c433080c70cd21be42a981cd0202019c0858601125e0962080c01703022f4c0cb838705be361425a80a6817f09d413180f700e2005c07a809703021b5c36a80d701e202840a982ad055e199c121810100ce0d846fc80be8203028415480c90426018413d8274817f0c5c3418c9517a6065c448888f112e0e1c3c187c50ece1d3c5df83bf020202fc10481cd06621eb416f8227088e193a080c101040a0b2a13dc10b0c2109d604b8071014609d40508017189a03d213ac21300c2009c051826300e203d404b81810cc209bc0e285ff07b2031c2a68d0d099e128c58e427389820592137c2130f560182131c071002e025c109806101ea198413180a3189a2ba4050426988ca3ac2131c21300c2198430081b9019d09660e284b2849f118c23484670eaa2d3c6374243804e00e625a8038847f030c04b423d842a019a11dc2d105a602b411bc3471a62025211ac085012a0132118c1570e19087e3798149084a1c3a10dc63301ed085631380f6842717b409b42118c4a02e20dac00d0369083e36b8372822b33748134015822a0052087c10f0029) (q (ReplayFast.packedGroup 6 0x417a11ec007087108ee0038f4c846b001c1f04233800e2bca118c0071cf908be00383c88457001c7694227800e0e4a112c00711b908860038ec6843f001c6604219800e2942109c0071b0908460038afa841f001c6b2420d800e1db2105c007123508260038cae840b001c63e4203800e2cba0fec007066507ee003864e83ef001c37d41e9800e191a0f3c0070c89078e00386fc83bf19b4172404f800e2b7401f8cd908d221ac55f8ec7111a21c418987eb0fda19bc02785588377198400881b98d2a06c632c82210d920a0c15341af8d2a196425883050d9621647614001808e00020cecc4d012d014e7d68052818b001c2a24053800e005c07a816500a6029a061c007148e17ea060c23d00c1006e00384cb1cb200fa000c00100620472000c00100c2006c033821100e20004050819d000e006c000806100ce176c05080c101860d9c0d782c30ed61f02061c0c10002006c03080670c4e028c0508031000e05ac00b841f00ce176c07880a70eda361444887d70ed61e0440c8841101a14f402181f3003e0c4c34783d50e1e09f4309809709d23822060c0070002018405180a101820d9c0d78e2d11061f1411f82ca8183001c00080a1055e0ab403080a30182009409080970186134c40a8c410f92220c16585f50df9030600382470aae03140608c5082d7001c1b48557018a1502060c00706d2155c268881518821f2444182cb0bf21c0a000c00100362952000c0710036000460440958222235404a40018062006c0dc81bb144a11e420f8a1f13fe14144b98de9062a0304436889f158e2b745898e4d02d617942f3800082d7001c00189cf12e627fc5898143137604a40fd816b03421a82000c1b1000106ee0dc801b0062001c08e862312ea280418a83bb10da2b1c56e81df1c9a38b40f341b9803606e20d3c8bf09b200744d9415f800e1b7c4358aa9157e14f40c34113822600744da4113800e227c342849e81fb38640f68128803701c400d40fb8672015200dc0310035017666689f0807718bc4b4401b8076006c05080a3012e005c053815f0191006e01d805d034e017401d82dd023a006c46780fd1449006e01d81130036062c673401b800e017401d82dd023a064c36f886d10d62b7452b8aa9048e38b400d80070dbe21b456e824716262b1c07d401b800e25b44b2889f01c6006c0a1405d8076044c16e811d12c6267c4cb80df1d6e1b7c1ff886b14ae09ac02e81cf020d044e0fb8113034f22fc4fc896b13d6124c4d94113800e0b7408e81a7144a28bc4bd89c30bba044a0d3c00700220b7466081930dbe0d9c4368add0b9e069c07ec97313fe26ec06f80fc834f001c0d3897712da078c4b241a78dbe21b45898ac70186134c10781e882270aa40d3403b807603c403080a10146025c00b80a709ce0064089866100521a545d881288227001c061830d06c2336475f8883055a0abc62087c51c7a39347338557004900ee0fe84d91bc2001c0fe8113023a05ec36f886d16262b745638247007628944bd80fb86c206ea01dc11d02f61b7c26c80fb10ea1e146cc8b0700da1a5430b8e191bba10340f684fd00760bbc1bb813c8227001c34a84d9023a05ec36f88750f0a366443b874f10da2b7443589a5135a26744b1899f12fa01b487183e108861a1444f81870c2e11941368e19081a147427e81ed0696044c82e41fd83ee07ec2258ce883f704740bd86df10da2b740088cd883ef001c08e817b0dbe21d43c28d9910d62afc4368add134a26a44d6899d12c6267c87184430d0a14e20f4c007034e079e06082ad055e00920d3c51f018617da045cfad0115000600081a683cb1a0430b41e1930218d44e24101839e0ffc1d240a9821208ea046c1e513e5022e37980f501e2029c0b28101011a42ec6c280a91122223c6208aaf0ece342427582610c8a101c0ca808a83bf2c4c5638c0b01862e7a0eeca19192a285a0c9c193115d05fe0bf88c2838b04cc62141bb81863d1c1d48ad083733c944d241a3833a02820cfca27140241dc1128c42833b0c3404b419b844a30e20ccc30318c9044e1cb8112831b229c446416f8dea22320b3c0e3139204b437a839281c715f40718e0c82bb0574658816682d30d0c85f8201114605f206dc2ad01b5059e03b8d54812b025408b869882a7068c36f414d943a0dfc4e6414b92f6270c4eb878d140d04365bd8a1481ff0f74067c31b12e6188c4ba40bf817218cc03040b383ae197204ac111012a2b3402a409583be195a044c1b903c2446a042c1e700bf3ba409440419f2e04a201ec461025100e603a85e3090e1214585864f04ee06441a8837f03b20c5c10183b6805304dc0148661007200f406b86670cd2010423e805f002e035c03380f10c0217fc0d083d1010a02cc63081bd01ee028431680b903a6028c03d87c50d42025a042c601010a066409440858c020bc40318129037a03ea031c1b9025100a60208039007a017c00b800501ae1bcc03386610052018c03986b50112017c00b8601012a021400c82351f4209940a68152810b021461c408980be005c1bb81350e1e0064042c88f0112000c05c80a109622ba44288c0480c7017c00b806700c60e5414382950032022405c84b10d95018e02f801700ce018c05c80890032180405f828f052602142ea40bf8bfe0f4405f84af0d8a0fe4067823303d1) (ReplayFast.packedGroup 6 0x13c0648ddd00e6028400187cd000212ac5ad8201014e416c06486191666034c30b81ed02fa104c08780e1038e2332027c1231141009e26b801900061f3400b8b27014e3dcc013401d80020024009801d006200fc01c8117000200c4085811d0dbe21b456e804b0a9203740e8834b112604a2025c117040e05f409483d710ca160c3388089035d00fe018803f007304a40238b7f007100fe5ae803e8073010401c403f867204a201cc129037e07b42e8401d803a26b44eb800310da00c42b48a06803b002400985ab000217b400e88af133200c482e837f0072132408581450dbe087c4368877048e2b743a790611dfa11a41c6403986fe267c457899d113e1414759821f10da21ac43b8247158e2b743a780391dfa003a01ccaa9157e02044cf88af133a227c132827904de061c1c780218d1631a200ec031002600242d5800120ba00740a286df043e21b44358b070cc22b745898003157e2aa48308ab3139227144b3813d0c0209a41c381a11972008476482de803b4174000810b023a1b7c4368b130006039c07e88b7138e272401c89d280130004004832d003a03c4050801700ce00c405381cb019200fc06b8029000a178c10c8883110a21f4106884f157e0ab41278269044231a4025821d06ee09041a0834902220dd201fc671012a021409a80ee803b002402380010bda007451589f911be26b41b08031140e08b42828eb304b2087c43688770aae2c4c3a7803f145e178c334832f1bfe050c3bd879d055a0abc06d84070d663adc0ad80e50d4218ac0d9403f8cc217b431d808500be42f400781d700e6090477e806506ee2094094401d8012011c00e88af133a269c018899f0a0a3acc436886b10ee2b1c56e8abf15521d3c13c826f1e32061c1b1821f0cd23bf44d483770271007602380130002013c018801d11a6289c4f98a0106c200e644f85051d66087c436886b160e19a456e826508ca04f200ec5ab0bda026c15c836110da21cc4358877160e2b1c56e8b130ece211455f874f02fe090c10c803f018a0074234808f0d06015c64a832f051a01ec10b82670c561e8c3d687bb0f2e00e40c180ba813716ac45f89eb13ea0ae41b0886d10d621dc56e8abf0e9e086401f805704423c64134846900ee0e343dd812b0c5602ea047c977001e0944350404f8012011c04a8031009e280446989f31d662c1c047404f802600040048031008e17b431d809b0b5627ac02782b88137047436f809510da2c1c563817f011f04f41bb80ee809f013c4364009808e046402380130b560024050806701460064001888f0fc20d5c15580f102d6139c1bf8c39018a0ee4108868f01d5002601880470026417400488af133a269c4cc899f06fe14147598247043e21ac43b8abf0e9e199477e815e801316ac0048003011d002682e89d1116e27244e3889f0a0a3acc0048213043e21b44358877160e155c24f8251049a2c4c55f874f01e61a840a78f1901d5023e43682b880a718ac31489828067026c1db402785020322009c013008e052200dc0530145004e00989a306c228744658047004e27bc36f8259043e21b44358877160e155c5898abf0e9e10a40628387006227f4132818705be03cc3c980210305004e0238027011e006c02380270dbe004c0638031006621b456e82190cc206e412c854d20e222fc04e40ab9ad22652009c047004e004c047c1f504b226b2009c047003600c40098033933a0eb44cf4013804e1b7c436823f160e023c01981930162004c0654033804e1b7c4358aa9157e21b456e8b33147e00cc26b8c7303a2045c586408f8dbe21b456e8b0710d613640d381930a9a044c1b381d0802706b400980ab011d02c6850801320e100ce2a69071207622fc0bc857304061a04058861702b2327a00dc0470036005c07a80a30a9a04840168005057e00c40b2401b808e041400d80bd0065006e023801b0293028400b80f5033a028a00dc0470036041650e81f5135a041412c401b83f2011c00d80bd142e268c4f788cb06c2009c36f8259043e21b4439886b10ee2c1c2aa855715ba1d9c4228abf0e9e04f400e8f19018a0ddc09c841b143207742f18057051a098c1d887a1090a2c2c0fd819103b104e604a80efa0e604a205ec001008e17b401380bd0dbe21d4617886b157e21b456e8ac7000217b42a687050ede06b40e8820f04a608d4131825d001d02f636f88770e9e21ac55f886d16262b744ce88bf13e604e410c81d504e20d8404e8f190292154416f800f0ee203cc12881811b39006e0fc8283142e268c4f788cb029a27348848529000613cc05e87e110da092c077801b0dbd0a0e01386df10da08fe56e8283050a153411f42858006271a009c86d10d62b7455f81d50025032e4d490810279004e02b801301960732141c9a313324174041823e8503416c04b420989b206c2092c42505be0e4463440cb841202c45f38c690aee0492003c007019500e600380388137001c04d408f800e023a0d6c007035909f6003859681e7001c079427b800e173a037c00700dd09e60038e9284ef001c7464275800e2d62139c0070acd09c60038b4484df001c29e426b800e110a0a4c007029109a6003888c84cb001c3424263800e14e2130c00707a9097e003864a8287001c0a14259800e2e6a127c00704c1091e00388b88487001c123423f800e)))) (q (q (ReplayFast.packedGroup 6 0x148c114405f884a31a201bc00700da000c00380310079003e0008129036e2e5a003c0710002003c258800300be011c00380370cc205040228109043e0d2c03d8c6b00fe000452d843d0e3101ee00080370cc2000c02381410dbe21ac52b805f043e3bd41e28e7f0b3a04ea01bc0010006011c0a086df10d6295c55f805f000e0424022800f035e12c401880370296219402b843d1ac2082c03280dd021e15bc2c1817c80af214400040378022087c6358057214d001e000804700be000c03d8661000e050436f821f10da21ac1a58c6b1dea2b7455f8a5703ee01fc0008549078a00dc51d813b0296073c0aa83a70ade05c440b80ad02f9001e000807b0cc2011c02f83c50006182431d8e7f0316050400386df043e097c4358ef514ae04ec13f823d040a059c4f5407b8002011c0018ae900f600440a0821f18d601fe0008003008e050436f886b14ae017c0188057029501ee00784b1000601d60d482a50d2a148c32c40079122223c5838add0dbe3c54003405f8002003c25880030066011402f816110a2219421e809116ba019422b806981ba081c081405f8002000c02381410dbe21b456e816d01fa004410f8c6b00ae3c544eb40578dbe21b4563805310d62b7478a8abf138e27244e7818d21c6013e132826280671b0c000400f80e20004001800f078a00cc02f88eb0dbe21b44358877158e2b7455f874f00a601bc02b866100d22ba42ff885110ca013c1ec80651f6a03e408f820b04220d441468257018a0492034c8eb0dbe21b456e806f0cc221ac55f805710ee1d3c1e280c70006247c34a86c9053233ca02fc0010066003c0018411164e187434081cf028206d436f886b157e295c12f80b513ad00ce0078003021612d447586df10da21ac56e8abf00ae046c00784b511d61b7c4358abf00ae21d43c28a570006042c1e2805f031613c46cc82030065017e47586df10d62afc02b886d15ba031c00181bb1e29015e4eb90490415003e00080c70006003c02b88eb0dbe21b44358ac715ba2afc037866100be247c1ee85ff10a20f646868fb50856079480b405f8d2a082202bc16d0005003e001841f021612d447586df10da21ac43a8add157e1e14617800f1b32015c80d801103c631ac0988f1513ae273482489cf21c6405c2a882610d12126202bc2231c31013e34a82290ce237bc034861f085605ca01ac9710ad625aa019c8eb0dbe21ac52b8abf10da2b7450389fd13fe26d409690ff1d32440449d838b04ee07cc1088312801f000c25a88eb0dbe21d43c28d9910d62afc4368add021625ec4b3897312e225b40b790ff220224ec07e8179039a10944bb400380e2000a003c9670a262722001c0010006013c02f800f1456275c4fc8007138618ac4ca882b145e00cc2e0897a80670ac46ff886c800f0d444fc88df145616ac16d806b145e178c0188a071d66141411d886d10e621ac10f82b715ba2114554803f051a1e843e18007080e1acc75b815b0b0201d424486130c560762007c04f006601ec4e889f3137a003c51380351402067c2b6889f0a0a038c344868b00ae02044a9403580f627441a8804f13e600cc1e2805f0b5613940ff803510fa1f7c43590f907723b4436f854902ea278c27f8f20801f000403d89d1006626f4158804f13e60f1402f85ab000617b431d882b131e003c55f8a57006a097c108815c801f2744469887d0fbe43e401f8f151e1e003a03dc033078a013c018807f00f621ac15c407f80d6000a03dcabf14ae097c758860f21a606644df4033809e01ec46989d1209e27cc1a8803114023acc44f8505160a21b4435887700ae1efc55f874f02de00ca03dc62b0062013c001806b00f6261c4c289812106066a03dc249000101ae000867100fd017e027805f13ae28743fc8dc513f1017e063804f000601ac018800111d61b7c436886b15ba2afc03790170cc21a043418115105606c2027c00300be074c7ff800100be000c0e984b5028a1b7c4358a57157e009c1ee882b078a10fc12f8eb122de434c4df804f12ed017e001805f1456275c50e807b138602bc4bd407b80020f74368405f80be01ae4e8904f142e0d4404182311d09017e00180c7096a23ac36f886b157e405c340868300d60452029c17f117d009e029884680073fec0188003143e054c81088cf139e21b4435887700ae2b7455f874f20123c547588efd001f11a400740038062188c46989d1209e28041a8800313e614147598b05043e21ac43b805703be2afc3a7822f076d000e1a88a0111a613240138975031e16ac1dd8003043e015c336866b0719015e1bf8246809f0eec52c905a807f155c1ad81d0807327cc28f8974806b27444de838b05622afc52b803504ee08441138480804f0d4450b89750106373a00ec2bd0001004e112881a800300040bd81a2800301c4000400994b6330c0324003971e0742000c0130002002400e80f10142005c0018031007e029c04b8087022e124c064813504b600e406e804a8007002400e80a10032000c00b8027006200040278087111e0aac078837f187213cc34081a1099a185a027c0190216028c0188017025e025a013c01d01420064001888f0fc20d5c155801701e2002400985ab004e013c2a481eb014605440b5837f018a364c53b84e71f22122c785404f8012135c00e80a100061f3400b8013012e) (q (ReplayFast.packedGroup 6 0x59400d8fad075e080a002c0710002002c00b80670012011c00a80d70052001400f801101720104074401f8002000c2f180a3065a005c0648133038a39941f5888f0aaa155c1598add0ece078c0f4834b06c608740e681970d190046000800b00620024023801501ae00a400b800500ce178c008886500260ddc1ca81c11cca024c222854902fa04a408880891199004e0588343022202b405a80648023000400b80f500360d2c008400980020064004806b0015004600080a30a9a15ac732888506ee213c1a0821d03d1002e000806700c208540008067002e018401880470022005406b8029000a004c05385db012e0474135821300160c4c136838701263ac473281c10252223c2a48445010e2b740be81e3015a0d2c04d400b8002028c109802901ae01842ed87db0016007413d8883110a310442780e1099d007600185550aae07ca005c0010052035c03085db21c60d8c442887d0016213c55f824503ce325422d80c28027000405185db0115004600080c10002006403380610bb6005c04b800f019200c453a80a6801f011c040800e8013000400b8029000a3aaa001c0f1000301c400f8013015600741838023001200440418025006e16ac36f88750f0a366443b874f10d6295c55f886d15ba011c3048003006200041a580e7046a078c010866902be00aa012c013003a0c1c004801101061b7c4368add003e015c02380850cc219c40fb80310069008e023801300fd007e008800900ae219403280030162007400981090046033200ec0110012011c072401180e2004c0368009031200dc0088047017a378486a8705043e1b7c01f810d069621b44358549026200c45638add157e014c00e804f06c627fc510802102bd00760048003025205a408b809080270024001801300ae018c05d809d01a6233433d8095016602b400e807d217100760098063119a000c05d867b01660274056809501a6015c00e8f97217100760018013001202ec0638083178621b44358a57157e2b1c031867b0166233405080d3013a07e41f680cb148a023c01c401380e2002402380bd006e0044009805d004e0c6c2e0803f043e21d42aa855706c61e140188d99039a007429d80270b8221ac55f886d15ba01bc02483850c5e31a4510803b13fd00760198008802700dc0088009008e02f40fc8609083e00cc0068bc3007e087c436886b10ea04c441e8add157e295c3c28d99006200d42d580390aaa0d8c02881cd003e20bc4248637002628bc4e185dd04fa08ac00e80250bf5004e6cc8a57157e01bc1c28e5318d2084402a80130afe03b416f405592ee25b401dc269084900e600680090c1225ac4fc89f513d603544d9802104d2256c0a3821100ee0acc0ed4035801a002405e8bc310ea1e146cc886b15522afc4368add043e1fe48509071006a40ec0e4826901be0d8c4f7805904c5009e01d8972801301c403d80470006023401390d500720054018811d0dbe21b4563808f0012026c06882370222015452d8c8e801300240448128811f000c018811d002a02dc056808f046e353c301408f811e002203dc039008e010401c80c701a6018c004809b0c0602dc1ec8047006204745e1886d10d62b1c55f84d301c500260018099012a002201cc0710072033c0238a551ff61b7c436886b10ea2b7455f8aa90f0a366401b8011043e00c429f826504de01ec3118a2106c6098a03dc039019e1b7c4358abf1ff6011c4368add006e00c429f8aa904de21d43c28d9900f500e6023911d0c4600e2072c0e5000500ae4b689b500560e1413940e792ee280c4df908101be00ac634810704fe08f2072c129011207b40628bd7119a02a430c809518e60d0a06dc0c70d2a05846f781850c2d00ae0bb838300560ee41a580b701b5038e4fc80d52025027603180bb0be6296c04e80b280430e1c01040e1920e079a054c117074e102483d840d00a90006054800081b705c400040d39056000203cc079000103463a68000819b1c6400040cb819a0002063c3dd000103163c48000817b050400040bb95d20002011c4710001007600e8022816b424400040b3a00e0002058ceed000102be00e8762814328ec000409d81a2000204dc2d7000102661b58000812b0db4000408f859e0002044c1bd0001021e0db800081030c7c000407b957e28044f98a270466098c334836303c5013e55f83070c6225fc4c8898721c6038c027406f957e26fc4da826504d2098a02fc661035e004200ac0150251012655f89b113b627941028265024900fe36f8adf04f500560008095002900de0008003012a04a400ac2390cea3bb433980b28007000c0068015000600cc86a40158006003400a90d50005005600080ff0005001e0e6838f00bd000e0388037000e011c0018015007e3e4c36f821f10d6295c02486df10da2b740038f1503c10126000805707ba2ba451d81c3078a296c7fe8a91009201a426b84091dea377c0e7813a807f001c037908b171d00560008037000e011c001878900f6015c3308ae90bfe3ff40428f930dbe21b443587bf157e295c00a83c5010e237c4eb8a2f13f2270c04083510cce0ac45e481fd01122b7401f408984ce45d2043c0010bfe2ba463486811cda18640c28ea903e1005602b80dd0c0217fc00a8098810b031c3a284b2810704fc000407f93b218d44c2407b80ae) (ReplayFast.packedGroup 4 0x84003888310fa22246208abf0e9e049c6348f0f02ad001e000804700e2005c00280bd0062029c04b826b0016003c07b8317003e001c00c84b1003a0f6475a840f026a103401481e306960d0c02680fa804300040058031001e12c4002801d07b23ad41ff8061008e028c1ef801f02c600a406b80a700e202f404b8017070e0084441888510fa2abc106884f046613ac277870b01b206540f4401d8002000c0238071002e001405e8031014e025c051826b001e03dc18b801f000e058c01480d705b6018400e8023004a220c4448c410e9e049c0218f0f0399009600190e3046a00bc0e640238002028c2128c69112220fc620820d0bf6134c05281a5015d0076000801f02c600a4018800f01ee025c0388017008e001405e80a3014e09ac03083870042220c43e883f188208cc2fd84cf062606ac00e40218002000c1bb804700e2005c00280bd0062029c04b80a304d6003c07b8317003e001c00c802901ae018487181e3005e11941a5847d0baa0d0c0268bc5015207bc03940078002000c01480d70146018408d837f1d56220c442887d11121a246208255157e1d3c0938043000d007e07e8004803700f400240118002005c01d81c4801700040388047014603d4016854d04f6002643e8887157e30bc0188001014603d42a68017014e))) (q (ReplayFast.packedGroup 3 0x34c0d740098006001402b886500ca001c02380c701b602445ae8069013e205c022805a800f01c40008047005a00a405180f50a9a00240fb4003800201840188003000202e400d821a800700040018031014e025c00380c901be00340388133002e011c00280bd014609ac030800b001e006400a80d702c609d415a82b3003a00940088425063a22440e083c71c15007600081330192005c441887d17aa2abc55f82e709de04040e2400f8b4a416a005c001001612c40028661026e017c00a8074800f000400780f7017e0004001801f01ae025c018800f01ee0c5c0388017008e001405e80a3014e09ac030801d07ca) (q (ReplayFast.packedGroup 1 0x1c06e80470062029c43280650012032400680970106037c00580d7005200740f18f15069600640888013009642e416a80788017001c00180050ce2) (ReplayFast.packedGroup 0 0x38804700060004062812880030004001800500ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h62 h64 h76 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z957,Z4126,Z957,Z957⟩,Z1748,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3875,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u7 Z1967 7),Z2806⟩,⟨⟨Z553,Z3957,Z553,Z553⟩,(R u32 Z1381 32),Z2224,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4034,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1539 32),(R Z2406 u45 45),Z3433⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3724,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4148,Z1013,Z1013⟩,Z1800,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1193 120),(R u71 Z2004 71),(R u120 Z2839 120)⟩,⟨⟨(R u6 Z635 6),Z3977,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,Z2240,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z845,(R Z4054 u45 45),Z845,Z845⟩,Z1579,Z2427,Z3498⟩⟩,⟨⟨⟨Z161,Z3786,Z161,Z161⟩,Z1057,(R Z1850 u116 116),Z2707⟩,⟨⟨Z434,Z3918,Z434,Z434⟩,Z1286,(R u121 (R u105 Z2106 105) 121),(R u120 Z2899 120)⟩,⟨⟨(R u70 Z676 70),Z3995,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2315 105),Z3325⟩,⟨⟨Z884,Z4074,Z884,Z884⟩,Z1640,Z2462,Z3563⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3835,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2753⟩,⟨⟨Z490,Z3938,Z490,Z490⟩,(R Z1344 u59 59),Z2158,Z3097⟩,⟨⟨(R u71 Z714 71),(R Z4015 u76 76),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 (R u32 Z1494 32) 62),Z2366,Z3378⟩,⟨⟨Z928,Z4106,Z928,Z928⟩,Z1704,(R u57 Z2497 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z4132 u45 45),Z972,Z972⟩,Z1763,Z2594⟩,⟨⟨(R u71 Z313 71),Z3879,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2820⟩,⟨⟨Z607,(R Z3961 u45 45),Z607,Z607⟩,Z1385,Z2228,Z3227⟩,⟨⟨(R (R Z791 u76 76) u96 96),(R Z4039 u45 45),(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,(R u32 Z1544 32),Z2411,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3750,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),Z4155,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1821,(R u52 Z2655 52)⟩,⟨⟨(R u1 Z382 1),(R Z3904 u76 76),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1220 57),(R Z2034 u56 56),Z2844⟩,⟨⟨(R u6 Z647 6),Z3981,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1426 u76 76) u96 96),Z2252,(R u120 Z3295 120)⟩,⟨⟨Z856,Z4058,Z856,Z856⟩,(R Z1584 u96 96),Z2434,Z3510⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3800,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R (R Z1874 u5 5) u45 45),Z2723⟩,⟨⟨Z443,(R Z3922 u45 45),Z443,Z443⟩,(R Z1294 u58 58),Z2117,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z686,Z3999,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),Z2329,Z3333⟩,⟨⟨Z894,Z4080,Z894,Z894⟩,(R u1 Z1656 1),Z2473,Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3854,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R u6 Z1925 6),(R u62 Z2762 62)⟩,⟨⟨Z500,(R Z3943 u76 76),Z500,Z500⟩,Z1354,Z2188,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z4020 u76 76),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 Z1500 62),(R Z2379 u126 126),Z3385⟩,⟨⟨Z935,Z4112,Z935,Z935⟩,Z1716,(R u57 Z2505 57),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z4137 u45 45),Z988,Z988⟩,Z1780,Z2607⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3883,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R Z2828 u56 56)⟩,⟨⟨Z616,Z3965,Z616,Z616⟩,Z1389,Z2232,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4043,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1552,Z2415,Z3467⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,Z4166,Z1039,Z1039⟩,Z1830,(R u52 Z2662 52)⟩,⟨⟨(R u65 Z405 65),Z3908,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R u120 Z2054 120),Z2849⟩,⟨⟨(R u6 Z653 6),Z3985,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1450,Z2260,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z866,Z4065,Z866,Z866⟩,(R u32 Z1593 32),Z2442,Z3521⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3811,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),Z1892,Z2729⟩,⟨⟨Z466,Z3926,Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2140 u41 41) u58 58),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u7 Z695 7),Z4003,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u62 (R u32 Z1485 32) 62),(R u62 Z2343 62),Z3341⟩,⟨⟨Z900,Z4084,Z900,Z900⟩,(R u105 (R u65 Z1675 65) 105),Z2483,Z3578⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3861,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R u70 Z1944 70),(R u120 Z2780 120)⟩,⟨⟨(R Z521 u76 76),Z3947,(R Z521 u76 76),(R Z521 u76 76)⟩,(R (R Z1372 u89 89) u123 123),(R Z2195 u59 59),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u71 Z732 71),(R Z4024 u76 76),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1530 u96 96) u126 126),Z2387,Z3412⟩,⟨⟨Z945,Z4116,Z945,Z945⟩,Z1727,Z2548,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1002 u116 116),Z4142,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1794,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3895,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u71 Z1999 71),(R u120 Z2835 120)⟩,⟨⟨Z625,Z3969,Z625,Z625⟩,(R u32 Z1393 32),Z2236,Z3246⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2421,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1840,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z424,Z3912,Z424,Z424⟩,(R u57 Z1235 57),(R u121 (R u105 Z2098 105) 121),(R u120 Z2888 120)⟩,⟨⟨(R u70 Z668 70),Z3991,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R Z2271 u76 76),Z3320⟩,⟨⟨Z875,Z4069,Z875,Z875⟩,(R (R u32 Z1610 32) u64 64),(R Z2458 u64 64),Z3546⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1089 70),Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,(R Z1321 u122 122),(R u105 Z2144 105),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z703 7),Z4009,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 Z1490 62),(R Z2351 u45 45),Z3372⟩,⟨⟨Z919,Z4102,Z919,Z919⟩,Z1693,Z2487,Z3593⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3866,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2786⟩,⟨⟨Z533,Z3951,Z533,Z533⟩,(R u32 Z1376 32),(R u105 Z2209 105),(R u62 Z3178 62)⟩,⟨⟨Z746,(R Z4029 u76 76),Z746,Z746⟩,(R u32 Z1535 32),Z2392,Z3424⟩,⟨⟨Z951,Z4122,Z951,Z951⟩,Z1741,Z2560,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z958 52),Z4127,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1751,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3876,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u7 Z1968 7),Z2817⟩,⟨⟨Z580,Z3958,Z580,Z580⟩,(R u32 Z1382 32),Z2225,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z761,Z4036,Z761,Z761⟩,(R u32 Z1540 32),(R Z2408 u45 45),Z3434⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3742,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,Z4150,Z1019,Z1019⟩,Z1801,(R u52 Z2649 52)⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 Z1196 120),Z2011,(R u120 Z2840 120)⟩,⟨⟨(R u6 Z638 6),Z3978,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,Z2241,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z847,Z4055,Z847,Z847⟩,(R Z1581 u96 96),Z2430,Z3501⟩⟩,⟨⟨⟨Z164,Z3787,Z164,Z164⟩,(R u6 Z1060 6),(R Z1851 u116 116),Z2713⟩,⟨⟨Z437,Z3919,Z437,Z437⟩,(R Z1291 u58 58),(R u121 (R u105 Z2107 105) 121),(R u120 Z2900 120)⟩,⟨⟨(R u70 Z677 70),Z3996,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),Z2317,Z3327⟩,⟨⟨Z886,Z4076,Z886,Z886⟩,(R u1 Z1644 1),Z2464,Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3837,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R u6 Z1921 6),(R u62 Z2758 62)⟩,⟨⟨Z493,Z3940,Z493,Z493⟩,(R Z1345 u59 59),(R Z2169 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),(R Z4016 u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 (R u32 Z1496 32) 62),Z2368,Z3380⟩,⟨⟨Z929,Z4107,Z929,Z929⟩,Z1707,(R u57 Z2499 57),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,(R Z4133 u45 45),Z978,Z978⟩,Z1769,(R u52 Z2597 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3880,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2821⟩,⟨⟨Z609,(R Z3962 u45 45),Z609,Z609⟩,(R u32 Z1386 32),Z2229,Z3231⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,Z1547,Z2412,Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3754,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,Z1826,(R u52 Z2656 52)⟩,⟨⟨(R u65 Z396 65),Z3905,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1223 57),(R u120 Z2045 120),Z2845⟩,⟨⟨(R u6 Z648 6),Z3982,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1427 u76 76) u96 96),Z2254,Z3296⟩,⟨⟨Z858,Z4060,Z858,Z858⟩,(R Z1585 u96 96),Z2435,Z3512⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3801,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R (R Z1876 u5 5) u45 45),Z2724⟩,⟨⟨Z446,Z3923,Z446,Z446⟩,(R Z1295 u58 58),Z2130,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u7 Z688 7),Z4000,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2340,Z3335⟩,⟨⟨Z896,(R Z4081 u45 45),Z896,Z896⟩,(R Z1661 u41 41),Z2474,Z3572⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3858,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,(R u70 Z1935 70),(R u62 Z2770 62)⟩,⟨⟨Z512,(R Z3944 u76 76),Z512,Z512⟩,Z1356,(R (R Z2191 u41 41) u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u71 Z727 71),(R Z4021 u76 76),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R Z2380 u126 126),Z3386⟩,⟨⟨Z937,Z4113,Z937,Z937⟩,Z1721,(R u57 Z2506 57),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,(R Z4139 u45 45),Z994,Z994⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3884,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R Z2829 u56 56)⟩,⟨⟨Z618,Z3966,Z618,Z618⟩,Z1390,Z2233,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z806 1),Z4045,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1553,Z2416,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1832,(R u52 Z2663 52)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3909,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u57 Z1231 57),Z2059,Z2850⟩,⟨⟨(R u70 Z661 70),Z3986,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1451,Z2261,Z3317⟩,⟨⟨Z868,Z4066,Z868,Z868⟩,(R u32 Z1599 32),Z2444,Z3522⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3816,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1077 6),Z1895,Z2736⟩,⟨⟨(R Z469 u76 76),Z3927,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2141 u41 41) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z697 7),Z4004,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R u62 Z2345 62),Z3351⟩,⟨⟨Z907,Z4085,Z907,Z907⟩,(R u65 Z1679 65),Z2484,Z3579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3862,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R u120 Z2782 120)⟩,⟨⟨(R Z522 u76 76),Z3948,(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1373 u123 123),(R u105 Z2197 105),(R u57 Z3116 57)⟩,⟨⟨Z735,(R Z4025 u76 76),Z735,Z735⟩,(R (R Z1531 u96 96) u126 126),Z2388,Z3415⟩,⟨⟨Z947,Z4117,Z947,Z947⟩,Z1731,Z2551,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1003 u116 116),Z4144,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1795,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3896,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1168 32),(R u71 Z2000 71),(R u120 Z2836 120)⟩,⟨⟨(R Z627 u69 69),Z3970,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1394 32),Z2237,Z3247⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2422,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),(R Z1846 u116 116),Z2700⟩,⟨⟨Z425,Z3915,Z425,Z425⟩,Z1237,(R u121 (R u105 Z2100 105) 121),(R u120 Z2889 120)⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R Z2272 u76 76),Z3321⟩,⟨⟨Z878,Z4070,Z878,Z878⟩,(R (R u32 Z1611 32) u64 64),(R Z2459 u64 64),Z3550⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3824,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z480,Z3933,Z480,Z480⟩,Z1322,(R u105 Z2145 105),Z3052⟩,⟨⟨(R u7 Z704 7),Z4010,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 Z1491 62),Z2356,Z3373⟩,⟨⟨Z921,Z4103,Z921,Z921⟩,Z1695,(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3868,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1126 7),Z1952,(R u120 Z2791 120)⟩,⟨⟨Z550,Z3952,Z550,Z550⟩,Z1378,Z2214,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u32 Z749 32),(R Z4031 u76 76),(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1536 32),Z2399,Z3425⟩,⟨⟨Z952,(R Z4123 u45 45),Z952,Z952⟩,Z1743,(R Z2566 u58 58),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z963,Z4129,Z963,Z963⟩,Z1754,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3877,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u7 Z1973 7),Z2818⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3959,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1383,Z2226,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4037,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u32 Z1541 32),Z2409,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3743,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,Z4152,Z1022,Z1022⟩,Z1803,(R u52 Z2650 52)⟩,⟨⟨(R u1 Z376 1),Z3902,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u120 Z1202 120),Z2016,(R u120 Z2841 120)⟩,⟨⟨(R u6 Z642 6),(R Z3979 u76 76),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,Z2242,(R Z3262 u123 123)⟩,⟨⟨Z849,Z4056,Z849,Z849⟩,(R Z1582 u96 96),Z2432,Z3505⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3789,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u6 Z1063 6),Z1852,Z2721⟩,⟨⟨Z440,Z3920,Z440,Z440⟩,(R Z1292 u58 58),(R u121 (R u105 Z2109 105) 121),(R u120 Z2905 120)⟩,⟨⟨(R u70 Z679 70),(R Z3997 u45 45),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R u105 Z2320 105),Z3328⟩,⟨⟨Z889,Z4078,Z889,Z889⟩,(R u1 Z1647 1),Z2466,Z3566⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2760⟩,⟨⟨Z495,Z3941,Z495,Z495⟩,(R Z1346 u59 59),Z2170,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),(R Z4017 u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 (R u32 Z1497 32) 62),(R Z2376 u126 126),Z3382⟩,⟨⟨Z931,Z4108,Z931,Z931⟩,Z1710,(R u57 Z2502 57),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R Z4134 u45 45),Z979,Z979⟩,Z1775,(R u52 Z2600 52)⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,(R u71 Z1150 71),Z1979,Z2823⟩,⟨⟨Z610,Z3963,Z610,Z610⟩,(R u32 Z1387 32),Z2230,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2413,Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4159,Z1035,Z1035⟩,Z1827,(R u52 Z2657 52)⟩,⟨⟨(R u65 Z399 65),Z3906,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1225 57),(R u120 Z2049 120),Z2846⟩,⟨⟨(R u6 Z650 6),Z3983,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2255,(R u120 Z3298 120)⟩,⟨⟨Z860,Z4062,Z860,Z860⟩,(R u32 Z1588 32),Z2436,Z3517⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3803,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),Z1883,Z2725⟩,⟨⟨Z453,Z3924,Z453,Z453⟩,Z1306,Z2135,(R u120 Z2909 120)⟩,⟨⟨(R u7 Z691 7),Z4001,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),(R u62 Z2341 62),Z3337⟩,⟨⟨Z897,Z4082,Z897,Z897⟩,(R u65 Z1670 65),Z2479,Z3574⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3859,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1110,(R u70 Z1938 70),(R u62 Z2771 62)⟩,⟨⟨Z516,Z3945,Z516,Z516⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2193 u41 41) u59 59),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z729 71),(R Z4022 u76 76),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R Z2381 u126 126),Z3388⟩,⟨⟨Z939,(R Z4114 u45 45),Z939,Z939⟩,Z1722,Z2541,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1000 u116 116),Z4140,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1786,Z2639⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3885,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1994 71),(R u120 Z2833 120)⟩,⟨⟨Z619,Z3967,Z619,Z619⟩,Z1391,Z2234,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4047,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1571,Z2418,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1834,(R u52 Z2667 52)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3910,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u57 Z1232 57),(R u121 (R u105 Z2093 105) 121),Z2858⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1452,Z2263,Z3318⟩,⟨⟨Z870,Z4067,Z870,Z870⟩,(R u32 Z1601 32),Z2448,Z3524⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1079,(R Z1900 u69 69),Z2742⟩,⟨⟨(R Z471 u76 76),Z3928,(R Z471 u76 76),(R Z471 u76 76)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2142 u41 41) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z700 7),Z4005,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u62 Z2346 62),Z3352⟩,⟨⟨Z913,Z4087,Z913,Z913⟩,(R u105 (R u65 Z1681 65) 105),Z2485,Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3863,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R u120 Z2783 120)⟩,⟨⟨(R Z524 u76 76),Z3949,(R Z524 u76 76),(R Z524 u76 76)⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2198 105),(R u57 Z3118 57)⟩,⟨⟨Z739,(R Z4026 u76 76),Z739,Z739⟩,(R (R Z1533 u96 96) u126 126),Z2389,Z3417⟩,⟨⟨Z949,Z4118,Z949,Z949⟩,Z1733,(R u52 Z2554 52),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨Z1004,Z4146,Z1004,Z1004⟩,Z1798,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3897,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),(R u71 Z2002 71),(R u120 Z2837 120)⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,Z2238,Z3257⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,Z2424,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),(R Z1848 u116 116),Z2701⟩,⟨⟨Z431,Z3916,Z431,Z431⟩,Z1269,(R u121 (R u105 Z2102 105) 121),(R u120 Z2893 120)⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R Z2273 u76 76),Z3323⟩,⟨⟨Z880,Z4071,Z880,Z880⟩,(R (R u32 Z1612 32) u64 64),(R Z2460 u64 64),Z3553⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3830,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1093 70),(R u6 Z1914 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z481,Z3934,Z481,Z481⟩,Z1336,(R u105 Z2147 105),(R u52 Z3072 52)⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),Z2357,Z3375⟩,⟨⟨Z925,(R Z4104 u45 45),Z925,Z925⟩,Z1698,(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3873,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),Z1958,(R u120 Z2792 120)⟩,⟨⟨Z551,Z3955,Z551,Z551⟩,Z1379,(R Z2221 u123 123),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4032,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1537 32),Z2401,Z3427⟩,⟨⟨Z954,Z4124,Z954,Z954⟩,Z1744,Z2586,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z970 52),Z4131,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1760,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3878,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2819⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3960,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,Z1384,Z2227,Z3211⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z4038,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,(R u32 Z1543 32),Z2410,Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3746,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),Z4153,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1804,(R u52 Z2651 52)⟩,⟨⟨(R u1 Z379 1),(R Z3903 u76 76),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1210 u96 96),Z2022,Z2843⟩,⟨⟨(R u6 Z644 6),(R Z3980 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u76 76) u96 96),Z2243,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z854,Z4057,Z854,Z854⟩,(R Z1583 u96 96),Z2433,Z3509⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3794,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u6 Z1065 6),Z1864,Z2722⟩,⟨⟨Z442,(R Z3921 u45 45),Z442,Z442⟩,(R Z1293 u58 58),(R u105 Z2112 105),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z682,(R Z3998 u45 45),Z682,Z682⟩,(R (R Z1479 u89 89) u125 125),(R Z2326 u125 125),Z3331⟩,⟨⟨Z892,Z4079,Z892,Z892⟩,(R u1 Z1653 1),Z2472,Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3841,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),(R u6 Z1924 6),(R u62 Z2761 62)⟩,⟨⟨Z496,Z3942,Z496,Z496⟩,(R Z1347 u59 59),Z2177,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z4018 u76 76),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 Z1499 62),(R Z2378 u126 126),Z3384⟩,⟨⟨Z933,Z4110,Z933,Z933⟩,Z1715,(R u57 Z2503 57),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z4135 u45 45),Z982,Z982⟩,Z1778,(R u52 Z2601 52)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3882,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2824⟩,⟨⟨Z613,Z3964,Z613,Z613⟩,(R u32 Z1388 32),Z2231,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4042,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2414,Z3446⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z1037,Z4161,Z1037,Z1037⟩,Z1829,(R u52 Z2661 52)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3907,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 Z1226 57),(R u120 Z2051 120),Z2847⟩,⟨⟨(R u6 Z651 6),Z3984,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1449,Z2257,(R u120 Z3307 120)⟩,⟨⟨Z863,Z4063,Z863,Z863⟩,(R u32 Z1590 32),Z2439,Z3519⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3806,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),Z1886,Z2726⟩,⟨⟨Z457,Z3925,Z457,Z457⟩,Z1312,(R (R Z2138 u41 41) u58 58),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u7 Z694 7),Z4002,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),Z2342,Z3339⟩,⟨⟨Z898,Z4083,Z898,Z898⟩,(R u65 Z1673 65),Z2482,Z3575⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3860,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1113 7),(R u70 Z1941 70),(R Z2776 u56 56)⟩,⟨⟨Z519,Z3946,Z519,Z519⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2194 u41 41) u59 59),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u71 Z730 71),(R (R Z4023 u45 45) u76 76),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1529 u96 96) u126 126),Z2382,Z3390⟩,⟨⟨Z942,Z4115,Z942,Z942⟩,Z1725,Z2547,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1001 u116 116),Z4141,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1789,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3886,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,(R u71 Z1997 71),(R u120 Z2834 120)⟩,⟨⟨Z622,Z3968,Z622,Z622⟩,(R u32 Z1392 32),Z2235,Z3245⟩,⟨⟨(R u1 Z811 1),Z4048,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2420,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1836,(R (R u52 Z2670 52) u56 56)⟩,⟨⟨Z421,Z3911,Z421,Z421⟩,(R u57 Z1234 57),(R u121 (R u105 Z2096 105) 121),(R u120 Z2887 120)⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1453,Z2266,Z3319⟩,⟨⟨Z873,(R Z4068 u45 45),Z873,Z873⟩,(R (R u32 Z1609 32) u64 64),(R Z2456 u64 64),Z3531⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3820,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1086 70),(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),(R Z2143 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z701 7),Z4006,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 Z1488 62),(R u62 Z2348 62),Z3353⟩,⟨⟨Z916,Z4089,Z916,Z916⟩,(R u105 (R u65 Z1684 65) 105),Z2486,Z3591⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3864,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2785⟩,⟨⟨Z528,Z3950,Z528,Z528⟩,Z1375,Z2203,(R u57 Z3123 57)⟩,⟨⟨(R u32 Z745 32),(R Z4027 u76 76),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1534,Z2390,Z3422⟩,⟨⟨Z950,Z4120,Z950,Z950⟩,Z1736,(R u52 Z2557 52),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3722,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1008,Z4147,Z1008,Z1008⟩,Z1799,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z368,Z3898,Z368,Z368⟩,(R Z1186 u56 56),(R u71 Z2003 71),(R u120 Z2838 120)⟩,⟨⟨Z633,Z3974,Z633,Z633⟩,Z1403,Z2239,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4053,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1578,Z2425,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1054 u69 69),(R Z1849 u116 116),Z2704⟩,⟨⟨Z433,Z3917,Z433,Z433⟩,Z1277,(R u121 (R u105 Z2104 105) 121),(R u120 Z2894 120)⟩,⟨⟨(R u70 Z674 70),Z3994,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1475 u89 89),Z2306,Z3324⟩,⟨⟨Z882,Z4072,Z882,Z882⟩,(R (R u32 Z1613 32) u64 64),(R Z2461 u64 64),Z3559⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3833,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z484,Z3937,Z484,Z484⟩,Z1339,(R u105 Z2152 105),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z709,Z4014,Z709,Z709⟩,(R u32 Z1493 32),Z2359,Z3376⟩,⟨⟨Z926,Z4105,Z926,Z926⟩,Z1701,(R u57 Z2496 57),Z3614⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3874,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R Z2804 u126 126)⟩,⟨⟨Z552,Z3956,Z552,Z552⟩,(R u32 Z1380 32),Z2223,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨(R u32 Z755 32),Z4033,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1538 32),(R Z2404 u45 45),Z3432⟩,⟨⟨(R u52 Z955 52),Z4125,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1746,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
