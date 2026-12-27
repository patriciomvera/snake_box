import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438324303) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 3342687) (lf 15503515811) (lf 15503515811)) (lf 1459208065542299714) (lf 104576584825608357357961290)) (node (node (lf 10182981046451145187346) (lf 136904835801273) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 128107668971721) (lf 53332690034775)) (node (node (lf 1269787) (lf 3326211) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 131954818023496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972619) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3391797) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 121510330785941) (lf 66528037642281))) (node (node (node (lf 13423149193) (lf 131407411994799) (lf 13423149193) (lf 13423149193)) (node (lf 97318121824421) (lf 3506535) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 8191345281055680184474)) (node (node (lf 954862087519273109) (lf 2072701) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 113813212455107) (lf 105784551419033653416149022)) (node (node (lf 120409073901723) (lf 3326221) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416606375) (lf 128657222615126) (lf 12416606375) (lf 12416606375)) (lf 12396716473473078771788) (lf 15772475619)) (node (node (lf 123156108132504) (lf 3547567) (lf 123156108132504) (lf 123156108132504)) (lf 103916399665325) (lf 1540282755446358038) (lf 16175145129))) (node (node (node (lf 13825851550) (lf 7583965233) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034123400) (lf 3506547) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023044291) (lf 68725987057749)) (node (node (lf 963857191877664914) (lf 1720444884026638398) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 140202699579599)) (node (node (lf 6241361941) (lf 3408153) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 138553498501216) (lf 66524279119897) (lf 66524279119897)) (lf 1728595) (lf 61029942616163)) (node (node (lf 15235080355) (lf 3195211) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 999917328870719638) (lf 61030076801067))) (node (node (node (lf 10403111059) (lf 811059) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 3506557) (lf 129205167055019) (lf 129205167055019)) (lf 12101532530700077006856) (lf 139103053766861)) (node (node (lf 119307817394327) (lf 141304224751857) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 1736788) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 123710025212121)) (node (node (lf 2214846487) (lf 3227941) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 139654889193596) (lf 34638710399019) (lf 34638710399019)) (lf 14430134467) (lf 128108608413863)) (node (node (lf 12148121765) (lf 3424599) (lf 12148121765) (lf 12148121765)) (lf 6644392003) (lf 136903762026649) (lf 8389533773)))) (node (node (node (node (lf 1335443) (lf 110620845065368920025317422) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 3473761) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 104576584825607806998102042)) (node (node (lf 117108257235091) (lf 136904768684216) (lf 117108257235091) (lf 117108257235091)) (node (lf 846773498580123812) (lf 131951596797976) (lf 846773498580123812) (lf 846773498580123812)) (lf 8560262138234951729288) (lf 53332690001999)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995749) (lf 117661971955796) (lf 103915996995749) (lf 103915996995749)) (lf 16040845519) (lf 9445746396616225063072)) (node (node (lf 8191210140627843104918) (lf 3522869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 990910679573217476) (lf 16175145191))) (node (node (node (lf 147339658756124) (lf 140203773452463) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289447) (lf 3195245) (lf 128104984289447) (lf 128104984289447)) (lf 56630687948871) (lf 999919527894007962)) (node (node (lf 1252017190694215698) (lf 17181941980) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 140202833862875)) (node (node (lf 981886983952629915) (lf 3260687) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416508055) (lf 139652339056726) (lf 12416508055) (lf 12416508055)) (lf 123709085573321) (lf 15772442787)) (node (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 119311441748119) (lf 136905372803273))) (node (node (node (lf 3422724115) (lf 141303419314385) (lf 3422724115) (lf 3422724115)) (node (lf 32438747488291) (lf 3424633) (lf 32438747488291) (lf 32438747488291)) (lf 1035945575462789314) (lf 68725718556749)) (node (node (lf 31337759301653) (lf 141304358756543) (lf 31337759301653) (lf 31337759301653)) (node (lf 97318457409704) (lf 109963645616186) (lf 97318457409704) (lf 97318457409704)) (lf 663629) (lf 9371954918371161194654)) (node (node (lf 10537361557) (lf 3162395) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (lf 5704933395) (lf 61029808365607)) (node (node (lf 1351717) (lf 3457359) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 119311441764505) (lf 131407411765419))) (node (node (node (lf 14161240211) (lf 1859763) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 3408255) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 110514274869385) (lf 123709890928797)) (node (node (lf 88520954912905) (lf 1157564759124410608) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466531) (lf 1884262) (lf 1466531) (lf 1466531)) (lf 5302214727) (lf 141302345490649)) (node (node (lf 4228112411) (lf 3408169) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 8043744303020015894674) (lf 1071984270166999206)) (node (node (lf 56628003282983) (lf 3359067) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 136903761928345) (lf 1957999)))) (node (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 3195235) (lf 31339370061861) (lf 31339370061861)) (lf 13758963909) (lf 121510733439179)) (node (node (lf 99516339658901) (lf 8389615707) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 69825498701855)) (node (node (lf 87421711769747) (lf 3178761) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 128657088397396) (lf 103916265447573) (lf 103916265447573)) (lf 62127843434569) (lf 6913024035)) (node (node (lf 1297054836638056472) (lf 3440955) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064504365) (lf 990909030104334484) (lf 136905372803303))) (node (node (node (lf 13691617436) (lf 9372026984762365821102) (lf 13691617436) (lf 13691617436)) (node (lf 97318121808009) (lf 3309935) (lf 97318121808009) (lf 97318121808009)) (lf 113812943986883) (lf 68725987057755)) (node (node (lf 118207768879251) (lf 140754468700348) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 123710025162911)) (node (node (lf 2214830107) (lf 3490067) (lf 2214830107) (lf 2214830107)) (node (lf 104465954128038) (lf 131956025983066) (lf 104465954128038) (lf 104465954128038)) (lf 132505178579145) (lf 15637979301)) (node (node (lf 6644097059) (lf 3227975) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 122609976631495) (lf 9150666052579047833768))) (node (node (node (lf 5570224147) (lf 1153054011731804336) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 3539321) (lf 96218878664867) (lf 96218878664867)) (lf 44535120453701) (lf 105181121517887267174711324)) (node (node (lf 10330428896601853558792) (lf 1153061708313116862) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 53332690051153)) (node (node (lf 12684894365) (lf 3440925) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 136355146301546) (lf 16711622809) (lf 16711622809)) (lf 6107586627) (lf 13208337187768711561254)) (node (node (lf 99517145063587) (lf 3375445) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 136903762043081) (lf 130857655943338))) (node (node (node (lf 46730922074131) (lf 25233924200) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3539327) (lf 3020251173) (lf 3020251173)) (lf 119310502125705) (lf 139103053717661)) (node (node (lf 119309428007061) (lf 1157563659344281824) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 2064508) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 123709890961617)) (node (node (lf 6375858207) (lf 3195179) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 51132995510293) (lf 1908841)) (node (node (lf 96218610196643) (lf 3539291) (lf 96218610196643) (lf 96218610196643)) (lf 15235342531) (lf 9150562459341049888920) (lf 69826572574823)))) (node (node (node (node (lf 145140367032329) (lf 140203907735759) (lf 145140367032329) (lf 145140367032329)) (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 122610245066907)) (node (node (lf 810733705035423890) (lf 8523833403) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 69825364451407)) (node (node (lf 120407060603027) (lf 3195149) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 139652204838996) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192781) (lf 1892579)) (node (node (lf 123705863954585) (lf 3162431) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 52232641470487) (lf 136904835915945))) (node (node (node (lf 148439304618014) (lf 7584211049) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521225897) (lf 3359091) (lf 128105521225897) (lf 128105521225897)) (lf 127007486189767) (lf 51133398294557)) (node (node (lf 10671546515) (lf 1720444884832075870) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 123157382692916) (lf 62125695672361) (lf 62125695672361)) (lf 1053962173398221003) (lf 140202699612375)) (node (node (lf 2214830101) (lf 3277077) (lf 2214830101) (lf 2214830101)) (node (lf 104465551376534) (lf 126458870415456) (lf 104465551376534) (lf 104465551376534)) (lf 1080978823360118984) (lf 127558517031076)) (node (node (lf 12013838499) (lf 3424585) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 999917878962176198) (lf 7449960491))) (node (node (node (lf 10134659219) (lf 1007715) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 3391869) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077023300) (lf 123709890977949)) (node (node (lf 84122774184073) (lf 141304359002337) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 136351925076026) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 1585320401457348640)) (node (node (lf 14832607389) (lf 3211553) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 138554572243056) (lf 136901614182553) (lf 136901614182553)) (lf 14698586323) (lf 128108608643271)) (node (node (lf 12148056227) (lf 3490133) (lf 12148056227) (lf 12148056227)) (lf 6644342851) (lf 136904298930389) (lf 7584178253))) (node (node (node (lf 46731190542357) (lf 206716307046456) (lf 46731190542357) (lf 46731190542357)) (node (lf 368677) (lf 1245208) (lf 368677) (lf 368677)) (lf 114912455598217) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 119860189937736) (lf 33538930286613) (lf 33538930286613)) (lf 14027448519) (lf 141302345441489)) (node (node (lf 12819112095) (lf 3211569) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 12544200348022960848916) (lf 66527500755017)) (node (node (lf 127005338443943) (lf 3162463) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 52233044189267) (lf 69826572574767))))) (node (node (node (node (node (lf 548883) (lf 69826438324271) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 3375457) (lf 15503581351) (lf 15503581351)) (lf 1459212463857246274) (lf 104576584825608357357961242)) (node (node (lf 10182981059645553156114) (lf 140754200363224) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 53332690034767)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464594523139899412) (lf 136352864600136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714443) (lf 9445746397716005191840)) (node (node (lf 12819095703) (lf 3424565) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 121510599237829) (lf 62129453998121))) (node (node (node (lf 368669) (lf 140203773485263) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3309929) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 999920078253867162)) (node (node (lf 1237015) (lf 8389369917) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 105785658228184424664121374)) (node (node (lf 120409073868947) (lf 3162383) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416606359) (lf 131955757547606) (lf 12416606359) (lf 12416606359)) (lf 114912858317001) (lf 15504007363)) (node (node (lf 123156108116120) (lf 3391811) (lf 123156108116120) (lf 123156108116120)) (lf 103916399665309) (lf 1540278906820018198) (lf 16712016073))) (node (node (node (lf 1204243) (lf 13577312605488242360368) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3252619) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 53332555767837)) (node (node (lf 1253401) (lf 14093884496544365527102) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (lf 630859) (lf 140202699579551)) (node (node (lf 6241624093) (lf 3424537) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 139653010145376) (lf 66524279021593) (lf 66524279021593)) (lf 5839167571) (lf 57731273482311)) (node (node (lf 12013887651) (lf 3244363) (lf 12013887651) (lf 12013887651)) (lf 12819325087) (lf 123709622509781) (lf 58830516477995))) (node (node (node (lf 12013723795) (lf 679987) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 3539325) (lf 129205167022243) (lf 129205167022243)) (lf 114912455614661) (lf 139103053766813)) (node (node (lf 101715094462601) (lf 141304224751841) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 1753174) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 123710025212113)) (node (node (lf 4228128799) (lf 3309861) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 14430134419) (lf 131407143526567)) (node (node (lf 810742502202319010) (lf 3473751) (lf 810742502202319010) (lf 810742502202319010)) (lf 97322144410151951708749891) (lf 136904298930377) (lf 8389533741)))) (node (node (node (node (lf 1597587) (lf 132507192090855) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 3490145) (lf 31338833174565) (lf 31338833174565)) (lf 13758931139) (lf 122610379350227)) (node (node (lf 99516339626131) (lf 1153058409375531192) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 69825498701911)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 1859683)) (node (node (lf 1318945) (lf 3227961) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 8117540287063797563540) (lf 16712016103))) (node (node (node (lf 1417373) (lf 9372026984762366017742) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 3309933) (lf 128105521160359) (lf 128105521160359)) (lf 12027664488512367419458) (lf 1810525)) (node (node (lf 1252047977422446610) (lf 17181941948) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 123710025195679)) (node (node (lf 981886983818403986) (lf 3293455) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819259543) (lf 123159932829786) (lf 12819259543) (lf 12819259543)) (lf 132505178595529) (lf 15638225093)) (node (node (lf 6644080675) (lf 3342661) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 122610110881991) (lf 136905372803241))) (node (node (node (lf 5570207763) (lf 141303419314353) (lf 5570207763) (lf 5570207763)) (node (lf 58827831861283) (lf 3449251) (lf 58827831861283) (lf 58827831861283)) (lf 1035945575865450695) (lf 68725718556701)) (node (node (lf 18143619768329) (lf 140754603065566) (lf 18143619768329) (lf 18143619768329)) (node (lf 131953275027628) (lf 116560715481146) (lf 131953275027628) (lf 131953275027628)) (lf 6241755205) (lf 9371954918371161129118)) (node (node (lf 12684861595) (lf 3195163) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (lf 6107619411) (lf 61029808136231)) (node (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 123709622509769) (lf 129207851638955))) (node (node (node (lf 7748434236364146507923) (lf 1728691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 3441023) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311039013063) (lf 139103322218701)) (node (node (lf 101715631349909) (lf 1157564759124410592) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 1917034) (lf 1466515) (lf 1466515)) (lf 6375989323) (lf 123710025179297)) (node (node (lf 6375596059) (lf 3424553) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 1744981) (lf 1044962122311188646)) (node (node (lf 56628003266595) (lf 3391835) (lf 56628003266595) (lf 56628003266595)) (lf 15235326147) (lf 9150593986187843240136) (lf 62129856929895)))) (node (node (node (node (lf 40134926082057) (lf 140203907735783) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 3228003) (lf 57728185999397) (lf 57728185999397)) (lf 14295834821) (lf 121510733439131)) (node (node (lf 117108525703317) (lf 8389615675) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 52232909938767)) (node (node (lf 102815008792731) (lf 3211529) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192783) (lf 7181459523)) (node (node (lf 1297089471455674396) (lf 3506491) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 33539064504349) (lf 990910679573102740) (lf 132506789404873))) (node (node (node (lf 385055) (lf 9372026984762097385646) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 3441009) (lf 128104984289445) (lf 128104984289445)) (lf 118210990497987) (lf 53332555816989)) (node (node (lf 10671562903) (lf 2089087) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 140202833862863)) (node (node (lf 1946378261) (lf 3522835) (lf 1946378261) (lf 1946378261)) (node (lf 104465954128022) (lf 136354072559706) (lf 104465954128022) (lf 104465954128022)) (lf 132506252353741) (lf 15571108036)) (node (node (lf 6644129827) (lf 3342663) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 122609976631447) (lf 1925227))) (node (node (node (lf 3422773267) (lf 1085498367650955440) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 3187075) (lf 102816082665643) (lf 102816082665643)) (lf 57729259987013) (lf 123709890978005)) (node (node (lf 10330428900450345598984) (lf 140203706269886) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 53332690051105)) (node (node (lf 14832378013) (lf 3490077) (lf 14832378013) (lf 14832378013)) (node (lf 101716973658265) (lf 138554169589866) (lf 101716973658265) (lf 101716973658265)) (lf 6107586579) (lf 13208364209916567142438)) (node (node (lf 11342749859) (lf 3391829) (lf 11342749859) (lf 11342749859)) (lf 4765294659) (lf 119311441666201) (lf 129207784521898))) (node (node (node (lf 46731190509587) (lf 206716307046456) (lf 46731190509587) (lf 46731190509587)) (node (lf 368683) (lf 92369177608216) (lf 368683) (lf 368683)) (lf 128106595147913) (lf 9298167940976811344076)) (node (node (lf 119309428072601) (lf 3162371) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538930286643) (lf 2080894) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 141302345474265)) (node (node (lf 86441664369572614550798358) (lf 3244331) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124557991190806554) (lf 1531274456545771588) (lf 66528037642343)) (node (node (lf 11342766243) (lf 3178845) (lf 11342766243) (lf 11342766243)) (lf 14161633475) (lf 9150593986187843141784) (lf 62129856897103)))) (node (node (node (node (lf 110512261243017) (lf 140203907735727) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 43435608825923) (lf 122610245001371)) (node (node (lf 954848893111279762) (lf 8255266907) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 69825364451359)) (node (node (lf 120409073885339) (lf 3244301) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 119861129461846) (lf 828761849185206420) (lf 828761849185206420)) (lf 62128917192777) (lf 1925347)) (node (node (lf 123705863938201) (lf 3211583) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 47834326425623) (lf 128108608430249))) (node (node (node (lf 1433759) (lf 7584211025) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 3391859) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023060679) (lf 68725718605901)) (node (node (lf 118208171532435) (lf 1720444884832075838) (lf 118208171532435) (lf 118208171532435)) (node (lf 1369121227842879528) (lf 126455917625396) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1053962173398212802) (lf 122610245099679)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 128657893703776) (lf 1515577) (lf 1515577)) (lf 1080987069898670284) (lf 15168209060)) (node (node (lf 15235063971) (lf 3457353) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 999917878962176150) (lf 7181459531))) (node (node (node (lf 10403094675) (lf 1007699) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 3416479) (lf 129205167038635) (lf 129205167038635)) (lf 12101424440460528091144) (lf 121510733455565)) (node (node (lf 101715094462613) (lf 141304358969585) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 12986944728738600452128)) (node (node (lf 8117414157133615939732) (lf 3244321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116994424494424216) (lf 139654083887216) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14295916739) (lf 128108608643239)) (node (node (lf 99517413531813) (lf 3539285) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 123709622493337) (lf 7584178221))) (node (node (node (lf 46732801155093) (lf 141303956185305) (lf 46732801155093) (lf 46732801155093)) (node (lf 499757) (lf 109961363914776) (lf 499757) (lf 499757)) (lf 128107668906181) (lf 9298154428528259072156)) (node (node (lf 7969822186296669536392) (lf 3227907) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 123158724870216) (lf 33538661720085) (lf 33538661720085)) (lf 14966989007) (lf 141302345441441)) (node (node (lf 14966595743) (lf 3309873) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 1531274456545656852) (lf 66527500754985)) (node (node (lf 15503532199) (lf 3211615) (lf 15503532199) (lf 15503532199)) (lf 46734143692867) (lf 52233044189259) (lf 69826438324327))))) (node (node (node (node (node (lf 548899) (lf 69826438291535) (lf 548899) (lf 548899)) (node (lf 1035923583082487970) (lf 3408225) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 117111478853827) (lf 104576584825608357357895706)) (node (node (lf 86321931657363) (lf 140754200363192) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 138551887888456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966972615) (lf 9445746397716005126304)) (node (node (lf 14966579351) (lf 3473717) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 119311307415701) (lf 66527500509225))) (node (node (node (lf 630813) (lf 140203773485231) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 3391851) (lf 92919941079177) (lf 92919941079177)) (lf 56630687899719) (lf 999920078253801626)) (node (node (lf 47830433718291) (lf 1711436586065559612) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 123710025195735)) (node (node (lf 837756402579759250) (lf 3211535) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819308711) (lf 136353804124246) (lf 12819308711) (lf 12819308711)) (lf 123709085573325) (lf 15504007331)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 1540282755446259734) (lf 16712016041))) (node (node (node (lf 1543675923) (lf 141303419363561) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3375481) (lf 1400875) (lf 1400875)) (lf 963883583378350274) (lf 68725987057741)) (node (node (lf 18143619768341) (lf 141304358887647) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 139650057355316) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 9371954918371161194702)) (node (node (lf 85837127663781805736280084) (lf 3490073) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1405189058262794264) (lf 128658296356966) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 6107603027) (lf 61029942616135)) (node (node (lf 15235113123) (lf 3260747) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 119311441764553) (lf 109412288176132714901618730))) (node (node (node (lf 14161207443) (lf 1666398938913718322) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 3359103) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125765) (lf 123709890928845)) (node (node (lf 119307280507017) (lf 141304224686305) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170899) (lf 1785946) (lf 12148170899) (lf 12148170899)) (lf 6376005711) (lf 141302345490653)) (node (node (lf 6375612447) (lf 3227943) (lf 6375612447) (lf 6375612447)) (lf 33539064487963) (lf 14698569923) (lf 131407143297191)) (node (node (lf 1368103) (lf 3490135) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 123709622395033) (lf 1639371844128178220)))) (node (node (node (node (lf 1597603) (lf 140203907735787) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 3514795) (lf 26940786663433) (lf 26940786663433)) (lf 14295802051) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 8523849851) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 53332690001951)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (lf 1712209) (lf 7181492323)) (node (node (lf 53328528793625) (lf 3359035) (lf 53328528793625) (lf 53328528793625)) (lf 855786745484361882) (lf 990910679573217428) (lf 15638257865))) (node (node (node (lf 1679517) (lf 9372026984762366017710) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 3342701) (lf 128104447402121) (lf 128104447402121)) (lf 12027736546106405347394) (lf 53332555817045)) (node (node (lf 87421443301523) (lf 140754468700348) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 123710025162959)) (node (node (lf 981886983952621714) (lf 3326223) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12013854871) (lf 126458467762266) (lf 12013854871) (lf 12013854871)) (lf 132506252353743) (lf 15638225061)) (node (node (lf 2886000675) (lf 3162439) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 122610110881943) (lf 132506789159081))) (node (node (node (lf 1812127763) (lf 132506789224625) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 3473785) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1035945575865442498) (lf 105180088500219139439820828)) (node (node (lf 18143619751945) (lf 140754603065534) (lf 18143619751945) (lf 18143619751945)) (node (lf 131953275027624) (lf 117660227125306) (lf 131953275027624) (lf 131953275027624)) (lf 630853) (lf 9371954918370892693662)) (node (node (lf 14832345243) (lf 3244315) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 139653412798566) (lf 12416524441) (lf 12416524441)) (lf 5839151171) (lf 13208364209916567371846)) (node (node (lf 29140078370853) (lf 3342673) (lf 29140078370853) (lf 29140078370853)) (lf 17114325151) (lf 136904298930391) (lf 130857656139978))) (node (node (node (lf 1220629) (lf 15168323762) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 3473791) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614601) (lf 139103322218653)) (node (node (lf 101715094446217) (lf 1157564759124345056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 1966192) (lf 12550824099) (lf 12550824099)) (lf 7449731147) (lf 141302345490641)) (node (node (lf 4228112407) (lf 3457321) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 51132995625029) (lf 1071984270166769830)) (node (node (lf 1324083581899038754) (lf 3440987) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13624729795) (lf 8265118743802991411352) (lf 69826572574827)))) (node (node (node (node (lf 145138219417609) (lf 132507192058063) (lf 145138219417609) (lf 145138219417609)) (node (lf 31339370061833) (lf 3260771) (lf 31339370061833) (lf 31339370061833)) (lf 14295867589) (lf 121510733373595)) (node (node (lf 117110136316053) (lf 8523833451) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 1376296) (lf 4228243499) (lf 4228243499)) (lf 50033081278531) (lf 69825364451415)) (node (node (lf 120407194837147) (lf 3227913) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395977) (lf 7181459491)) (node (node (lf 88521357631641) (lf 3522875) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 1761367) (lf 132506789404841))) (node (node (node (lf 647199) (lf 9372022478413690945710) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 3457393) (lf 128105521160357) (lf 128105521160357)) (lf 127007083520195) (lf 51133398294605)) (node (node (lf 118208171548823) (lf 69827243532351) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 140202833862815)) (node (node (lf 4093878299) (lf 3195157) (lf 4093878299) (lf 4093878299)) (node (lf 101167016493206) (lf 138553095848026) (lf 101167016493206) (lf 101167016493206)) (lf 132506252353737) (lf 15571108004)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 118211661586583) (lf 7449960547))) (node (node (node (lf 5570256915) (lf 1153054011731607728) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 3219847) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453641) (lf 123709890977997)) (node (node (lf 10330428900450345582600) (lf 141304359002361) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187619) (lf 128655343566906) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 53332555735073)) (node (node (lf 12684861589) (lf 3440927) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 139653681234026) (lf 136901614280873) (lf 136901614280873)) (lf 102157552558725185994768402) (lf 13208364209366475784230)) (node (node (lf 99517413499043) (lf 3424597) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 136903762043033) (lf 1071985919098699946))) (node (node (node (lf 46732801122323) (lf 25233924152) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 8265136760400524181660)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579221) (lf 116561655005256) (lf 31339638579221) (lf 31339638579221)) (lf 100949364644900102929465414) (lf 141302345474257)) (node (node (lf 10805829787) (lf 3309867) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 1531274456545771540) (lf 62129454243913)) (node (node (lf 127004935774371) (lf 3277149) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 9150593986187708924056) (lf 62129856897071)))) (node (node (node (node (lf 11275534473) (lf 140203773485287) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47833655337027) (lf 120410684874907)) (node (node (lf 954862087250813074) (lf 8255266875) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 69825364418639)) (node (node (lf 102815008776339) (lf 3260685) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 123159664394326) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396644407632502292552) (lf 1859779)) (node (node (lf 88521290514584) (lf 3277119) (lf 88521290514584) (lf 88521290514584)) (lf 68723570810909) (lf 52232641372183) (lf 16712081641))) (node (node (node (lf 1695903) (lf 7584210993) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 3424627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211393151171) (lf 68725718605853)) (node (node (lf 14429642899) (lf 1720444884831944766) (lf 14429642899) (lf 14429642899)) (node (lf 1369155862660497452) (lf 128654940913716) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1679437) (lf 140202699612367)) (node (node (lf 6241394717) (lf 3227927) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 131956428636256) (lf 31339638497305) (lf 31339638497305)) (lf 1080987069898670280) (lf 15570862244)) (node (node (lf 11476983971) (lf 3490121) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 972895731106496662) (lf 7181459499))) (node (node (node (lf 12013707411) (lf 1007667) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 3441021) (lf 102816082649251) (lf 102816082649251)) (lf 12101532526851584983048) (lf 139103053766869)) (node (node (lf 119307280507029) (lf 141304358969569) (lf 119307280507029) (lf 119307280507029)) (node (lf 11289668610479358230546) (lf 139650460008506) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 990906280989769924) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3277089) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 14295916691) (lf 131407277777095)) (node (node (lf 11611218085) (lf 3359063) (lf 11611218085) (lf 11611218085)) (lf 5570617411) (lf 136903762026697) (lf 8389484621))) (node (node (node (lf 46732801187861) (lf 141303956185273) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 119310502109321) (lf 9298167940976408625308)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 126457259802696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040730831) (lf 141302345375905)) (node (node (lf 10671579287) (lf 3309875) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 119311307530437) (lf 57731273269289)) (node (node (lf 11745419427) (lf 3277151) (lf 11745419427) (lf 11745419427)) (lf 46734412128323) (lf 52233044189211) (lf 61030076833871))))) (node (node (node (node (node (lf 141841429446674) (lf 69826438291503) (lf 141841429446674) (lf 141841429446674)) (node (lf 1384489) (lf 3440993) (lf 1384489) (lf 1384489)) (lf 13490495683) (lf 104576584816600607743361050)) (node (node (lf 99516071190675) (lf 140754200232120) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 8560226109437932765320) (lf 53332690034719)) (node (node (lf 32437673615379) (lf 3449251) (lf 32437673615379) (lf 32437673615379)) (node (lf 101716973740197) (lf 139651399532616) (lf 101716973740197) (lf 101716973740197)) (lf 16040714439) (lf 9445746397715736690848)) (node (node (lf 14966841503) (lf 3506485) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 121510330671253) (lf 13282196226605860044872))) (node (node (node (lf 630829) (lf 140203773452495) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3457387) (lf 128104447402149) (lf 128104447402149)) (lf 56630687883331) (lf 990912328639266970)) (node (node (lf 47830836387863) (lf 141304224522429) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 123710025195727)) (node (node (lf 981871590655615122) (lf 3244303) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308695) (lf 138552827412566) (lf 12819308695) (lf 12819308695)) (lf 132505178595533) (lf 15772442819)) (node (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 119311441748167) (lf 15638012073))) (node (node (node (lf 1812111379) (lf 141303419363537) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 3408249) (lf 58827831877675) (lf 58827831877675)) (lf 1035941177416278210) (lf 68725987057693)) (node (node (lf 13745439023113) (lf 141304358887615) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 1523770) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 8265145767599913156766)) (node (node (lf 10805813403) (lf 3522841) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (lf 5704933443) (lf 61029808365639)) (node (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 136903762043093) (lf 131407411962027))) (node (node (node (lf 12013756563) (lf 1859795) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 3383707) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147973) (lf 139103322218709)) (node (node (lf 119309428007063) (lf 141303956250849) (lf 119309428007063) (lf 119309428007063)) (node (lf 1532083) (lf 1835104) (lf 1532083) (lf 1532083)) (lf 7449747535) (lf 123710025179345)) (node (node (lf 2080595991) (lf 3309863) (lf 2080595991) (lf 2080595991)) (lf 34638576115755) (lf 14698569875) (lf 1071984270166999238)) (node (node (lf 56627600613411) (lf 3539287) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 136904298930329) (lf 1639378441197944876)))) (node (node (node (node (lf 13020446866) (lf 132507192090831) (lf 13020446866) (lf 13020446866)) (node (lf 31338833174537) (lf 3162467) (lf 31338833174537) (lf 31338833174537)) (lf 117111747322053) (lf 122610379350171)) (node (node (lf 117110136283283) (lf 8389615723) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 139648178307096) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 69825498701903)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 53331750412361) (lf 6913024067)) (node (node (lf 53328528777241) (lf 3391803) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 972894631594852500) (lf 15638257833))) (node (node (node (lf 1679533) (lf 8855513644349823500462) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 3285391) (lf 101716705222821) (lf 101716705222821)) (lf 12027736550504854511682) (lf 53332555817037)) (node (node (lf 10268893331) (lf 16980345020) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 1474612) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 140202833862871)) (node (node (lf 1286173) (lf 3391763) (lf 1286173) (lf 1286173)) (node (lf 12819161239) (lf 128657491050586) (lf 12819161239) (lf 12819161239)) (lf 123709085556937) (lf 15235326117)) (node (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 119311441649815) (lf 136904835670185))) (node (node (node (lf 3422740499) (lf 1153054011731804368) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 3506553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 105181121531399715726917660)) (node (node (lf 10330428900450345598996) (lf 140754602934462) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131953275011240) (lf 119859250413626) (lf 131953275011240) (lf 131953275011240)) (lf 761933) (lf 1843297)) (node (node (lf 10805813397) (lf 3277083) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 131957099724906) (lf 16711622825) (lf 16711622825)) (lf 5839151123) (lf 13208364209916567371814)) (node (node (lf 1315075283132653602) (lf 3195219) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1144019321196232862) (lf 123709622509721) (lf 130857656139946))) (node (node (node (lf 29138736029715) (lf 2039929) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 3506559) (lf 1417261) (lf 1417261)) (lf 128107668906183) (lf 139103053717709)) (node (node (lf 119307280490633) (lf 1157564758855909600) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 2031736) (lf 12550824083) (lf 12550824083)) (lf 6375989319) (lf 141302345490593)) (node (node (lf 6375596055) (lf 3162411) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550600218) (lf 51132995624981) (lf 1071983720075411622)) (node (node (lf 1324114368627269666) (lf 3490139) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14161600707) (lf 9150593986187843240088) (lf 62129856929839)))) (node (node (node (node (lf 145140366901257) (lf 132507192058031) (lf 145140366901257) (lf 145140366901257)) (node (lf 89462576903014139050622984) (lf 3309923) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 954875284611965122) (lf 122610245066955)) (node (node (lf 117110136348821) (lf 8523833435) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 52232909938719)) (node (node (lf 102814874558611) (lf 3178765) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 62127843418185) (lf 13060772241828601151522)) (node (node (lf 123705863954589) (lf 3277117) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 52232641470535) (lf 136904835915977))) (node (node (node (lf 647215) (lf 1974385) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 3482023) (lf 128104447385737) (lf 128104447385737)) (lf 118211393167559) (lf 68725718605909)) (node (node (lf 14429659287) (lf 69826438225983) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 1053955576194228418) (lf 122610245099727)) (node (node (lf 6241361947) (lf 3227925) (lf 6241361947) (lf 6241361947)) (node (lf 104465954029718) (lf 139652607492186) (lf 104465954029718) (lf 104465954029718)) (lf 1008921229322191048) (lf 127558517031076)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (lf 1135011022027194524) (lf 122609976533143) (lf 7449960523))) (node (node (node (lf 82814444134824463330082835) (lf 1153054011328954544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 3375485) (lf 102815948431523) (lf 102815948431523)) (lf 57729796874309) (lf 139103322218715)) (node (node (lf 88520954929301) (lf 141304359002353) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 131953878499386) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 1585320401457348688)) (node (node (lf 14832345237) (lf 3178785) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 136355548954736) (lf 136901614280857) (lf 136901614280857)) (lf 14430150867) (lf 131407277777123)) (node (node (lf 11611185315) (lf 3473749) (lf 11611185315) (lf 11611185315)) (lf 5570601027) (lf 123709622493385) (lf 8389533803))) (node (node (node (lf 29139004497941) (lf 206716307046456) (lf 29139004497941) (lf 29139004497941)) (node (lf 401453) (lf 102264782405656) (lf 401453) (lf 401453)) (lf 128107132035269) (lf 9298167940976811344028)) (node (node (lf 7969714099905612644488) (lf 3195139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 117661166649416) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 141302345474209)) (node (node (lf 10805829783) (lf 3178801) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 1531270608053633044) (lf 62129454243881)) (node (node (lf 11745435815) (lf 3342685) (lf 11745435815) (lf 11745435815)) (lf 8338874188302428700867) (lf 1794139) (lf 69826572574799)))) (node (node (node (node (lf 13423018121) (lf 131407411994831) (lf 13423018121) (lf 13423018121)) (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56629748359235) (lf 999920078253867210)) (node (node (lf 954862087519248530) (lf 8255135803) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 69825364418591)) (node (node (lf 120407194820755) (lf 3293453) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396716465226540220488) (lf 1859747)) (node (node (lf 123156108132508) (lf 3350935) (lf 123156108132508) (lf 123156108132508)) (lf 11658617006051033448476) (lf 1540282755446358086) (lf 16175145161))) (node (node (node (lf 1695919) (lf 7584161873) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 3473779) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 53332555767885)) (node (node (lf 14429708439) (lf 14093884496544365527102) (lf 14429708439) (lf 14429708439)) (node (lf 1369155862660481064) (lf 131953475846196) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 5436448843) (lf 140202699612319)) (node (node (lf 4093878293) (lf 3277079) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 136354475212896) (lf 66524279119913) (lf 66524279119913)) (lf 1080987069898653896) (lf 1892455)) (node (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (lf 1432179320012783646) (lf 999917878962077846) (lf 61030076801099))) (node (node (node (lf 14161191059) (lf 811091) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 3473789) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077023240) (lf 121510733455517)) (node (node (lf 101715631349911) (lf 141304358904033) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482931) (lf 1638472) (lf 1482931) (lf 1482931)) (lf 1695823) (lf 1585320401323032608)) (node (node (lf 2214846491) (lf 3178789) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399027) (lf 139654620758136) (lf 34638710399027) (lf 34638710399027)) (lf 14698602707) (lf 131407277777063)) (node (node (lf 12148088997) (lf 3408215) (lf 12148088997) (lf 12148088997)) (lf 6644359235) (lf 119311307448473) (lf 8389484589))) (node (node (node (lf 10182836931263069331474) (lf 141303956054201) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3260675) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 128656283091016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13893198023) (lf 9445746397716005191888)) (node (node (lf 12819095707) (lf 3375413) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 121510330785989) (lf 66528037642313)) (node (node (lf 127005338427555) (lf 3318163) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 51133398278171) (lf 61030076833839))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xac1d84d8f8ab2188a6c6c1fb0481362e26b87329b13157c2ab867a9b0f205c0ff87689b0b302c25a4d538886354a6c1c4db082d36062b084410ece170440b88151aff02fc0204d7d9afa2bec2e68af69afb17442f18b1c9adf35bc5528a9700821dd44138aa09adf35f43c1877d1ade2d1a6becb0100821ddc4138afc9af71c6439c4d79867a004c06a4d778d0a2cca6bac55f0c52187c2e080610cc60492235c5bb08d617025dbc663176d35ce21e83f69ae310e43b34d6f904e01024b4c969130131f62e48c7c9adb101c39c4d6b87720cca6b4c857054a213a6b3c1d31acb1c7c39a4d6390ce1cd26b0c1f30669357e5358d5d996a21c26adca371375313e62788709ab30b7c18d4d57949a21c26aac6ad086e16fa6a9c8150ecd354638c87329a9f080419a4d4d8dde03f26a5c40d0e6535260ec87349a8f104c2c94d4598b2291a6a1c9d9121721cc4858a4e9a830a1c0184d3f86a2221a69ec357110d34ee1ab88849a73079419a4d379896295a69ac5d5111125a652d89689a671a2c6718d319856167a697ca4b13c134b653389dc9a57299445c4d2997961b5a693c039077e24a4517899c9a4b07943a94c6d83be31b2691c3ab1155348638687731a3f10943a64d1d8e3221b268dc71b10d9346632e88ae9a2f077c3d08d158e361cd2689c93b14a6255a664c4e51991344633388b093f3294c4fc492d9402240e01c89031259343e1ca836c9a1b146c36e4d0b9432299c4da4d0990d21f3a683c1230c51330e2af8cc29a0b0b8c5f749d393a6296c5024d0390c615da680c3e5088d33fe40288b899fb0d2c4444cfb8826162267cc3a5115d33de091838c92d7292c4b54cf5830e33ce15683ce99e300c4677c4150e752e0e5c1898299db2e0c4ea4ceb8f4a2212674c5dd19cf1e8c4444ce583f61da25f1c2e717c5338e34588bc99c31e8c4414cdf8d82337641388ca99b710ec3b34cd983f6319266bc8b919ab312c5014941998e2502669c2ad00812f2e4838a0694cb2f2c5324cd18f22220a667c34b110d33363478ccb8dba332627388b8998f296c4c04cc58ef221da661c6a50b75330629a87ad10ad32fe5278945941a251265ecb790fe2313a65dc7a9110532e621d85be8eab1fec3aa4cb7881e162265ac90714912526529894899671ebc62a44f3917a13cc45d4cb185c20e1a657c039021e24944a5ca55129532b62cf84f1117132ae3fb88b899530c3c39a4ca7874a0e1a652c2e70665328e18a873a99430e3c4554c9f83be1e9c39a4c9d8e1a326e5268a1f0e9d326647288a8992f10540184c958a8615da4b6c2df06960cca484c90912d9324e46c88a899231adc2588628991f243c53288b8991b204c4664c8b88821702644c877190f2294642ca4714b3296c52c4c83920a29644524c818b8e222263fc5c7110d31f62ab85bc98f7241450d4c798d0a22f263bc5570b861abc2dd4c1b9836086a63ac6bb0b8131ce1d288aa98e3077c39a49898ab22622637cc6b05f926263298622921b24344c44c6d8f421cd260ac5cd182931a663489d298d72604634c90518cf291c43a4c6585be0d1c19a4c6392162762630c30118bf276462eca0d130d316e4db8c5994b6274a62bcc4b136931561aa888898a7104c39e4c5183be08f2627c8bb189b2914625ca6714c9312643c8c478e9a31166088a4498871ae42e04c418c62229261fc4230e9930f6532890f148a21d261dca4312c930e61b5898d921e263261bc43b1839306e60d896c986b1e7c209848c98671e2c44149bd921626f2618c5dd110530be33388a8985b10a42cf84f30e9930ae4f08a4b14d530a621d876a984f249c4d8ca431361309638688649847152c34984290b3d308638c8b6a983f10643a64c1d8aae17142de4c1b9212293443b4beb97d6260260cc2df06960cd260bc791182b239c4414c1385a60e5417e4c1194ce2862607c4db006130360ac867909aa1f4a605c4d5115130262ab85c70b75301e2838c00980b20a428380409807098c3ea4c01856201025ffc8db11952ff612e838c97f71fac59c4bf9918a22a25fbc1b70e752fd6129838897e72f9c5f8c00f17df1c7c4364bed9032235c4654beb94b6291a5f4ca8300f62ae250fca37143d2f9e38e886c97cb01b42ba4be3878a0e1a5f0c3c90d86234a5efc55d10d92f760ac838697b70e1c0c3862297b3048c3114bd7979627725eac3c511a52f4e35f8bd18d7a01025e7c72110d92f3603a85749797243c4e84bc98e761ccc3d281e2978f1dc43994bc5921e27742cf4bc38e9e2f060f28338977f219c1f4873a977b189c5ddc567177315940074bb78cc200c25dac3a9074e00c25d9c2ed17630bbc0074baf85ce0e125d6c8d5119d2eae38d87ce975312ac0184ba7904a2e964118040974724945d0c02911f323e448c4b9f8fd61d3a5cec8f3000d2e6e39384b30fa52e66394800e972f001c01488f314a6245a5caca5311e52e4e1d388ae972312c435e861e971f21a45bb4b8d887616e25c5c431171312b41fb4b87800e00e447b8a5512492e1649280389707241c52e4b819472299c5224b7f87d60f9c3e64b7d83ea1daa5bdc0b70b792de63b9887296ef07ec3b54b7585fa2dce0e4873a96e3103439d4b6f811e163a5b6c1d106352dae209873296d302542c74b6795d22bb45b2c77310e12d8e55d8773157d) (ReplayFast.packedGroup 6 0x3d8e4468f4d1002249601c89251233295448c87df0fba00a27b0c7cd1ebf134c3994f5d83020e1a7adc54b16113d6603780ce9eaf096c1c24f5582822292491c92300713d4e25287cc9e0b10947824f518d5e233a483c425120d3d3e22f846107a6100a7a6c6471e970e744524f498d2222f27a3c077073a0bfa7a2c14105fd3d0e27f87cc923f00a44ff891e9e831a542a5859e9e7f18c45854f3d8e660fe422c4f3b9ab6117a79cc8a51e6f29644ef4f35883216e24bcc7d7162d23de47b800691f30aec01488f912f1342668483849353290c4d44f339396269e52a89a693c3292c4f085a09e6310642d24f2f80b6052404f4f2d803603d2795c1bf037a0e12794c7e908321d9a793c01b0bd203f24eec9dd10e13c96208873c8e6f074c39b4f238ff622e2741c6851d053c8613183849e3f0e3c0e482fc9e3b101c3994e8785de3a1a78dc4330b713c6635c88d29e2f157c4364f1583161b72782cf050e993c4e3eb8b109e231e944444f0f8f5e37f2786c7af11113c2e68d8b109e1314ac4294f078a962c2a782c85f0b453c0e29888529c47101c2434a49880e14ac24349dd948a299c4ee8a49149629ac71188b89e0310c420384889dff10443994efd8e421f3a77dc2a70f9d3be60ab88ae9def0aec77ac039124625da4d6ca5313593bce0fd83309de3080419c4eef8ef210944388de30b493a6e52e8a070c8e3a6c4524dc58e4a3712776c85d10c23a5c45d4eeb888a13e428388529dd30f0c6034ee78556099a637c85d18dd3b965f582fc9dc719c433780309dc319ac33680309dbf00b401783ae9dbb16f42df886b06660cd44648cf49db7061c1e74ed986360c5c0aa809a9daf1eac6e54ed594762192769c4510dad3b460e987349d9f206c1e388cc9d9b174465d4ecb8f3a1cf2764c285075d3b1e15188509d8b0a8c42a4ec38aae171c2c64ec1879a1b0c4674ebf8306170275ec6230c4a0fcc25b4c7b90ca31ec3a6492394a6248a75dc3e7096d37ae4328deb0b3d3ae647888ca9b4b36944ee4eb785a60bf275ac8d511953ace46d88829d6322346dd4eaf83ca1d42756c2e706713aae13187d29d53202c4294ea799da15ca4eaca4b13a93a9625987cc8b3b167422f4ea3864e221a4a1ca4b12853a5e74b8a6c9d43218c2ba4e9f8f3a22224dcca4b137138ce2e28e329d3b21143e64e9b82761b6274cc71b0e653a5e50f874c9d2b002c0308dc29d271c6c0ef873a9d23225445d47cb8f960e32747c2eb02493a3640e88ca9d170b9c4364e8985d22fba743c061070d3a1646b881311953a0e44b8e0e9d03109473fc59f0e9a39f650f89e29cf7313445c4e799bea22e273bccb510f139d664288729ce71fa43e64e71871e321a4ddca4d002628dc4dd845c9cdf0ee41984e6d8f161da2735c7190ecd39a6396886c9ccf1c7c5f78e6583721cea731c32b10d939865368843146b28dc51a4e5f8eea347a72ec4250a36116272dc2e110d9396646a8c329caf21c472acd450ae5394e2128e519bf238642cf4e4f85ca21b2726c79f16d531762ab85b893b3276462e82fe9c97291c43b4e498fe21094723cd31117115a6004800d0ad139163c78732924f249c01c4e43884a168a623cc4710e1390664288709c7f1c6471ec7890e6538ee01c8929145e24fc0544e398f16221271bc039125228bc4ae81909c6b0b7c4364a0b941a282a719c557171938c600581231b8538be40688d29c5b291c5bc4e2b881a38a6399875d07ed389e43487cc9c4b15044364e2390b61682694c51b1a522782710c78b1c3f1c6439a4e1d91260e544524e1b878a233270ccd2d14052e560038b9512ad385e3f888b89c2b025407f4e139a6e2292708c7f10ee6383e6af88b89c1b1b644528e0b94b22812703c35101f926063f589078e1a1d32482ca05140e2414483898113720c04230806d1c0d3826047831c98fb02dc63e4e0787f2163a3e3c7c7071938162ea8d3c9c071fa445c4dd3912a374a700c2e71a35309e613803897971dfc6fc8bcb10e137fe21d87970ba2122a6fec5d1111137ee03d83009bf3146c36b4df790ca1d3c63dcc7b147537d65358a1d949628726f9c07b18d331a42ba4df18e421f326f7c0b701f937b620c8bc49bd7277c52d8a3a9bd30b7c68e4bcb979629226f3c38f1149243e4ee890f14061b626f2c3431bc1378e6968a449bc31e1443b4ddf87f21cea6eec75f0e69242e48589e49bb7028c4b64dd98a8615ca6ebc51b1bab1a0436b4dd38fda22e26e8c419090d373e1a783349b9b0e3c4574dcb86aa22126e4c5430ae92e064328b8110ed371e100876e9b8b08043b54dc3896e18a26e0c8d7115536fe46b88a89b7b1fec3a64dbb8d1622e26d9c34b1b6536e621287509b6f1dc44384db58ff61d3a6d9c2df062d36c631588ae9b5f0b7c18e4dad8a8e15245cb4dab91aa22a26d4c65d115123de52a88f697472e8c01c49659a16116247ec039124e23f44b281ec9b4f1f14261849a943328646d2c90f148a21c26d1c07705fd325603d8c949b4307943a74d9f83f60ce248bc9170051367664288749b37150c6ccc07b0ae92e761a0887491eb23d45ce4d97884a167a6cac87100f6293c6318574992301ec17f4a318abe3242404c039101224ac4ff8a309b27091c12586030c0204146c8c10b137f12642498b968767294c4df43b18766)) (q (ReplayFast.packedGroup 6 0x3cee283844499a3152c79d8aed0f3a1ccc7fd8cd10b0622a27fdc79d0e660fe45748ffb084a1df42cf89e31346356c5378459117214343f4884e9e77152c79d8a6b14da29bc6978a351416167c2d084191ff61e0c28d8421084a37e436e8ae90c6618bc0b090250fd2210c15b82b917453fee56f84130f461cca79dc8b90fd21fc4574878b204a2214441841906a217742cf8adf14f2278c3c1851b00263cea4e4c54b05a615ac6f589e512aa219420c89df140a29a44bf89c90b4222f445c8ffb0fd207248129027204640ae57490298fe22bb2811c79d20463b2c39a842508261c6c57f50279ba61fec8118b46a04b1c643c58766a0471e7439a871915d139ae7358aaea0431fb4741501f8ee23a0c3f687fb157e1e2455d4e6b9cd62bca80cc2b7174539ae5718a951f8239ac80c8a6b202f32d480b501d8f1a1cca80dc55b081a0fda80ccfe72032273c6638aef15ca15ac5738ff9867e22f41dd83bd1172217c43a8a45149e34b4505859f0b420f7c3a384f11ff6249c0e58ff9126139ae1698fe720362a9c54e854b1bd6279420c8a4714d221c445c87710e8a1fa47358aa0a0370b4c7f3901913ca152c5725019948e405e8068aeea02b13e429b5013856e210a7fcc8fb0f7e3fe2808c3bd07762e8a807c8690665403619f8874a017031436c50098f222212803c88706a229e2802c38f1161400e2f08d3ea003028c1994fff82162e5a7fdc16d077622e4278891d124624e44ae8ffd0c061b640828ffa9ffb0b4c319862f122e0e441818eb7008a0cf40404ffb86c6064419e8eb69ff301343044ff78f2e220a613c3bb117213c4613842c9feb0cfc16985430c5a21d45238a45149e31644f28d2d1fe7282c2cf8ff19fca1b5a7f7c401000e26aa7f2c3df09c615d42b9807508a213147f24fed8bd234fa2b8c57106053fae16989e49f973f2c0864fe986a222127f3c899113e2cda7f2c401134a26b447a871108593f8e1dd8fcc9fc3167c2d084e908a21b5c5018c4b117a3f7e1dd8e3a9fbb0ba41024fdb93ca29a2689c161020a042c0c88d1301513f660c8890112b927160c8849d138a25727ebc4e9085a001c4d94fd58c5622a27e9cb0d16161a045844fd195063f345404fcf92ae06427e6c5450c5a1b5c36c8cc9123a25740c881310272180c2ba89d513d93f2e4a58b849f93152c2d04fc78db2333431f8ba29f8b2a5419f8aae9f87226444b8ace9f833f047e18b2b0d2a2c727e1c6850d162c6a7e0cb4316521a0459b4fbf84aa1f427decb3f0c622cca7ddc6c11f731b0c0204fb789f614142454fb58a32144c5d14fb388ea11ec4294fb18686004c10f4faf968618c459b4fad85560abc0e34fab83fe1dba7d4c2630f9d3e9e28087cc9f4b1e4c3b34fa39126223c56a4fa18a0a14041fb4f9f8fae2a2229ec4fb0a793e76282844c9f3722444478b2e9b6b1c346da4f99967618c45974f97830204927cac51b0026117a7c9c6c50a121b2c01d818510661d742de4f918a1220cc7c7c03b0d991b2639482e310d91b16364803d0d893e360c285bc9f17224c4468adc9f13156c393886c9f0306140604ed58e461d9a5fdcbfb1675360638d8ea497bf00340e184b50fa9299e52a86790b11296e206800e94ab163c0ab858894a70b945ef4a4b817a0cca521c89111262b3a520c27d0f9d28fe2068a3d85d2003a51cc7cf146f1cec4f7c1b713dd28be3c0887294530d4453a4a178c1a1f3250ac5dd14271e5c4444a1185d2283e175800e941b1c6c2ac840d13ff12cc1fb49ef84fe078a4f5c7231b01267e46e8f808053267c0144007933e001a01cc9ff007124ce5178932923b28bc48e4901945e240247fca2f11fd271651789c49263290c49848fb948623ea4c5ca43131525865218960927b290c49e4937948624da48aca4312291c5e52a87168aab29542aa49e994aa28a24e0ca55138125c652a8970926b295449a495194a625424ccca53133125be529896e9277294c49d497d949625f24f2ca5b1da90f8e52d83e280af296c02b49cf94b627aa4c7ca5b131d255653389549343299c4f44929934224a24cac9a11329251e4d08946828b28340a24921941a24824e4ca0d13dd268e50689e489eb28dc27a4865948221924beca3d10c9255651c886492a728fc432471794221c5a4a8ca0f0e2d24ce50a87169263284c38b492f942e1c5a2aac9cf0aa913d64e484f487c7268c1f142dd92fa0b720b9c95502e505164a98144925725440a24057925e015a494c93300ad24864988056807324ac01c491d925200e2014c9210051246e48d80289203247401440079202001a47fc8ff000d23ee47d80069f0f1dcc3b8877b154a077c3bc8c531601300e3948c029b2722746c94e2b8e4638aa714c7231c513e1643a8b3e9d2b159c74a4e318ace38c27b0c71b1ec134863f58d208eab1c343aa4ef185d23bc2793c3591e4d329e1708ca69b0f1c946c34f83911a22ea6fec7a31bf93aee2698eba9f03173444348f38e1e1c4400381cf11e6294c4af4f7f85ce3bca7bec1590cfa3dee01783b6984b110c3b74a3b94b628ec6124f7989621f327bbc85109fa215a7bac4b10e42207c3e64f738036122a7b8c4b10a15289e51b8a269edf3c4c5894f6d996a21d27b5c1dd04853da661e8eb09ecf29146258dd29307292c4c14f6583ba1cd2512ca5b1449) (ReplayFast.packedGroup 6 0x1fec7f88aea856b0ad48258a6b196a413438c90331c6630dc66d8509030a1b2a819c71915de00842ab887110ea2e7419d833f152e29cc3bf85c9016e2a942dd80fd1aa640ca826cb49201a2a82825c2b51fce22e457787e915d21c6466d87670832110c823884f15da2b7c3bf851b10e2293479ecd5b1e7941261fc8732a08f362c29b503382f61b2a15ac2b520662ba43c4878d15da155c3b882d315de21c45238cc7208e3f1479450478c562f2c7f88afe9e533ca42c650338ee22ba43c4903314d632d4822c87115dd40ce6e98aec9ffb02dc19942b58b2a17242e287710ad63f9c81982b50f123ff45998b3120433d9c4384ffd9ffa2a9c8108aa49ffb15ac7fe8a6b14de26e465a8a0b10e22a2c5818b570026146c36b903b0c6618bc4d587db00513ff6169856b117a22e45778dd3077a0eec400833f10e22c045448b851246291c5268a4f0026269c6638d5b128a282c81d85151ffa1b640c78ba120870e440e682fc9ffb24d431986d51742034c0e68ffc856b1dc45a48b2d15422a143d88afd067e21c47418013149a291452787e9100620044848d5b1896282c45e83bd170a00e44d389672076143442a82b5034f087c10e81a703dd40ee36b862f1e9d40ce3b8856b15d21e245768ff116a22cbc5518aff1fe62a1c4388e831796004c52687f70c5e356c22f84611e9e0f4c217901f935a2692106c9c915e208345798ae50d0a2b9a7f8cff11fc73b8c454420d841a2aba482c5530aa204245c3420d85a6171c443833b11061e8c3c5879d0ee2155c7f18b4315562d6c5a68b070a3622a43158ee30dae3fc45038a0916aa287451a870d0fd61d3c4218209041a24127f1c2d30b8e220c3c5879d1fce37b45358a6f1306282c7f1862b15ce1e8c3ce90058dae3fd656f851b15d93fce5a7851b15fd3fc638d88ab050e0a0439d87cf0fa610342818d849fc7171c443833b1d863ca6036900505fd37b681588b8939327246f68af09ca3150c5358a6f13aa34bc7f9897c9bdb3f047f38e511bda2d7c5a18aab16522c6459b8ff5158937b67288fc11fce37b45848b2515362c6c55a8b1d0a8a18b419f8875148e29145278c59139e312c50585750c0622f403d81091fc537b65578fe71f82394480f903f05a63fc42a58ded153e2cfc59d833f1ff63e147948b389fe30b4c5858a9d16662cbc2a1833f1ff621d45968f29948a1c646968c4b0b3e3ca445c4ded85a63f9c2a58ff1117a37b41de83bb0e7e3fec8218aa316a240ec316877b20653fc62a58a6b14de27546978cb512fa282c2cf904710ea0cfc7f88a98a0772a8c8068b509bdb152c1698fe711721fa481d8dd3208a1c64570862d15de37b442787330a1a0fe436b89d30ae537b645c87e9154a0cfc6f64bc5978a2912822cb4920862a845a3833f0c5a213c43a850d149e282c36b503b91721fa45518b51168a0cfc38c8ded90ea1d9c6f68a44a03f1dc481d8ab915822adc80f8e83157a1fa47eb503b8ee20b4c822854b20762cfc4388a47148a27946968c4b0b3e22e43f487471fae2ce459d87891ba62cf2822c77116162ccc2a18871148e29144f28d2d1896167c45c87e90e8e3f5c5968b2f0f12374c598503b85a61dc42a59049117a22e482283bd07761fa439f8ffb1fae410c81d8b50a093152c5358a6f13aa34bc65a897d1416167c4389047962a3fc63168ff0a08b152c1698771117a22e41de83bb0fd23f5c8228789208e18b4825878d0fda4122825c62d16ae40cc438504996a22bfc5e58b4ea08f2c446e98b12a08b152c5a49043207721c43169033949e36545058fcc9faf1c6c3e688a91156302c81e4e519f823f9c7288b4316522c6459b8ac50c5a150c1699033207e2d547eb870d1bd627944aa8419084a277c50289d1160e168436b86d90aea15cc28680c507f2120c2f48a8e9faf0b4c5948b190a862d0c3168883110a0d4454785ed00f6113c6e489d11a5a26844aa859f0b4218043898715014a3f5a6c9c99113da364c1b54e519ca22b8a66bc7f119ae37e2728cfc11fce394481d8aaea0872c2c5878b110a963fea81dcae520762b9a820c57706020fe40e48d7aa0770b4c81f8fc11fce152c81d8ffb15d540fe38d88a911561ccc26d903d82b219d281dc54b1f823f9c81d8ae91fee17a481f89df18b240f281fcae90a96167c20c90250fd222e453589d5207b29e481c8ae0a077220c818c88506a217b2735c1b50e6939463ce87a31cd62acc55c8ab720622afc55885430c5a3942735c7a30f161e747358b0b15f22cc459690378a8639227f0cc2b117139ae3d1878b0f3a152c7358b3d1672392457d4e6b8a960b4c3d1879d1cd63f8481b859e9fc3277c4d18c5914de22e43f88fe1162640e603d862d0ae940de2a5842515ea2c0431687f1117229ac53789d512fa282c7f84fe1934634b45378a03117a22e41de83bb0fe23f345894e6b8a961e2c3ce8b0f204e2d1c3168df9140e28144ea8d2f139e15d42b986030c0201ec03a81091fc127267358af113922bca81ac9831d6e072439a50338f3a1e2c3d18b5b169a2c1c212859f1a5a280c7ea8df89393272455750318f161e8c55d8425156140be3868e8093932724573502d8f3a1cd2813c78b0f462bf24e4cfc113922b8a811c79d110527267f38ae513922a527fdc70d0ff62794668ca69117127264e4870b19a1))) (q (q (ReplayFast.packedGroup 6 0x429e53590a5996a21d45774c61952a318419d833d14f23f4480385e9110a2b8c56f868b214a29ac81488b8a14b150c697859f084a41ba630cc6106ba1fa445588a90cc60ebc1428281214a1fa457687ed0fe22bac77e8ae8a14b1e7442850a3915622a41c7862b214540a6837879d2051428e03d82ff130e318c5058d990af61b6436b9073031e131448b506d95d61fb45764c61952a4294348868f0d16428c83688bb07760b4c571891d1fa224fc454807b0c560c0463089870a92251405580d100262b7c2e88ce0a1474294345868f0d222a540e581cd2146429a854c1e51b69429e45d83bb05a62b8c4938b8520fa22ac1c78fd100f60bfc4c38c631b32151c2a488faa14742943458a6b13060b4c455838f21460bfa852c8b905a629ac4c188ab11520e3c31582ff1ca2428e03d8ae31fa33f4453c50a18ba2123284fc79d110942762a3871312f9426e39482590f9d42662a185a0a1070b4c1c9807d05fd01de4b081ce80af420c5548b5d0d161a3c348867f067e21d45238cc720f6293448482d300ee015a833c2ff02660db203bcb2715522d7419f8b1720ce331c18087e9164e2c5c2ac85f720ba2a34037807716a6155638d908480ef2c9c58b880300ee2e1400287150aaa2792833caa916ba0cfc0e481cb0ab22aa484c8077a0ba2a343fd87ed10062d2c49180391c6625dc4b38b05057a07bc009821c80af2c9c5548b5d162e0cfc43a8a47198e41ec5278a0b148a312c5268a1f1212263c2fb82d311760eec5c28923007241744bb8967151a015c17e82ff039601bc03b909311ee2e8438989e507ba133c3ec84c90e9a0af436f81ef019a087202bcb27162e417454688bb07762e141dc8aa916ba331c83d8a25067e156416985f707260d8c1b08ba100ae0c04037906716a61c6c43682e905d6003c1e884b3203623dc2aa844113ca1c445a55067a12a1c4c83340578ab20b4c0e482fb00ae42665a9871b10da0ba41758b71001d015e512909510be1c4c38690671696010c02b80a30b823bc484bc441001d425626187c4a127252c4b8824f06e24246023810ea11f25c45c2508d93de1f3a845c71b0e7542260098460a10f1c643c48734a10b21b417482eb1d4b3a9400750838ef61e145a58e3316091b6e0c886da9fcf04247f38af0a1032d643f88b4a8ca300a44fb86509fcf36a45704f1f852e32ba4e4c5011d75083683c836c82132abc106810916822a7c4e48b3f067e31ac7f38fd516562c3454f833f0a8a0b4c43a8a4718b227942b9870b07f222ac78f873aa0cf1c5447b8b850776200c45d503390161d9a4e4c20d02122c345958545153e2d044e4906720ca2a0c03d9033130e318c7ea8574a0ff1e2c399503385a640ca83cc99514e1419e19d833d110e175454150538f161e747ebcb390fe22cf2084caf3041a27247f38a9502120cfc7eb86850d221a3c5858b3510ea291c5268a45149e31646638a251212312c5059079170a249c491895712ee419c83d907d1b3215cc2ba807d17421314829507d8c8618fc5d0507b867e410e1699042a0cf2454585833f05a6217c2a3854911f6072c1808eb700fa01ec2b7839103222e8436f850d0a2a12fc28c8af9002e2cc415e879f042e40fc42781ad165e1fa43e24fd7952a0cfc5708875148a293c6258a0b117241ec59a87e91fae2cbc6e987fb1662419c596507b917a0eec1de906b1f9904267f38109162e2cd45ae868520fa22f4835907aa0fb18b42a28a6b13aa366483dca8d1fa3175480341099fce042482c8fd0a0f30eec45d87e9100641e26d6c1cb039a36b27e8cfd115c941e67eb8b2e9fa33f9c45c87e9117a0eec1de82d31fa22c542a2862d20d63f345038a0512fa273c30087bf1fae2d4283bc5bd0b76110421e86cb007608127e8cfe711721fa445e83bb077a0b4c57085450c5a41ac80385d51fa23f5c5038a05150e25f44e787bf0c0141ae316854505a60cf403d8d9913a2276c4d0890d0c060d8c17f4c61867a2fde03d8c611b31042653489cf14d60b4c1ae8109162a2ccc2a2862d0d0a25f4300870b091e1eec5a88fd7115622a43e9815905020aac33a826509b62fda084d05914de282c0848b0b20d62cbc81f879d0f4622a45988af920eb18ac6fc506b94de282c535898313aa0b4c83585d50ba22a0457c833d00f60c0417f81c9039607341c99071122e41cc7fd8577165a0fe43c58d7aa0e7151c2a488f4a0e318fc825506b94de282c53589b905a6220c44387710f161e743d18351165a2cc457c8a811ff6146c6fc80130ada1182084ca6f141629ac4ea810920d615143168d99200e17542e886d7150e29ec28d903f0f3a2a22835cb11207e22a43ce87a320d52e566fc8a88821329ac4ea8a6905a6415c5378a0b139e2b842a2862d12fa180c6cc86d90e2a04140858109172a0642837c78b15d141b6535898319423ada835c62b162641a66fc8af4a0cf1c643c48cdb1aa6411c42750658baa34fa831c55311f541861e9842ea0bf171c441420d841a2b9a82ec5570b92416e05b85ba841b083457990598d0a2b9282bc71320ab15444f2505383221b7a828c1e903ce2e1a106c20d15e540ce65082fe9cf7063449189a4841b083457342b59cf621ca106c20d13922bc45578fe7056a40cc5358cb5209a2bba827c62f209541367e28874a097145436b50339172) (ReplayFast.packedGroup 6 0x281c52e8a6b223a26144bf8987121225143a48e1d0c8a0e547a685f70da622e46968e1d0c8a3d341dd83bd0bee3d8c3a08cc919fe13c43fb86dd15c222e43f483b91eb2073413b90c715c6169405180cb042e087c0f2877106722ba44348768a18f40a482f4f59923e28ac3f2474187760ef448e8b85129e1d02369c3bb077a0b4c347868b0da624745c2894f127e2e841398371021e431c7ac47498bee44744c2890912fe297470e86450c563d34535899107760ef487f911321fa22e43a0ce1d0c8a0e547a683bb077a0b4c5d08f63039a09cc13b8371021e0154000800312aa1c5c3a087490431444e1dd83bd05a60e5433f868f0d162e14889911f94fa3f9c584511d94ba444220dc41b214b429452e511b9002093a88ccb8517421f7484947878ff60af42aac78703de087220dce1d1e9a18ac3228555130626e46978cb50835445658a85590b19106e1699043120224e41ca82ff00da2e841dd83bd10ea2c542ac8b850d1e16342c883f908262c0c287911500de004c887841b08b5445658a80811516012c02285c90b422c922aac5f7222224345288a6b13223874322862b1e9a0eec1de8875162a156488a88b90fd23d8c2aa8b50a22f2844436511587760ef416983950cfe1a3c5c29113974209cc1b881011b1d444653589911c3a19147a683bb077a0b4c1ca8eb72086440c0e58ba1123e0dc45c289750d1e093c7b188b8a2130eec1de9108a21f3adc821910d83962e5a885c54f009a1682884c875148e331c8218ba1170a1a3c87e5107881a1622882c7f70fc9440e169904305fe2404023894f021d43f65358a0712b243f45c2510198d641ea87fca6b140e253c4a4891d12ae1a3c87eccc903221b72871d0e315e543d60b186d8a1c704241ae8f8b21c643d4573503585a60e543fc8803100e0a5c59e8b3b16720dac3908791206a26423e0c2d314ba295c4c1897d131a0db41b581b30f82093c01181cd021e01d418150f385a60e5487d84f314d629a44c18a59131e420c8218e1d06da19248798949122d43ee1698395123a248c4a790fb1c3a192432589171873410c1398c3912fd43ee1698a5d14ae260c4c690f306d943e654f82d3072a2cfc19f8f85148e29144c78c4b06d622ec3dc82450fd243443e78b3a92bf190470e8a57131a312c1b6836b117622f414b895ea1ef3f9c57150f58c82387452b8c4b117a1a3c34888bb072a0b4c4c6836b052e0db452e898313aa17dc5e6891d170a253c087807d060615d40d490caa1e301f418150df8396437a4afc68f0d22190470e8a5d130627542fb82d3072a43c44918b8512be252c5e6810f004601f418181a9039d43c62fb90f0a1e70b4c84182ff00ea043a878c6411c3a29744c189d505a60e545c2894b179a043c877c07d21d70c0c2ba81cb21952f362a48bcca1c70d740848f8b21c643ac5734953943e254a656c69d195943b634e8d3119fd43ae54a86411c3a295c62590e1067a29e48328fe915c640a475850e3952a0eec1de85f721c62cfc19f90e990ea439e19f82d3072a291c5228a59198e263c70e907b1d6e420c17f84cf039601d42b78917123623ec4aa894912de1c4c08790e5849e0dc2871d0c521c3190470e8a611416295c6258a5d130627541dd83bd05a60e5475b908320860bfc0e5807521bf0ff4855c68f21550ff649183fd170904260848aaea1bb2afc3f88abaa1b71e4c66d50d98ba6416a86bc923170a41f486b90cb18d1435e03c807107fb245c1fe88f6a1ab1a2c84c410982122b9a869c73521a31c6438d8b390ff62cea867cdc9099615da084c10915e1433683e8d992197151c2a488f6a18f013405550b5837a09927efc3bd1fbd3f9e2af85d520b5318643a8a47198e410c8418a4f141629146258899039623fc85a83bd077622dc7e341099fce04248638c60a193105c39d50c791322bca630cc6115e5428e2a18b2898c3318485190c71f8a2a9a85fc0b7217d431e8518c61218b0cfc57750c38abe42b42e090c18d6e010285fc5d3087616f2856c44300813f1e85681911f8d429e1698875148e331c180807b00ea410c8418a4f141629146258a4d1212263c45d88bd0d221a3c85f90a712462e14488895712ee245c4a5907d0322043c36f83730a2a14640d68017057a085a85fc291052e0a6c10b83730432043c3c2894d217b245400b50bb8202188a85cc297174524be4f2857707b224ba853c875148e316485348ff90ea291462588bd0d1e1a4445d8a47198e420c4c78c5903960b4c47f898f18b207340e582d30c7e41f46d6891f170a27944018807052e24bc1ec836b05f615da47fd0af11fe151c2b990b787b2279247fc8ff11f6253c493810f052e0dca85ac875148e331c8418a451896316445c88bb0d221a3c1dd90a79246249c5c2891720fa0ff485788faa14731842fb8a95214e428c33f86910d1e1a2c5778ae30abe42cc45b8875148e331c841898f05a622ac454838f0c560db41b590af1e3d42ce43a8a47198e410c8418a4f1416316416988bb0776248c4938b8512ae245c83e83fd215e23ec0e5830100f629e40c880b70dbe16ec28a90b18ba62b7a857c54900ea31a21fec54707fa15ca851d0a705a622f41de83bb15de21d45238a4f198e282c84190431f8e42b48518190a15b255c4ac892320fa42ae66486d6a14701ec18081cb2145)) (q (ReplayFast.packedGroup 6 0x400c540511fa18a033283bc557016e0cdc19982e905d641dc00749c586ba3e2c79f8e1d14ba295c53089a11896282c572868511722b8434289d5077a0b4c2a2897d0c02180c27687bf07c204142b986d90dae13144e250d3a0ca3f0279fc6411e7d033654a80cd15cd412e595835d1f162cfc8698a5d14ae32d46258873117622f43b8877b0f0a1fa4868904b1f81434e1ca82d31c3a21d45238a45131e312c1b685fd1179412e57d8cdb167135ee5958b3f209635ec4868a5110e61dc43bd87851672308457d4d7b872a2cfc595904b1d6e07248698a5d196a21cc3b8877b0f0a2ce457d84131af5434e1ca8eb70396072416982ff20862cfc59583bb077a3874267863d1742247c5c2897514561a648698c39221e415c3f287810fee0ad2869ca4714d221cc45c877121a530e64c78c38a0972c3431b8e1d14ba32d47c240cd802e0d740848f8b019a44b48258875166644b483391290ad644d4540911f223722f45348a59223544d6896913514ae312c6719065163544d6896856b22350336066890d14c63874852c63115c93d1e48d89a91e8d033689490a507760ef416983951d6e410c17f81cb019a18c43428e1d14ae29844d08c4b141644cc70e8a611416295c6258fcfa1561b6449181391f9d03362b5911d2006033454050a5a22218c48528e1ca2674484037912ea263155c2c7512f8d0a42ac36b8b85174223dc25f85510c0144465998d9d18d63db4888512985a60e54894912d1616190470e8a57131a312c1b588bb117a13cc14b869121f544b631886852257387469b88bc9aef190470e8a5d14ae32d462588751aee22f2894d0e115c1449e24e8029138d448e8708b0b162a438e31890b882cf059c026810ea173367470e4017802e2bca7a3cf47170a108422d859f07ae100a81ac16d02c6034a22dc50f0842116a7a3c1710d122e12657c169220530e6023804b06e2279414a8216802f005c573496985a60e544b48b3f13ea297452b8983131a312c17f836d117622f42798133008e40d40b58cae93eb0b4c1ca8e1d099e30e4326813702820db417f8983132125a6169839513ee25a452b898d18960db40b588bc92d30b4c1ca8e1d099e30e47b6864d132204dc1b6494185a63874267821f0c9a04f40a08f4712820352326c64d120227d210fc1cd208609dc4b4821e93ef36741ca82d31c3a3db44c880cb028224ce63582fe8197133c16983950c9a27cc4fb89f5129200a482182730fbe25fc486837114a2043c4398001000601543bd893312a9005e8718109002e032c54a4ccb80ee246a4c9c2d3148e2914663898f18963adc1b588bb04f242e2065c2d3072a0d747c58ae1224e0cfc19e80cb117a29ac53489831a5e263c1b6836b14b217dc169839506ba3e2c70e8f4d0c8a09cc57790072246264a065c68b1996032c5455127a0ce449288dd11b20cf0b4c1ca9066a24b17dc1698395224a297452b8983131a312c17f836d117a011c348810f129a24dc88f8080a24b17dc88dc2d3072a38743228c39223622f45358a6914de250c4c1898f14163adc17f836d06d62e8448b89010396011c88189cb12de24e4019803502ce057c040824f0fae1b7406980130a3d448e48b89011236252449c910b0102043c1818167039616942d083dd11f5419e7a68a5d14ae260c4c69066a2433d345c18f46a23f1a3c34882d3072a446c52e8a571306263462582ff06da0dac45d806f1e3d446e347869105a60e5470e864518722e8448f8b851456446c45d8a6b14d2260c4c7910306d9446e40187f90fc930e61698c38a20b2c5419f90ff90ea412e1698395148e291452c8cc7131e312c70e8f4d06da22f432286912205005e00b8a948da7191482540518b4a167c02880a88aab0eec1de83950aaa21d45238a45149e2964663898f1896251470e8f4d1d6e191413c86d31742247c45c8b85145643fa2aac39510ea291c5228a4f14b2331c6258a0b1c3a3d3475b864504f2155200bd0e306ba04247c58017220a2b8419e9119a00e178453c5113808a153c2d04555974215545c2510582120d747c590e3218a005a863c1cd0605288e4ac8b850322143c36e478781660102065c67f0d1641745924017883617dc0658017019b0e54169898305fe3d1c75b81cb208625ac43783bb077a431c52b8a61131a312c505910511720334881891706e225bc88d8922819b22e41dd83bd05a60e5432290ab0db21b5c01c8b85019a3ed428a896712f6288c3c39092a20b0eec1de82d3072a1a3c88c50c7872a0b4c4c182ff00de3d1c03690431d6e0eec1de8e1d0c8a440c48b891f221e248c515868f218e0dc44ca8a71117243fe7b19104a18f260c7a38645122e25bc31581cb042e25f42a6874995c23b0c571401793060e5416982ff10de17dc3a48a611416005c32381390db219fc345911f1997401c4c9c5c70bc229fa00bc74914c2282c52b8c4b131a260c82183bb077a005c2aac68f215633243228fd90db9005e1ca89831d6e072c16982ff208625ac48e8039124e2e1449c895d12ce25ec51189151742424c04081910c8a012c36f897d1f6a145438682bd002e15523a4c39513063adc0e582d305fe410c1dd83bd1c3a3d343229103122e2e84480896f12b224e40c880810096248c4be868f042e0dc44c98995141629c466542178f7a093a065c5f71322) (ReplayFast.packedGroup 6 0xeec45c87f7123a25740c8854b21a6270449a8dd305a63f1c61380270722073418180810006042c889849d13be273c30449f185a618cc1c981050c061f3c4f88245132a0dc27e3c54b077a0eec48e895d21a622647e38ba1140e28143178d2f139e180c2d0810b1fbd23fe39085590cba44ac7fc886d05d60ba447f800ea0ef1e0c8444ff98e42156432e8ccd90da455c30f4057802e015c4754c378026117202bc057152923fe7d384b30d9a1b6e0c08626897f3ed436d43638b9241da02bc8ff00ae3fe41b184bf15ca0cfc44c88bd07760ef48068a47149e32d46638a0b2286442431788018db242ac71b44bf8ab2226445e833f07760ef48068a47149e32d46638a0b2286442425f891d12ba064436e84c70db112fe40088b886c70cfc44c88bd07762e748808a47149a293c66389cf1ab6282c6d18ccd15ca30dc8698ba10c5e1b5c25f86010c0a0d8c48281cb1d6d30de36288b909be33fc3658185138a2b7c61b8ae8938b1e1400989c4999b156444c88bd173a293c505833f148e331c6d18a4d1ab6440445c8ccd1002434c5d0908515be1e1428a908909961b5a842c65d0ab2454a400c7e919fe20045748aeb0e4242128abc2eb05d24556259800ea28f080c3b74ccd8cba2e745278a0b148a34b45238cc7067e226445e88b905a62b8c666865d0ab22e7419f8a47198e368c5268d5b2202030c8698ba1228e2b7c2f987850a2a16241fc9088a28f19742ac833f173a291c66382d30826451c2c851538b8a33ea8a0c0a301a143f605288f70a9a27941ef859e9ff30cfc44c805711fe15ac16990fd2282435c57288750a96291c4f28cc7139e3fe28a0c33f113222f445c8b9d2202291c5268a4f198e356c5058da315ca450456f8785002627148279010a28315ac8a08ae30aae171462e85bb086602f4744800ea2a307f41985141973a291c4e78cc711320b4c2a58ff913c943f619f82d30ab219746c790fd173a291c663914b113222f4061914f0b222e7419f8a47198e368c5268d5b220222e48a084130be533362788ccd0b4a03148a2514f8292016c04c514d98422ba28a0c8990b8a2b7c3c28013229a271480850fd867e226445e83bb077a22e41698a7910ea44045238a4d149e32d46638d5b1416452c2ef8adf0f0a450c88490fd228214544ab86d71246132c2788458a287226445e83bb077a0b4c1c98f451f9e0bfa8a0cba10322145436e405795de1a2c342867f11fe15ac44c914115522c9c02b8b34a2832a548a1834110ea291c34288ff229e450457250618026117c8308460a283263c33f889905a619746c781012281453e880834110ea291c6638a4d1ab61a1457283411b460b4c8a5868b15c6171433f865d1b1e15643478adf2022453606187850026145422f846108320fe42e08591017a052404c514b8ab219748a4c58d228f01b48a2cdcd05fd450e89c88fe9e8b0b4c7a251419b9a0db289cc68b0cfe435e53c9017a0ba2b8a47fc8ff15cd3f363c68cda9e3f3734630c2d305fe0db41b5807502d63c7a497c3bb077a316444c90d31fbe0ff4493891d174200144d889fd0d42150c2d189e50ae61c441ff842c91ff23fc82c8a95202e2b8444c88bd20d644e459986430c7e24ba495c9c10a8a3f345038a0513aa25f44e785730c020f64260849c91ff24ac47f8a9518c22b84321863f125e2bba858c7e9216124be03d833d113222f41dd83bd11720b4c5ce9101148e316466383010396435c48f8cff100236b44974c6198c22b827a2c3931e893f1e0c88fb50db931863218c6115dd309e44c88b90fe222f41de897f130e34b44aa8a0b0b3e1b741ef851b184d318644c88bd07760ef48808fc691ff2a5447f8c60a27f434c2678ba098c33184570513d970a44ee4b8824e98c32bbc34785f7220241f48698c60a26b093c1b9492b925644d454a8ae12273226445e83bb077a2bbc44c8b9d21ae293c50590aaa26b2a5447fc8ff15c1368e16983931b4523fe2fb913511fe2bba89bc97112960b4c0e5824f219643341b989d1021e2554001871691ff01ec19e889905a62e745238cc711fe0c0289ac3bb0d1e1a4486b8aeea1bf22641698c59198e2f3482190df0601435e03d833d05a62e748808a4718b2331c18081cb21ad24ae54a892b202f2b8480b8aeea257157c05b8333066e3bc41758203001e430c2208c74a1670dc4858c2450f9d405e44c88bd07760ef488090b31f8f40345278a0b1f8d24ae570892b202d429e2af905aa02f17dc5778c61867e226463090a69257405c858868b21662a2c4958b24a1670cfc43a8beb210524ae2af807d07260ee433f80b70b76174c01090b30abe02dc2e0812f06660ba4175809f01ea062c49581010c5244a61f6800ea163281c8588aef22030cfc88050b18d1642c457150b3867622dc34786910cfe22648598aeea1630eec34786910cfe434c4918ba112ae064436f851514f2157c05b90b10b75447e1cb827306d544663fc9012a1a70ef41dd8b84938b3324278845e802f005c5574491917a0eec1de88a50dae42ac1cb84c9174504262688536802f005c57940cd8922180200bca95019a005c1ae81091f160cfc19e89c5223e2cac59f8a832006434c58688bd0c6e446288fc35d1f1644b45998a812252434c79f912aa23334dc70e49c595ce033419e80170212271488c911ea253)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe425f904b00422b7c28d86dd0316058484c8ae31c0f02dc2ea8e06a0971fc4574903b8bd21e5c7fcc351111115b653c889905a60ee41de83bb06a215b47fc851b134e2b7a7fcca79134e2b7c3c18df91086190c15c8ff88adb29e43fb87f1123a240c574893f12ba26cc8958ae30a8601442b689e507be10b27fcd07d14453c5653c8edd86a2269e2f48ce6897f2e1448e907d12ba12fa4abcaed12ae19fc34590f714f1255e44c82d3117a22e46e983b9077a0eec4d387f70fe22b8453c8adf15d2248c49383512256255c49e8ae30a8615b45038d2f12fa426402880a907be0004498456d8a361b748a18190843f0b4c19e8aed043e29ac5368a6f13aa260c51a8a0b2086368c570807b060207240e5915b219a0fe42b686910d1e2e143fc82b71dba2b7c28d878310853b763d1873c8adb01ec19e898313aa15b210fc33d0bee226476e821f117a338c45d84f30d221fe43f687f11ff2260c4dc90431b462b8456f8923122e3ed43c18f149ff322644c88ae115be240c5c280130a361e0c4d98ff9130a356c217d08908be0fec2174ff980f60cf41699083208644dc180421f877a0eec5708adf0a361e0c10f868f116e434c7fc87830a3601ec19e8a071466210c15c907d0dbe063c86f8ba1136e3c5210fc7830a36004c19e889911721fdc869821f1ff3260c4dc83631e2b0ffc844421f8f06281c6fc821f20f93b7644c82d3134e22f467188bb0cfe1fc45718ae90abe31ee2e88b8c934f226457089a70cfe1a3c34588b721a62b8c2af85d10b7616e405e8419086610ec0078ae9034a0ba43bb90cb10da1c2c63d49a79172374c3f487f115d62ba439087970ed21d9c10084350aab456400742098aaa082457849359342280a1b1c33d1b46410c5d0420980ae005c4d3836311c229ac5768a6f141629b451a82d306ba2b9453c85e10d0a28744c1835111121dc47fc903b00422b7c28d8843126a01b478a877106a208248378753084a106457180b71db940ee2f0835119cd3fe62f083511edb40a44444f1586060e3c83a88ae926b3c5407f4363802e015c4708aed134e15ac44c8ae514f21a1445e88b91ba60ee43f487f106a22bac57483630e4224d457149a7802e015c47080c3067a269c5358a6f1306282c6d1904315ca007481d8ae50d0a2bb419e8a6b1306410c6d18ff915be1e0c7b64ff98bba1e8c5358a1d1ff2308457484130e66122460fc70b183d40ee34288e115da1fa43fb87f90fda1fc45758ae91f0a285456f851b0dba413c0c68ba29ff32bb43bb914c934f269c44c90591179269e470856b11320ef41dd8ae515da1a146e988b915d61fa43fb87f121a62ba44d387211f0a285456f80130f063fe428d8985130e356c505903a9ff31e0c00987f115d21fa4342833d1b46410c5d08fb5209e281c4dc845f083240a43b34f858e4221f43b48321040227de4368f890db7157400745558aaa2bc2328c0631479155636d855900ae2264169801711c219742aa88bb14d629b45378983146a282c57689f70ca229e42f0858d00da3e148a246518bee15ac169833d1b46410c7fc85c70bba2b8c56f868b0ca237e27fcc33d2295155600b805711c22bb42aa87f10bc20d446bbcae911ff1e2c44445558aaa2bb236dc057002e1b6c5358a6d130628d46bb8af1067a0cec1dc855905a6238432e8a7915da27dc2f0858d00da23fc7c2cf851b9a0c0a7c2c33b0422210c28d8ce915bd35ee1698391218d23fe3f487ed11fd35de00b80570db629ac4dc898315e20eec1de855905a6238432e8aed1aee29e42f091489aef156432e89f720860b4c6d18fb5115e0e3c17f806d0b1a16442ee83f921122b7a4fbc78315be264e2ee8cfa8aab19742ac87e90fda155236dc3b91132264c89c86db15e222e43f488e115da0d446e988ff8fe22bac47f8ae89327226406186db0cfe1a2c5788ae30cba25a6761914f1b1d1b6e36d895f8cba2bc236dc8b90fd2156457888e115da374c2aac7f115d62ba43908ff910da0bac174800f1f4e12cc3138181229e3b0c366441b8db6187a02bc55500ae2a9c8628b3f154e0e5444c82d312d2106c58a895f1aed25a659f8aa7072a2264169912516663ef4342912d1c3a0ef41dd8a5d14ae29844c189a11896282c60982ff2086072c8998fce8aab015c44c8555153e0cfc4c985f712d22c347c290f9077a0eec8734993913235ec82549698ad60cfc44c85f712d20ef44fb45558aaa0cfc54a4555987a015c87f855521c62a722aac8990bee155445e84f30d2221d444c9067072a291c52c8e1d0c8a264a87fc05721c2226487f841b225a4412870c6412171106e44c912321c2106a87fc0571132458c3429125222243fa892c56b1132106c833856b1132106c89251638ad6226445e841b21c644428b0c73b22bf27bc3e9515d93de1cd26d8c64300fa37222b6c2ff06020e3c8ad856d1b6236622b6cdad0ada146436b515b8af615dc31f8daca2b3159c8abc2eb10d941de28d9076a2a7247c51587e693e318cc4f84f6d8ad629bc5058a6b1372004c28d904f123626a47a7405780ae3db457751438a3637e409e86dc8ca3133c3284f6d952a29ac19f8f6c80af015c573511385d24426394886c8157004c6bc80d300de02aa842c76f1f8f207c613c821008127c6082860280af015c57749358a9627c444c88bd077a) (ReplayFast.packedGroup 6 0x3c19c8563040616ec35890ac8b3b1c843b7820304021f3c4f782650e7600bc1408b7f115e199c20b40ab913228bc5238a4d148a293c56f89091ab634b46258945117a22e41de83bb0fee434c48e893f12ba02aa2cdc07b1af2059448e895d0325145e009867f0b86155c62e85bb0832028c22f80d30a2e05948714363999213bc22f421b9b46004c82188990d3e1a740d888bb0ff224745c2895d06c6064c28b859d01a506c68088517099a4222055ccc70f020cfc16980131b460d8c0c9851701a602ac22f90fd0b36072c4f281b104350bee17d890d14a242f217dcaed227e458c33f889905f644ac3f88a7915d22b8c2f290ce85f72bb489f916311320bec895c8bb14d632d485eca2f15dd0bee34a869d0d3e2bb489f9163089e226416987e90fda1fc43fc9167226a0bec5178b5122562d2217dca47149a291462c898f12122bbc8ad8ae1124e42f417d51638cfe0ee445b8aef14f20cfc3c088730bca291c5268cc7143e41ec8b18ae320b602dc43583390b7e079420c843b22cb1d4c574516390e629146968a47198e0b4c3678695125e4594572513f95da0cf489f916322d245b64398aeea2d322645228c4b11761fa43f69150a2cf2cbc8958b2ca2c71e04577513f867a0b4c577878110e6291c62c8cc720f6368c8b38ae322d22b842b6807b071e0c040e5916d21a644fc8b1516d8d3245ae5728657115d45a62e586670aae33ea8b3cda305a61a7434a913f15ca366c8b2cae1226b175c8a550cf887602dc2df42fb970a25c44a5907b067e0b4c2a1908318c225545d090cf05a60bec03a821b021e06c489a492f8d2a1a746638c5905a6420c89f8bcd125d458e8658d94a267175c3299132971b172c5c6515b8f022bb28a8c7f115d644ac574514d884a45263a6885f0b3d39863fc82b71cc145163f1913922771f8448b51398c8e0e64452513785d245424bbc403057b26a448d429185220a6c10e41a79246249c4bb8c3b034e09dc15e51338ab233ea13ac21d043609d415e512f8e362daa730ce611175349620c8d24a25b1c440f3874ea2571c843c69125a2ba1f3a891c623229e1642882d105155d30863c68c20a2431c4c3f2511d883a167a2b8c57108b1446e2a28572a22304041b85105802e2bca87fc41d0e8143e620990f78aae17142c450e386c62e1286fc5c90b1943362c788670e75412e147821c9f9f156432e858c802f005c57342178366085a22dc91f12ea0e54169845a995f22644bf890d1896298c45c8e1d0fee28fe324864b20951f06267864c82bf1c6c2ac858d0b1221b40448a3e80af2e143f6913a802f2a540af839500ae22641698017195e44b457086411c3a295c4c68c4b06da22f427988bb02d60a5a2a4ca57189622ec14bc2d314ae26341b5829706da29744c18039123a2e144ba894f0f821524865810f039643c27a3c7350e761e8c20b4e9f97063872657c39511320b4c1de83bb15c2190470e8a5d14ae29844ea89831896282c2b68a792156434c8758fcf0cfe1a1434590f715c925a63d488888adb0cf4648445b982632bc2b6401782be228402b801711da116c33f86850d1625a2647c5570ab23f024b4cae515c615642e3905d18ba302453c8969017a0cf4315865f1c3a026452e858f13060f94609800f03921c7c816445b88b629e42f083511d3d255e40284231d2e33fa22dc56b11320cf422d912d2235116e44c82d3067a44841ca83bd0776116c572863112ae3872322c4130b1d116e19e856b072a226416985f7191e116c45c8a6b14d2260c52c82ff1c3a01b43158ce91d862b7c3228ae288b72264169833d224215ac1ca90291112171c2ee8ae315be116c52e8a61130634bc50582ff20861b4c0379011221e13c43a0c54d0b3d116e00983bb077a0cf444c8f6315d619144c2897f1212356c4c68c4b0e8233fc22d8ae907f21c8439946459c3a191444c801307760ef4169833d224244748218363137234bc7a34c8f8ab20e5444c82d310fe21f464782ff182601b40e4858d0c56387439a8a570e321c6c6258f8595d23c8c5754c8f913225fc64787e90bee0eec1de8899130a25fc4868909131a312c5318f630e822bac67f8f8515d1431e3f08362a0eb00040238d7b049d41ae1088842a0cf1dc4444504b8fc64042511ce1d1c161b5a509c6311c39255e52e8a5714c2260c4d08c4b14160bfc609904300de072c897492b8ff2093c48f89748ae334b44da413180460b4c09c8131060615b61b881cb049d057e0af8a94841303ec07e814f033d057e02b80170412057c578442f8146426210fc5430b3d0856009842e82bf23840af8aed11320b4c5708ae50d0a1514316821514d629a4537897d139e282c38586011bf2123c56f87bb15d61e8c8ae87d2842b18b4342889905a622f445c8dd3077a0eec83587f712562e120afc21f12ae2bb45708a7902be19fc34590f682bf29e45378a0b14da28d45358d2f1372260c53482d30ada057c19d8a1314462b7c28d87831bf2210c3158215042222bc230838f0ae1288e19d89a6942729e43fb87f90fe22ba425f802115be146c6fc86dd0c86062c71b816121322b8c05b85d501f912fe2f48a1282bf29bc5058a6d146a29a44c78a6b1a5e260c44c82d32086420c25f8f1515be146c3c18df90dba210c315907d056e288c457815f071e0db225fca790fee)) (q (ReplayFast.packedGroup 6 0x11442bb44f59306072c0d983030ade25f224ac035006e41d40874213826e245c50e889905a61b3c24a864d0eee1fc489682128423260c169839505fe304c0e581c9026e25ac44c86cf1202247c5d0893912ea272c1278033006e1fe415b8293220618dc2ff8f2912fa1c2c39a877110860874009851c819b2bb4108889914ae312c45c87f1092a0332108c0cd06760eec1ca889905a638743f187e10fae084431e8a63123e245c3fb89751172419c24a8a6b14d228744c7912d049e0dc4109c10b0bfe23d4387897c84230e543eb87e10fc6387406683bb077a084c32590b3195e240448f894f12ea22643fb88b914da28d4534898f14d6287419d82d320ce1254896824f06e2043c03a8303041608443a984e31085084e19d889905a61b3c3268141026e419c24a87f1117229ac5348983143a263c181912d06e2084c89e4495867635da109c2110416084c19d88990fee22e45358a6d143a28d442184e30ea635da066c3bb077a0e5444c82d3092a297452b8983131a26846258c1305fe410c45c8dd303961fdc5c28971049e0dc409980471742424c47b863b120a033224ac899072a1f5c3f08e1d0c561f8c1dd82d304324044480891b123e1fdc49c8c3b12ea22e45358a6914da25ac4c18d2f131e304c17f845b039601b461c863711f602042a8849512fa0f7c38784f503de20fc420821d018e168c3a4483d872a387444c87e30fae08643f083bb216632bc3fb845b20f222e210cc3bb077a22641698f45026e26144bf8909131a312c1b888b90fee20f441c913d039606b410c454981564414495890c849315242a1839511320b4c70e87e30c9619243eb890112362e844a78b8521c629ac5348d2f12fa263c1b5836d0492043c0b380030b46109449850fb80fa40425c1cb831af517f634d8699072a22641698e1d0fc617f431d863d06da2e844ca8b8514e2438a106c39511320b4c8799103041a438a835c39511320b4c4c68c4b06da438c279816b21f51676808859d042641aa877d0d305a643bc808402592960b4c01284c50af201d4849810f03660dc2872c7d716a124ae8a88aef072a2264169833f145e291c5228a59198e263c6258e1d0fc60bf48718f450fc21f5c0e590e506d624ac45d50e59e8a0b4c1ca8899122e116c4b785fd21c945461ca889905a61b3c5ab833f201a44045238a4514b2331c4c78c4b1c3a3d14267891f14561f94873913586d61ee445d50e7948e296470e8899099e331c19f8f45131e0ef41dd90110d32439c065490d921a02aa7efc167213127862a1871714d629a46978a590b3e10846bd4717995e150c44c88b91ba61fc43fb87171af601d452e8fdf13c1243644c90c515da24345778a2f148a312c45e88b90fee410c5178a4714b238747a287e1202135ee51f8e1c8e2f434c1ca889905a635ec18181cb2166387452e89d512fa15e41ec8716a167192c324901094c718ec31e901094a338744ca8a62921b0e5444c82d312fe24344c68c4b14c6294445e88b91ba638743f18a2f0fd21fdc5a887e10e36404409b90b29e53042c0828080815702ac54a4ce198c621922cdc543153102ae055910519c22bc4471859b0b9a32848a88ae292bb13dc29c459b95da238c33f8ca122a23ca42cd897f1896438c4c3894518c61b3c5728ae30d321a6c48e888312ba1e8c69f900715be458c570854500f635e489a8574a2c7238c3338fcd18121c0c02c814f01313ca619e90068b3745444718f2915c2401c169859a9e530b4c57188e31e51454634a8ae49cc322645c290d31cc1452e2ac86530b1944d609e8192925b24b43504ce181564414578889915da33842f385d90b9a178c53c8ae115c62b7c89f8a6b226944fe009854300f60cf416989d51286260c4be857701a20c046d1904307fe0f64052910ca26b22e46e987e90fe22bac574871b204a1f34895c3ed09fe1112670c8e319c244ac535898305a6220c44387710676401c8378adf205244d45718f290b362b82794c6670aae3ca289aca1d1a5e4532895c899117240a444150fd884a2bd2055c0ab15290bee35886ad008102ae88282fb01562bc2878c06d0bb61632871c8990776433e3fc88ba937b26f44c350bd829e1c2280ec3ff08b13f363338f1f8aae163217dd10515e2431478f82fb15d93c7e57790c511322bb45178a45189622e46e987e922a1328632b88a8927f1514169807502162482497c6090c02042c0828635172d1676169839321e1166e650856c8a2f1c6480e41b18e323f32055d0c501562bb40d88aef0cfe22643678781145e291c5268a4518b2331c4c78a1f1a5a312c821859b09e622ec56f8a790ff2145c57185cf20ba2b84841859d0d36429c572459d923a2e144fe86a10a8a2e841ff86350ae5145e16988990d2a2b9432b851715c2420c78f459b8cfe0ee445b8a790b362b8c2e780b720b616fc43585630ac2106419c800f03ca08048b2459b94f20b4c66386cf0d2a24bc5728ae10a2f176c8a541b195da431457788990d9e1e045178a47149a29145278cc71ab6312c4a290431b4606c427988bb0ff22b7c10d8ae30a2e166c57041b18f02226456f801306c606c2055d0c511321b3c1ae8aed15de28bc0558a4514f234b462588bd1172374c1dc83bd07761fa43f887f715d62ba448e893f0b3a10640288ae30b9e02dc2208ef11422) (ReplayFast.packedGroup 6 0x6c24443638e1a2e7a14bc73109b9086620790f684231e7c62940d98d3233fa065c0cb15de0cfc10c83bb077a036431b90b881b30cfc44c90e8819708640a2910501961b3c5778ae10bb6175c06c8a78841b202c3b440d9867a0eec1de8899201a44045238a4d148a29646638d5b189638746d18c13099e072484380d900261e1410688b906c640345238a591c3a133c8809010841b27145d140d991322bf4808821119fd032e10c83bd0772051441b8899220a1b3c8628aef15c2125453c80d915be37843c28a47148a2964663898f1896387460990431e8a032c53185490392439c4ab829681b31e7c106841301b218ac70e8a5d0e7a260c0e48c1281b3104c67d859310d603b406c8332892b2b8444c86cf018600741068adf002637843c28a47149a291488084948a93133c44c891f042228ac45c87b50fc914462de85051a0113d62838d00892b439c52c8d5b189622e470e8941138a298a10cc145220a057c578889905a612541c7821908a6179c2e68a7915c601ec2b6854312fe261c4aa8c630e1615dc1fc879d0e65086610c88e71151125647388aa88b70a0c39a445391ce408a228c4151c790ff634c88b88433199c570415f828a441410c8aef02be2bc447282d3067e0e3c44c835d1932195c0ac8ae5075e15141408287210e2ba43bd8873148e0ff44f28aeb0e16422c3e987cf0a060f9c6c243fd998e279417e870d03920a5e8438ae884e30f9420b42498a8a180a10dc059013108665708145220a2bc4109c8e5185d083629a8c3482bf057c57841b391ca32820afc8e5115505160128a94826301ec5ce812f97d60bfa067c1a904e2093a066c7f70842391a055c1ab039d015e3bf8870804f150c2d08de310e9009605591050d9e15240668aed004a015c2f385d90b9a178c16983951132009c19e8a7d14fe29ec067869f0d2a0922013c2d3072a226401380cf025e297452b8983131a312c2b6836d117629fc0b58695052d04be1ca82d31c3a084c31b86490c9625fc2b68a7f0d3e083202bc057067604c41ca889905a604bc52e8a57131a312c1b5836d21c622ec279816b0fda0a5c5c2854512e225f40d987e3049d04be02b833b067a04c433f839511320b4c3678e1d0fc617f4324864b0fae24040148ba1122e253c4e6812f0d3e1a742a18b850ff20adc8718a6b14d229b450e897d131e28d41b5836d09ea0a4c087800312a21ddc4218753084a1472098c8990d9e04c45348f6d117504c61ca889905a629644c78e1d0fc617f41b687e1026e193202bc131072a2264169814500ae04c4109897f02bd084e70e863720d5057e0988e1d0c9619241ca863705a6304c17f81c90ade083444c816b06da26444ca897d14e21c2c45d90290e69051644c8035006e1a648794131872a226416986cf0262051402bca5d14ae260c4c68c4b1826410c1b5836d21c622ec0e5816b00ad051644c85fd13e904c644c869909e634dc4fa402595da03341ca82d30d9e00942f385d90b9a178c098833d14fa033c6bd90d314ba27544c18a3f0fc643ac3f090fa82630b4c1ca8027019e2e0c1dd83bd072a0b4c8418c1305fe410c0e58075216635ec67683fc819f1a7427784e51afa29fc3c180130ada26f422f402794fa2c2457a86950f06004c4a08a5d14ae250c4c189b91896086a012c0cd15da033c1ca815f14ba260c52b898d14c20eec44c87e10fc61f5c01380250d32434c808897100fa04c40828144804b1b3c109815f14ba297c51a8a57131a1f8c3f08983067a22dc33f812f0d3a00942ce412f94f22b948538ae2804f19fc3158637025e28fa012c3bd0776240c500892705a60e544c18a3f21a6275444c86a10a8625f401384c5004a15e484e871500ea23ea013c395147e1f8c8774025804e0092109c3bb1132057c52e8a571306263484190430fc21f5c808869908b5057e33f8e1d1af618ac31b87d7025f1a745758ae515c61c6c2af8ccc819f2bb406680cf067a19fc53c8ae121ae1a5457286530fae057c57540cf819a2bb433f839505a62b840678a5d13060bfc036914b15ca1a6434a90d3218e435a067cae1077619fc1ca889905a61b3c70e87e30c561f843eb8211025e3d140a0813d026e25fc4c3898d128a0dc4109869d21a625c412781a5036625542a085990b1a16240678a790112296a109cae31d86302402c905d0131084632686992021069e44c899114d644d2066c39511320b4c06685e70bb217342f181a7042222f45358a69130634bc52c898f1c3a1f8c1b5836d0fc21f5c09b8901129e084c19e8a7d14fe18dc7ef421385a60e5409b891f12ea246c60982ff0396011c1278033220623ec31b85ff1612447457a421184220cf453e8a7f13c229ea108c2d3072a084452e8a571306312c570856d0e2e29fa108c3950fae1f843f18e1d0432084470e86371079084644c8a7d15ea246c8088783002626a43fb85111172315c7a741a7872a22641698a8916262c8c580833d0ada01ec2a1913f002626144bf898712aa29ac4848d2d18c622f445c859f0aee0ef41dd874709e2114c0d340cd872a226416986cf15da033445e8a6b14d229b44ea8983143a29644c78a351c3a1f8c1b5836d0fc21f5c09b8901123e2e8448b8211129e25d44e582130c6e125427a824f20e600cc3fc829312fa043c001807512a21ddc3a98e610a3a))) (q (q (ReplayFast.packedGroup 6 0x1dfc690842512c94aae2ab886ca553229436c827b254f46148fc52a58d0a18c436b52a398b2376293ac28f24e90c36186886ca5431a2c6e9529f85ce0f14198529d85be02dc1a48334a537002404c529985be3b649208009242d4a5e3478caaa52b1a3c67f529388b21b446cb5291812a4a3e1a9831aa51b0d644444c438abe310a945c1f306614a26004809ea50f216c6344e719ce221c2942c00b01314a0e70988baa50321fc199527f998e0c1293ec0bd00d549ee16f892aa4f30b9c78b527787da111a93ac7f9108549ce2ec9271869e3c42937c54b0d2a365a936c63d0c762e82935c8330f9d49a645e816d0b4120e644689d118b2312c52388b9107221c2933c5431cad499632588a4a4c719241ff8572a4c301b4634525f87f215e27eec3331fba0cda92ec41923a9496e399873b046a1ec292cc1bd0719495e2b2886ca4ab0f141994cad9a5a312c6564bd98ace2f62929c1d90639494653589d5249f41242b94ced99da4592926c6372235492e435856301360c72924c4b30c3d2dde3c78b76a48f0fa4436502f8eea40ba922cc4d1d21490e2d9886ca4830c6c02c8ed89a070d04098807b1a0548fe0c686d8a47b0fc4223523b87e2113291cc33904560cca91bca191a4148d6091838aa46702bc07a4f5581e20282637ccc714b20e741828c6f1ea948c65238a45139e312c30087b7117148be50f8a6d1d6148b62a18e80a457048c31352299a5a365a913c85b1171489604a858ca447122c4c6848ca443259c0f6521f88161f3428383f6a43b1eac90dc34f110948661d282e10709485e19a917b066548560ab8d832427002c04d521185c2483e18b920d87420e8c01850cf8ee23452147c28f219d482e45287e10732245a657cc111a5a45242cf85a5100a217c2a6854f195d45266088d2d229148262f6801d090d48162ab9204a40f1c7c39d52058b8e1622831c55120c5480e1708a70a40322a477091ff874e22aa7e5c6090c0205a409b8fcaa3fb14d42eb86fea3f71e540fc876893330e541cd83bf1332245a8fcc6d30dae1b64287813b174547de3298b9ea3eb1da43b384350402003a607c559181e363a8e9c0651f01146628c863f23a547ce4358331066a47c60c180c0945712345158488813b017c04e51ef82aa02628f6c47b1b0547ae18d805f1db11d061e98740a3d305640a68388a3cf225c34a88b8a3cb177c04c51e389a612d21bcc28106f1478614282caa3bf052c09251dd8e1a25f28edc26d0511476613f8264a3af05340934ee59dca21ca8eac7210edd474e34586d6a3a3168c27785a0a39f178c7fb51cd9a8a15da8e5c0bf06653a7e74f8c12a3931c844108f28a38f19fc2d251c5903a23328e1c8d7119947060be80c0a37f05f409351bd8d2a374a8ddc79519c946e647191b78bc6220a8dac4252367152c340859ea363111c2e051af81460ce28d6c0a70d2e42628d5c6f30c4546a605f8338a34f1a7467f4efb840a0abc77d519f8a96467a8d2c7fb1d21468e2868486a343206c1e088d29a73028c69c519f8d2a16828cec911002935ae0518d6aa337225c34a88bca333235c46751978a961a042d051958ee2357a8c9c6411bb146462f184888b3b1e642ce518f8e1e463638888faa317187c8c4c5090f99461e41186bd11a546160b181651179460e19785c0a3030a8c165517f91a62114467517d816e173c661517b855a08128bcc2af040945de1a5831aa2eb223c452517386620ce405b835aa2e30fec5cb516f874a0c728b4c88f1475459e31b8891114945962a286370ae9458e28d8842a2a30f1c1c25145871e0e1a89fc6411c3944f640688f0a2631724898513584c20e3288ec4ef0e99443613087d4a20709841e3838ca203238c65050fb84ce0e2a87bc1cd221943ce34e84210b3d43be3f68e90a1d71e6444450e98ca616424ecc07b13b2366a873c0470219436e1538266a1af21d46f1cde30b45431e3d0873ca1731974853c5590b2142763428897117a180c1dc909382020e1a630cc610c9941e62a29078932f1a3487a439f9202265c1cf50839126451283cc07b120941d64aa8a449e9322641de8f48a0d715142ba506791b2232a263c4c5098e3762819c143027e37227b6c86b1ed93f8e3f488c086f30de413240cd8d3a03327efc6a9119d3db62e785ba9e5309843e74f1f9016436a730c18703020e22729c6b317d9318e1ac8886930b1094009877100f6150c4c2897f130e356c6968c63128a117c6cb85751af2143433f862b0316391e382887b0e0138f621289809afb03fc07d8177033d35ee2a18e529aef33546fc4d378f2e1112657c751014e414264cc81b18bf0f2c4664c5782fe18a261cc95514ad30d63868e7e981f14043134beb82f6067a5cfc5c31e3d2e0e1ab8a71812a0c6252dc5a31cfa1d4251fcd0b08bd28ae1f784f9089927d62138429170d27861d583ad0061272e45588a907560eb460749c5915622a439a81591a8126f61d38fe29353151481c49958a8601ec4ec8576931b0f94226496b870e0a041c6495190c20bf24a1c17b033925061e2838492631c84819492b86960cc2486cba10e2d24161ca863710830bfc62f8574907f1b0441ec82711a51ed639187498e4a003a38bc4ef02e22e122fec54d083a168a2cec1fb069e08fa2ccc06f05ae0bfa2a4c58d0b1e056464b44958f4e) (ReplayFast.packedGroup 6 0x246aa07c6c3017e0f3401d8ef10eca4f842e08563001d50362599342a8170b7c1a38ef2984b08043928041104e3092a04c1510339501e1019405a15a1702a01c7811541500631590baa7ab206c9ea53ff803a122a165c241047e0a0c16553fd9046234a9fdc2df068e4b8a65fc031082a1622068c343002621e465f80d098370d0c0098c1aa7f32bfc9fbc7d716014fd63b493f3840635c29f8d3eb164d4fbe27c8444a7db0b2477553eba7722c829f4c20307960cc29f3c82727cb20a402053e383c21cea9f0cfbb0ac217029efc02101f603d437d85ea82071aac08153dd90224f6e1628852a7b30b94171800ea03b150c6f544c7898e407290fc7fb0e1a487a6f1c5431bc621c29ebcecf119a4f5640c8040a7a7024418c53d183f60cd29e7c6370c0d4f364258288a79715143168c6897532ea431153c98ab2363c5d4c61f02362ea29e3c567001d4f161a8834f00394f0e2e38c5c9eaf0e9c7ab4f5191b23d429e0c7af0bba0d3c44449438e12250c37f53bf913a226c56753bda3e607cc00753bb8bba1ea475953b98fae2c8a9dbc28104d14ed61e59326a76702cc0c453b18ff639e46da4f3b8ed23cec3b5526d9bf22bda531c1d90e750ff644f8a47148a296462590e324da298c3fb83fc94c70ef43f1889f14c6248c905526d948a312c8718a4714b21f8c44f88bd09e61a6c4918b8524da482a9d7c1d906354eb600e8484a75706140c38ef0a753097c02053718e1a4dc29d3c1bd04d200fc7d693a58ede1da43c68444a74720a446653a1840207cc3d85391a7420eac1d69390a74321ac18e8581115d4e7e4248702a73b0f04020539b8cfe141445c876f0ff62c7a9ccc7d716414e5e3c68d708aff219c39d84150afe4e565da88aea727124c5d1539190ce33c29c7c8670f9d4e3646b8dbf271722ac1d38ee2a7130e340be8338a70f0f1494f88d306720d347c0538591ca48029c1c867104e234c282876e907b1acc41e53818aae2b8a9bfc127006205fc1d3825707094df646688cf055614240204c418bee290c620537b84f60e7a8ebc38b070a05fc8eb53798a8641d443a53778f26205421c876c9bdf0d346f753758cbe196c0185373812a05440a98a7110d616329b8d07516f14d7e1a4809526bd4dbe1c6814b024d4db61a68ffca6d71c7438f800ea6d31afc0205367919a4d969668338a6c71c0c38384d90a714d8661e919aa6bf29c418d935d850e4d6e0ac83b4a6b330ec493535790e2293c5058a451896291c52c868b0a861904758888d1e9a1b646ca90ab117a461414e8e36a6ab15940188bb7094e187a967c3350ed64b3c3b453538fae2d129a8c503269f157c3148c430c3e3d760a692ee9e9f0f1c1c282ab11a539ee0c38f5c8dbb3d3c73d86dca69b108c287845e8ae315c42d1534b8cca19a401853498cb6189a9a3cbbb268b4d145b08891166d4d16446889716694d0e3e987cd055609929a0c823267f0f34020533b8f9a4cec3e8533d901a1f343e888cd26771ca499cc2a904c94cde33089e111554cd60ab8318a6673bfc4e25227943e29b451089a30fe21a2c9138d96a6631a2c7244e7d9cfa1692997c4ff07da12d2494c00d095e099a081c4ab0062196408a862280e72e8447b8073020624a2614c79b18514cb605e8338a657074c7d6532980160302993c82911a54bbe0be92eea64b053c0ce531f830e4c7a991c7890ed14c863c68768a63f05fc311531d84b61f3a98dc4370b714c663fd8abca62f0f3498ac3cb00814c4e3eb8abca1cf181c300816b21cd4c46359930f9032232a986c2c310a94c2e0c1806a821313dc08440ad815a003a984c5390dfd4c1e8828aaca60b09f4164530380a60432980c5d124ed4bfe2e685b8a5fb080c3b452fb93ca29a446152f9850e0e1297bcc4b134222f445c8601053a13b440452f589aa12da979c6290c3e053409252f1805619f2977c06102493cfe79f8b0d0c6e2caa976c68d20a14bae27b84d10a754ba60c58f26a5cf226c972c95313014b8e0fb8330a5c3067c0d0814f003603ea96fc155076d4b761a7838d037a081296dc2a90f9d4b561e592d4a5b31b0496bc82311954b5641288cca5a70ac441752d185460902967c183180d4b361578040a49702fc2dd492f913e24ba0afc2f102bd3f9642f8fe481970bc40654025840e0092482c545120904c61a08130828b22cc0a2401785e2005a250c7270941292e2ab924a905b0bac525482b829200c233bc82b007e20b2339c673005a19da497c545125d057e459815e93330e744cc40cb840e032a012c8b3004924161698904828b0bc40a2511f9126447a00bc8b3002d3fee44a8ffaa43f1de4740502f8fd640ba250c4a1243d48de3bc9236a0f30b4c83c4bdf90d22f7a89cc893227127c644f89f0a0af226c82b52cb8a123e9a7d8c7851f6136f63868dbc9c57156c71552c98eea38f28fdc81723f5036644b80d89f571c947d54eab8e523aaa963c81d23a93f362e18fcc92830b9c4a0421784e6085a80dc71d203542d615390b4a4ef13fc93b437983860de28ecc1b723b14b165a292c38fae2d1a960c48909f212326b8cd710081470603091c0a57f078c39d52bd928e276a95dc4130b214ae60368318a56f19048248dd8a56b00240ec8ed8a5670d2c18c52b187d2155c20b52af8d16109422c914913694ab6176886c9a43)) (q (ReplayFast.packedGroup 6 0x2b1455f8ab1244e11faa7ed10515b553ce62591a4a9af2ca45a68db9160d4ede1698d0e9a43146c690447f95762ad455e92c915610e0e1c1803f007a00341fc87710e3e1cc4a6b84a30962140c27b85011e8e105c23d847f0f1a1e9c3cf83cf29e61c0464982e910da15049db94fb15da53f4a7fc7d715d553f65ae8adb16a62b0c5a58fc5113a0b4c9b854fb862e0c741a49324a76f0ba49db8151038e0674197832501f653e603694f912f32c444bc8b12a9f32bb48e68b5129ef1f5c5ae51cda39a21c2a79ceb9115e278417493b7038e0794a7954f581f603f40a7809ea9e72bb4a7994a715dd53ce5268a1f15d20d8c57554f18e1a1d3aa77cb130a862c8aa76cb110e1a2c3aa75c7d7167553a65898abf29cf325454454e58abe16e2a6bc383007e00f4a6b83cea9c71f5c2a18b20a9c32c449d88b0ea9bf2b342a18acaa9b70ba400684172742536a310c00d0012157c3108125005a105ca6ec47b08ce16e2a6dc1c7005e09a2a6ccd971641535e398871f070600fc01e800d00121dc435e94c70c3e0494435802d005605240a588af1e8e105c18e846708ee1e343d3879f0a161fa4411826929a7071c0f28af121ca529c5268a1f15d21d3ca68c70d15d5531e35e862487070bb4a638382a98710946de5493911a22545a94e2591be1bfa1c1ce250f3a3894176800d07721dc438f879f0e621e843c48417005e134c26b8eab29a60e0c33f86a70a12524c67c88af06ea071c0f28af329a25354a5394ab16a1529e7e28878a92700fca66548b96be2d8458c94a716850e0e71294d3001a1e7c20b84d31d5600b43c487a10e621c7c176800907721dc4a4994a10c4a522c1c183770fd2071ca6481e515e6530c5ae8b05164e2d4c58b8b4b1f8a109444a870d1dda4de2a61d4cf14d6287465a94c329ab21c45a454d38f3e1af440c94a1291553465228c4b117a225457554cba9962d2aa67d4891175533616488eb10a9532e59c8b49161e2aec9ab8b1ea9930c5c18e8349013538961768e25298f15645f754bd960a52f45ac54c586aa0c5aa5acb61164e1a2c5a054ad96721a2c58f54a396b62c8c3458b3c9c4b38941e282ed001a0ee43b8871f0f461cc43c584172946134c33f86b71d564ab42a094b5115e0dd40e381e529762ba4a5687f1118229ac50e94c39b6a53063a98aff297f109459054ada95a2ca2a5ac67f0f461e2ca5a54bd96c22c9c5a98b411696489c96454bb964652e65ad8b47169e52bc3fd8c34a96f2d6c5a393b1169d52d6a5a8b0516b22c9c5a9902f169552d61dc948927d652b445e8a6b1a5e52cea59859e9f3f3e7c54354b395d252c62128adea95f2d1c2128b00a95b2c1c5ad8b55205e2d32a55c895276152a6a558b28a91322344478b549c4b0bb438f87311c4a303c20983832742071a712c71f078a0bb41dc83f90ee2522435b85050a021a9c2848eab2932371c71294a89b8f1c7c6e350e5a1ca2d5aa44c71f078a0ee41fc877129265284a51847b08ce11dc3c694a509624ab42a09489295352a45ac8b6116ba2c9c5a98b4110e2313495054a9a7d652a48728871148e291462c8c4b295622347c18ce317f552ae5a19193163152a65898b57167a529e3208e56a94b3aac33b850aa9475284398871f078a0bb400684172916134c75586250cee0e0c3af81c6a9431c7c93c5489a9121bfaa4fcb250d162cfaa4ecd5f1179526e392886ca93323bc454549783e6071aa4ac317063a0d4c04d5493a926128c9ca54938c4a52461bb88aea91f2b0ca46d313157d522e398871f05da003420b84d309ae1894285838308921d840e354898946521e3d1939511d152161d48030a9071aac0bc8700a90311d4a3fc4d7082d51f601884ab0f9951ee0c1817d071951e607f8f11004149262b29248998b0d04662547790ce1c642de85bb0a0a48f2a3ac18d0db205bc06947ff83d21ffc3a752e58e1a4b928b7c2e122dd51ce2ac8c0f1d76189a499c59100da24caa38c855109e0a7c13e87a1059151be12c87d2a8db0b6c4aa546b903a234aa34d3d910d9519e434831aa8cb158c05d85c0a8c71c643c78ed0a8c3077c3c78734a8bf076c18f545d812a44c2a2dc7190edd3ffe38c878f0ed104160828ffea8b331642b953978e324e5aa2bc0af06b551561e686b511a5514e059835aa8a30604173838d1cf60a04133544f95aa50a63eb8ad6a84f1b0c360944f040650a443482e9284d50a61018339285216dc7d5544f85d60104101932ca89b01041e59366a7c3513c9f0944ca89f504ca2783cb079a42b2a27d41305d6234c3b2932ca7c3513c4699327285a3bc484b93e1001d513e1e583cd118e3094856800f0e4650cc197876ea89b337c98b88cea89725240865449871a0a9c19c51c39036470aa23c40d288b1c74399531b8b8a4c6aa21c1f7067151062c78a55013150fe0fb8336a87b164406e8588a86f1ba4a1b543b8f3610d45c75439869a50c2a1bc6e50b1150d63599066a857504c361942aa867010421e93e0a8630f34a17c0b3066d241603d8ac7120a2bc2a16c0bf27cd50aea0986c1008150a68d4932d27ce1ed4a13d41d001d46a61e691a8a84b0d3401080f6a847110ca10c3c1283f0f0c0204b778e322ddaa0ec4410edd506e38486ad0a71506605e87b4a82f1b8445454158a12061c6005413817a158c2e0541192c2) (q (ReplayFast.packedGroup 6 0x3b1402055e591de272aaf1cb170a862c9aaf0c6a50cfa577e9ec95caab470e0cad7800b0aca568aaeed56b2b66551ca8e8dd913a227546258c1114ba56ecaec81a715a9573e58895cf1631576eaae8e412b6a5744aecce1d2919575e669876eabab5424ab795b52a3a05149338ab2ab37275465a959aaba72c5456c8b51164a2d2456085431bb21c341698ce0ab9b5574ae6809b06920c5c7208de72ba32c5c9338b26ab9f469458755cd9ab20c7419d8873148e291452c8c4b1bce2d4c5a591a516c1572e0ab8159063955363d2954cab932b54a148adaab8f0d1c6ac55c58ab237a2ae1cfa3220a2b545698ad915262b745568ac90ff60cfc45d8c4d1bc156bead795c18ab256fe3959116ab7b1f5c56a55bb88fe2afaadccb53160a2c9c5a592c916b156be398872b07061dc4ad755b7aa124414adacacb29be395aad9cacb1632051455955af89b63d1c31583f9222e1504ad78aeeab630d246ac55af9cae2b82ad6d1132b57060c0bf800f05d601aaad4c395155d569e1e788eb1d8b0ac476255a591da333aad1c3e72b2d56861448c190761567e01e817f1d7618a2acec6bd262d566e4388b151bb22c92acccb17164e499c5ae55978c5205340bf8124ab2b22bc1d383a906ea00c426987d2ab27101c0075591a492563e5ec800eaa83483418e513b924644ea1c1c3830e564b6caa0958d830e4b2c020558b830e0102ac4c17f2b0f003c2b38622ab03559420b8fdb805e4d0a6facdf523490e0e1c195811fb556165ec953f0c3d560e020850124555606395957f85ce55f65dd886caaf748ac007557985ce495a915c567245555ce5ec953f1772187aab8d5732ae155de5aa8b0716b62d3491b8b28998b0b9470449bb96be2c1c5558ac5169a2ca4547842513763312ab0caff15462d145909561150d069e8d28ad305a60e540d354e3a9c653baabac8a50c823dbaab9cfa3148a312c45e956eaae321c4a8b556faa8e2d82ab6c46729c9559626983e7082d54ee2dd953b29c9555e56987f115ad54a6438950995b22d7c0a28ac09fb7542439583832aae0f3c01f8bbb1d763f6c457862722af052c81bd1570249408656c8ac105a60db27edc38317761cac7ed840d22ae003a7edd5290cfe5424aab83cf055a1cc41dc83f90ee23f6c3ce878b0f4a1e8c81090372aca55ae56d8b61028a2b0aab2cf6f2a46543c45e951d14d6150ca5c8d2f143a167c23f8ae9084a0514564551d959a051455a5037aa4630641a580a31ab201b4a8e8b1716c22c9c5ac8b05206e2d2aa8ed5231ede543c45e8a6b13aa34bc2bb9099273253baa87cb55160e2d6c5948b4d084a150c38687eb1cfd408615686a52a1e3064aa64fdbaa5219fca849557079e0ab4158803f2a461cac1dc87712aca4084a9c876f15e652747ed5021aaca555ca94867f070654241e78bbb05460ac401f87710d4a54b447588552ad654745a98b6116ba40845ac556b88f6119c2039567aa6e16f2a8ec6a50cfe54241e7803f1d762eec15182ad2a461cc41dc87712ace55ac05b833505a2189c080951caad7007c11d9568aacf1a941939567069a55a68828ac6aacf0d6c2fa878f1a0216f2ab2c3830e56558e5dd8e34aac3109461b555f85be490419a5529aa12555c1e7803f1d760e0ca94555d96be2d445818b25169246942128df51b79556e57595598fae2bb2aabd5412a121af498a55558e5638d2aa9cae315be2ba49648aecaa1300f475d9508aaa3291462595449fb72c5456c8b51164a2d2456082d30a861c347ed91a4aa9f1c349bc554da9fa5524aa5d48d028a513aaa4d10515b9551e5aa87d716b555165759543a34a2ba2aa0c72b07062eec43686230c3e019ca9fc3e7001d54f62ac953d0c494c6698c8abaaa7b54142c6553b817a10f4007553988ce54c2a9bc0bd001d54d62c6950528e554ce75d861eaa630f94222552f80c20302a96c47709ae14daa6ccc4b1a5a22f442d889515fe53645a2552b8d7a54a65dd861eaa4f477c457552582964bbaa91d5231132225456a552395ba22745aa5521a5de052c457551f919222a2a82c05b2a093e8e7d18adb113a2d4aa8bd0e516b9545603080c12a0a03faa87c03b007e54542d686cca2db00b401783b487070e0c8b6951700820aa4669871f0e62543aa8ed0e510e2291c522898f189622f456e8d0f1589546e2d58444aa332c145a98b4b164e48dc5ac5517830e05fc6c75515864e23b4443516d870600348b6871f0e62541ca8a80410242061c3128ebb0956098c20b87cf0f1a1e7c419551585da0ab4a85c25d038d541e1e3949387920102a44c867115e0ddc3135483a912524a8b6c72b0706542c23b846708f60fe43b887310f1a1e8c3cf95071d764b6c0209483030e4b6c020817f030616fc311854110d64c5c41987cf037a060c1dc833511de0cec454948b2a2654445358cb522d9544e7c5889915b5544645e88bb29461fc4a56550d95b22b2c0988a76a5b70ac496d5507aa0e54340c3804119a60aa4a87c2e9038d543631281150082334c15481c710d6187aa49d49316c1542e00684170e3e1cc401684d32a0f541ca84c18702fe1892a83c0090082334c09282a90c4e21ac0e35505829204921c1d5050705540e3b8879d0f4a540aa82c5591d11540e8828ac915ba2b345698ad515a22b5c21292271b79540655d8ab51572) (ReplayFast.packedGroup 6 0x529c5228d2d149a28d45238c5929d216845708e5722a61b44b46c2771085454eb3e8e570c7e454a848cb0d163a2ae464a8a82a11f1cc4395838307f21dc42fb968d0076057435f969b274e1ecca3595bf0a8221ac2ac855f0ace233c469800f0fd2069447886cf2d4a11ec23b87a708221c0416687c9032e071c01881e504de0a241c78af115de2b8c5638871149a287c523898f14b2224c45284cf21222ba43a7875310c210a41b8836d049e0a54847424f86e20db414a824ea12304dc3268917239a252484856a990b2347a3e4c7c904b2189408a8030ad4f464c565839522722b2c5878a7d1532387421383430b32133c88756a58e560e0cb37d5652cde1f4ab51c51b084a464c62d8458ac8f224cb2356a196062cfc5a48b2516ae146c21289650ea55a7e2128752ad3b2ad4559919315714e9e35f803b007a1cc43958ebb0c3e21ac2ac855f0ace234c007882f0f1a1d7c20b81c7005e4e9ab4dc6bf070645fab4cc04102325964018568f904a0102b46d5c10e621cac1c1968d0d525a3c2b388d32d125a64312850300815a66092802d028e105c23d84770e015a3eb4686a90e56187c311956508f611dc3808147206d5a361c195bf2d1a461c02088252c7e2eeab46c55f0ace21ac2a087712d1a19fc35e968f2a2e003c4388041148a34b4b4d9699164d5a6e2a093eb2d331684051969790d607f419c568f8e620fe43b8879f0f121e8420b802d0d7a19fc007916d2d1d5a565878b091b2e2bd2b47c0411f465324b1381fd06720cec051968f16ba5a4e5a58b271dde2c12b47d68f2d232cfc58a86412ba55a3ea538a451a5a168458e8acd1612438455a568d919e45fc478568b96760d8c59c568990d63eb45dd4bd797ae4262b43c119001d5a1603d91ccad072c743208b08ad035594b3fd66b00815436a868aacacfb47340a08e56a0eb41d4438567b868e589ab3cc0411f56003a097c12f10e559deb209238aceb588c37488a8ace71aacb2a56718c822ce2b37d63b0c4959b609293a90a121892b35c7cd05561f4ab34d5130569599e12a9663001d59964128fbeacc707c40e35661ac7e003ab2fcb27162e2b0c64a8a8cacbb00ec419963cacb700ec4195659904a09543e75657823e003ab2ac6250e0205d4092552f808207dc1988339069a54bab29c8d32c9a187ab28c6a518b9593e474870502ea0672b26c5031d75592e8b6831cac931aacb0b5647872a0dc2b22c33b066d590e2de964180b2003ab1fc72927521f3aa37c72928dd58f608a811f2c6358c4018563b82fa047c19c81bd001d515e19c833128ae003a6ddcaf315c62b9ca898dbaac7300c4b1bc08d001d2e662de886d017a2e62b1ac61f2c42189ab19d0b5067158c684d800eac5f541418e562da5de0ce2b15cb271696365c582562990d60ce4198834923a5589e1989625801e07f40205623a8e63f3cb10c1812a09587e19b8f8100c60cc2b0ec0c10665586e45c833114d60cec73b4e039896380ab0cc6b70d7620b40209137001d585e23d84770dfd58562e18cc2ac27584c3f887ed1689584e5a387fb169d56be6fc8ade87070e0cb0295aeac231a9c285560fa1824f0ab06c2a905460a2287dc3c105ce43eab05c629029a19f2b04c3eb1d15581e12d87d2ac0b0facabc56038a160102b00cb210d162ceaacfc1872b3d57fe17395fd8e5621b27b8c6bd10463dc2afdc6b929c955061709540abf34b6c12d87cf0fa657de2588832abd7499c57155ad9d56003aad1cbb72b3b0e9cac6c8ef115547fe8ff8bb6aae31ae4ab643838706136c39587312ae24b6cac695eb2b395636ac69596ab3b5674ab8872b0e620e0c26d83f90ee247b4ad685590c22182c6c187d308ce1e9c3cf8bbb04b200c432c95a2ab5b0e0cace95710e564b6cafb86532b5a061c50b850921821b32afbc38323da5674ab8872b25b618ac1fc87711b06119c3c687a70f3e57b4a728e352beb56cca8492672be3547459455ed8c1a1f342848832a3db160c8f655adab3a55c439583832bda161c96d95ad079d57b639884db07f21dc46c191ed08ce1e9c3cf95a38c565394adb82df2b9623bcad155ebabaa3d1aaeecad91c3a2b02aeac559222d321e6438870ab2f1594acb55a3a66e19f2acbc00b0966565aab6cd8323da55b2ab8c72b070618ac1dc83f92b46182caf58407081a5674ab8879d0f161e94aea95ed0dca195c3708ccf2bb957b63c58e352a0557563d2879d2a46182c33f862b07721a9471a9549117a29bc50595d4abb72bd45868df91625575657695cda20a2b446fc8ac8aae35674af5840d080e568c0c383830e620fe4aea95712b9a195caf655cdaa46002c31583b90ee257c4ae695daabe3548c005818707721dc43d095cd2b861a9c37286e32bcd573631582df2b965732ab8d59d2a4657ac20395a3030e0e0c33f87310c560ee43b886b70d4a0104a9682a9054655c45db8289114e3b14af88d7796be2c0c5ab8b3f1aee22f2af8c871148a312c45e8b0716862f2c5ad5571ab461a94ace9570abab5674af5840d07ca0e0cad1872b0c560fe43b887890f1e57c4afa95d50cae56daafac60b1bd157ce32c8030abe3061c35b8cd300820ac43b7559dab3a568aaf7c7d7295d57b636695a7807e0f3aab8c67f07721dc435b952d2ae2061cad355eb8706568caf4c60b2b7d5766aec944eabcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc8b48a471bc1552eaa5806d2a0a189433f92290cfe0b7c7d1916d15de0c5c438833b0692293415a8d5b2ac255d63fd8ae8a4532d3458c8b071652428c2bb922913a1552e16f964aaa7b141422354fb8d4a170ca9e8ebb09fe3172a5fd5750fae2cf29acc8e90d4a189437f85cf2c9d430e1c7806d06391c26aa5956a81e7536c07587c9070603cc38490c30f62081c7d18771297e02f400781a505d24e84198833b2ade584ca8b8871056a29345228a1f189622ec5758ae902e236d46de829903da13bc9ac54dda64a1c0aa5fca112471430e2af872b0706430c05e94bea18753ec86147098abe1dc43c694dd2c320cec384495dac260ad2384c67f2ade584cb34951681e71f24a6d80eb07061c24079878f2c8a10544ae4f9f86823e7aaf8cad51b6a2b4a4aed5772c261dc457785591f4621c45228c4b1b7622e433f95f112ba187ab22d565082e135c01695772c26112433b8fa30ee22bbc707867f0c4a142c97787712d12187c33f8041056a07dcb2256898ace59bab2ecad7028a2afab1dcad5028a2af2079c3830e561cc43e480eb29b61c24aea80f2ac4b018400740f387f21dc447480f32a2e21c4523965d18b22d645918b1323262cf2079c41709ae00b4ab287b101e64bbc31286a72a720104101945b2d12189a079d4fb00821a9c50886ff0e0a0ccc07985f0a9f73bc4101800f05d60ce2384c7c929b603ac398838307f21dc423d847708261e343d38fa311d258ec37f87090cfe1a9cab79613117229ac65a952929f605444a195b101ae0d240439625066d536e07587c90e621cac3b894db0f3e1e243d096b9007a3aecb5a54d796be2d545a688710e1a293450f94d6ad7300f475d841709ae5ae263ac55f18e95af656d8ad10c822b2aa45d0a329155ae6508803b005e09a401e8835299a1aac312811f001e071c57981e515d62ba46da8a1f149a4112a6dc0eb007a3aec3e4838329b65ad62ac841aad030614b4056b3a93e2d7ab2eca4518965974ab756ad82fa1702abbd57716bd5a060be8624a147428c58c565d95d61fb46dd56498d56597431254db942200f475d803b0e621cac1fc87712c92536c007811f0172189419986ab0d760cecb569516ac9323a41fc877108f6119cb24963b0d765392b1dd6ab2a2d5606408804081d71cacaea80ea8dd751c43e740eb81d61e7c39583832aca56043e687d3037a203c9d481c32c761bac19c565d82ea1c12b18c1471d1d57c647496b30bb61bfa8c5c4b1231503ae07595f124d71cac1c195d51eea5594ac096810fa60ba4778963b0dd7061431240eb81d657c493587c90e621cac1c183f90ee21ec4b368559082a1bac2c2965d2c625ad48c4c4b123115ad636680410b920684b5a5631807a00ec508817b030a0604419806b02b658c2b2ed66d0ab2363c30f84b124ee5974b5c85f3069a0104b5dc1f7066e018400782e91f5a58fab5cd413297f28f443652af95a21a2c56646eb8ab21634b1a84b124ee1bac6c7867f255e16f4b0c832317314abea5f8b03167e2d245af8b57164a146c3f892aea97f2bc44388a4518963e2c6f68af28dd75974a8240eb8f9223a4af8872b070603acaea8f75082e5604b4084d71de21aac0bb870481d71f2447495f124d61cc439583830f6259b42ac8415297e599c29c80eb0b0a176cb5986eb00825ad6b35861b02b600c412a82c105115ace4748d8f0e0a051cb2740eb8b1a1c2499280eb0112035c19b93a1001d5abe16f8347062d57c693587c90e621cac1fc877108f6119c23b84130f1a1e9caf8956905be0c5c19d96b32d5d57c647487090dfe1aac35286a729f656ccab58a112be2542493386491f8a150c33f8871148e29146638d2d2132167c8e6967d0146011403696b915ba56a4b5a56b98cfe59a43f487cd2c7e185c30d96b780d6003ab5acadd169a2b145558427221d53ee16f94faaa4b1a942e19524acdb559420b95810f9a1f4cb35802d001259b401e8832ad63052c74755258abe188ca9285beaccf52fc355965d0c4552fe25886a70c3d49ae8b683b124d61e346f48559082d49ae1d882df22da1f24398872b297e5ac420b87b10ab2571cb1a8155011e12c41da82812cce49aab58c3b105be0fe43b8847b08ce104cb5896b38abe2e62b58caef2d575aac43856af95de5ab643c96ab948e3164b0bcae115e22b9c8c98ae2a97f0ec48b687c911d21cc4a5f84170f621564ae385852c6a055404a84b10a72250aa5fc3b10e621cac1c1847b08ee585c38486ab0d4e05441da8943050256c41a487cf01ae4b3419b4ff3968a2bfc7f994bf08b156fe31186270d7a3aea507c86d2c7e283a9d3c36b02d2043a3e4c7c92b7d423e59c8d1f15f51f2684788a91b7e22bc1c1886b0ab2157c2b387c9274e477ca74867f0d7a2314a9c96792d56105c3d8967b1dbd5aae2a087710f4e10444f096ad15b22d445a48ac1113a1c3416989e513be5aaab56d4a7148a34b4b55c5412cde028cb52c5a115c559be0209697001d53a6469964d0c494e9e398872b0706461c8a987cd0c2e234a8a9d68900811f268478c930ab2159c4358dbf0e560e0c35f93a7001e234ca35966f0abe1fa43d985590a8222bc450872b07060fe43b887a7082227843e487d30c3a2bbc01d94e9016606240ca803104de2b9c8a98ae0a9d3529c5238c5906b63f74051909115c6) (ReplayFast.packedGroup 6 0x555607587310e563d1c01683830f3a1e8c6c195651d1e21b42b395250abe1504017864f07f21dc4aaa95c3962e2bd45878b0d16262c245598893084a146c16992e50ae22c4405196330fa5555632795712aaa55d65ac8641167955c6b388b4aaaab193c1fc8ae70c822c145938e5d084a146c4db857118b2028cb2f835106655496016916d1fbf0c7418b835701353a3e435862708363a3a327c8dd1fbd03ae3b8872b01d6193c32e8d830f4e1e7ca9286570cba18ac1fc95552b6e55b62af9116aaab195caf2552581d6193c32e83f90ee255c4577865d0c5627f23e4c3ab0f91193e57795550c9e03ac3c68d830f121e3c31587712b8a5492aaac38301d6193c3c68d830f12194ca9ac8f1119e4f9646686bf0d7a4f92327c0eb0e56193c3cf95d51b054a4e6da8b50a3db3e2c452464f95de193c075862b0e621dc48f68d830f62161cae38871148e2964a7d8af0a3db47b4315873107f21dc423384130f4e27f494994e50cfe1a94882954915262b4c56b8aad0fe20cfcb3455259f8a21cc5238a592ad653ee7c59156a527119c8f684db2bc253924fed5eb15c123ce57d8b1d16722cec54f8ab90e1a27f2327c0eb0c9e5704479526ba2ae224c56351579cee2292806d5fb1e32141c2234e5d96962c9c5ac8b411cba2c1273bd5a9158d320eaad95b891e7136c315873107f21dc433e957111e62d7458a8b251bb2275452e95df2bb923ce31595b510e257445238c5914b23874aef969c8c9f03ac398872b07061dc432986a91b0655b43d3879f15de136c32c803107f2193c31586532ba21964479955a93e729747e28e7691e75964166828904b23bec3e48a1128ad1f2616f8e350ace5322327c4db0cb200c4140838f0ca618ac1fc83b10c9e3e8c71a854110e2395c5238c83162d193e3e986111c6903ae3e480eb1152455c3c488ef22ae1f2447980eb115e4034450872b2baa1e241fc87712aca105c25e8edf15de2b1c6f485f70d9e33c457995230a8221c45228c4b15d62b8c5768adf15c2374c93380cd0d3e438c491967d13e6193a8abcaef0f9223cc07588a9115e40343b8926b22ae156420a947313c2052c97788ef0f423f14aa49523220a21cc56a8ac915a629343fd870d143e0ad46de8d1f0cfe10642e08acca2af403439583f90ee2559420b8edf2526455c6f0caeb1bc22b8c2a18ae09bc32b9c5718ae91bc22b7a949cb4d160e2d0c9ec8f17163221c45228d2d149a356c59490a324ce109494951578abe189c20d9156a4d71f24479952301d622a4457900d0e621cac1c187710bee1b3c47287b124d61564a3996750c3e123c75d803d2d622bccb098871148e29345228a25143e312c45c8aeb2d6a2ba2935c6770e62559420b84d71dbe33c4224961105be571c1a396350ace59ec91c80b3277933c62af86a50c3d23ce47987c901d622bc806926a91e71f2407588af201a1cc439583830ee233c43d0966d082a2bbc57988f3158d488601c8711244123ce2ac88a9115e23bcb33918b088e5494574855910e227848c58207071e291c5268a45198e287c62594db0cfe188c8ef814b00825aec021803104aa0cec13787cf0fd22b8c56f8aaf1a3e23cc75b54db913237b2678c8a9115e4034398872b07061dc43d8884511ca3a743e784d30962559414089e10ab233c485a814b02aa188c7e78aef294e29345228a1f1a5a44145648a9315a6536c2e485ad06b60cdaa6dcadd0cfe1b34566815d1b2e453487f842510be153c40290c3a0a21d42806c7a708221e7c4f089bb95e6188656380f3828a2aba075c7c901e61e243d0879f29b603ac39883830ee226ec31094fb21864414ae18ad915aa2a4c5688ad315ba2ab419f87fb0e1a4034b348a4d02e21a3c50f87ff1a4d430e4dd855f2aa918862af8771082e188433f86a50d6e111c86191052a922b6456a8a9315a62ab419f87fb2cd1430e01682df18920d242fa916d0b7a02f4a644c4985be3ff494c4bc396c22c645a1864110e2291c62c8a590af6430c4524621882e00b4ab2855f0c4218949778e8f0b820ce4223803f040926ee3e480f30f12536c0758771178626ec5778c4915e53786345921e989321c45228c4b15d655d46dd49fd867e109462449bb8bee1dc41fc879f0f121e842ac96bf137637843b883f90f3e1e243d085590bee5afca9a89ba933b1fec3868dbd1b6a22e414c84ef02e224744fe899d0d420efc68f8a9701962ac2a9ac6cf0f421e243cf83f90ee217dcb5c85590bb654d2878c33101b60ce24ddcadd16be2d845558ac5072a0b4c19f812f21e226eab5fc6cf15e62bbcb2796b8988b1fec6228d1ead733e8c4388a4d148a356c50f8c4b2ac22ba46de8db50ff6469414c8adf084622e40b8891d084a27f435056b589be36f46da87fb0e1a46940f287c502e20a6412281ad123a071c4fe800f0d42010c4fa564f8bb64892b25d61929aa21c45a88b03162a2c94b22c7fb0e1a48b2b0cca47148a316462588b92a961fec5a58b1f161e464c59c554b96a62c8459d919316212f0e079879f082e55943e487890f42536c075873107060fe43b8954b1785378656c8aa72aba032c5604bc39bc2105c01695651f461dc45778fc510e6293450f8bc30cfe0ad4aba8aea97871dc431292ef1d1e2bac57487fb0e1a2f0a6f0cadd16be2d545b08b4d15562c1c8518ac505a6)) (q (ReplayFast.packedGroup 6 0x1124ab287310ace03ac1159385192620f4681c7b12b5a19dcb08800f08ef21ac43395348457159c007855f0ab203ac45480d70ace119c20b802d013e135cab2873110d6150443383830ee23aac1158dbf0f42211401084770cfe18645f5838d04ba06f468180f701465a040208ff3148a529ca6a8b03164a2d7c5a8870d0ff63a027f9c67f189634b42d08b21165222549cd4d0386b60cc223bc55f089221ac43386250a1659b2115c5592aca03ac755855f115e0e3c06b8567082e00b404f886b10ce0e0c1fc87710f62526480694c7033e0e340e3861903ca08ac11688d301fe1fa4b508871148e293462c8d5b143e4244add8ff329e22c3c6818a8488cf15640758411272a1cc439580d701d60e0c3b8846708ee1e7ca438567001e157c43583f92cce522ca6596551d56520ca8b967110e219fcb0c56718c4a5294b36c1212cf559561fc855f291621ac247861d2caa0e347d482452906545cb098871148e2bac512870d0f89599e43594d30c2e18647558387298e0e32a69c8f1119d521e2b3800f0f3e10443d3886b0e621cac06b80eb07061dc4a6994870d4e1aacb36548788ee03aca4386fea9a721ac35488d30fd259547558625023600c412b94d2acab21acb26861d2c93098c1c655c19e2e1b32a9cc4152a81035e06b80eb0ab20b84afe40d781d60e0c06b84db1b06483465881232ccd035e07582e10706035c23d872b1e2e1cc4a9c85eb0bda220418d80dd12d954e606b873101d60e0cb2a922b05c254e444085e71db154e61c180eb2caa035c23d87312a7131165ae8b6116962c9c5a98b0510e21c34622492b8d4e1ba4495553999e217c417095b1069203741995535808207c4a6654e98c822c42806c1210d7e53a2495c041299a3eb41508854907b0484355862481af03ac1c1965519f21dc4395873101ae1e743c587a31e8e135c41e95a519f20b841fc900d10da1504b4d892aa98f0df412e94e9298e4da2495c96d069624ac051831b03ca01b4a9a8b4b16b22c9c5829539168154d69f59535161e2c345898af52a73146c2128570aa6b15dc4e889d7182234b46ad85a3295e5a2c3eb8ff2907b48acad68e8b19e2112432786772c2248ac170883d0d56570241ec64f19e2112433b961124560b8431286ff024221f4b1340d78e6203ac1c1965519f20b8406b90870f1a105c01684d7107a4d64a9a96550e5620f4a9c8e8b05c2157c5dd8619071a06f4b1455398f1a55bc9158731082e00b426b872b05c20fe43b8861f0c4a15042af8bbb0242545c4388a47148a3164625954b22a654e42858761038e0df418e806d2ce247343f68b17161a3ac4584553985c21d7c0e3837d2991454e2af87310e5654e48a955359d56542e5dd8d1aa6b31cc484388e90e5603ac91593590dfe5924353953922a63a2aa66d50b0081454e8a99678907b54d4354883d0c4a4c9c914c1210081035e398872b01d60e0cb2a922b19f20b841fc877124521e7c3d08417005e135cb3980d72d365a8c2af861f0d6e533441a8fad001d53364759471299a2154b3a800e97872f0c5af56a3a906522cb2596ab2d655a6e91595ac81af03ac17083832caa48a491587310f3e105c01684d70e56035c35386ab001e59ee020825d03fa071a06bccf10892187c31287010dfe04840ce88452c2256c406b9688ace75a6c39580eb070659cc43656758542071ab39cbbb22fe1af4b36c61917fa0102712c6a91c495256406947ca45303ac67c87310e560e0cb2a922b05c20fe43b896670f62105c01684d7292a48a4ad692792906545cab794bd2c9621c4a5194f9948e31643eb954aa45323a49ac86ff128619fc353928f00da48a4a5f9613290622e45358a1d2b7253e4a7794e31e2553e6b3887d72cd952fe3e6966b1065525607583832caa48ac67c96670f621cc41708417005a52541c784d707f21dc480694f92b5a545c4388a47149a316452c8d5b2a96397444794bea9f30e0cb2a922b0f621cc4170949519f21cac1fc87710d52187c31287010a8204841be819d0fa653e4947567196ae4734589566d96a2473458856678e620b84208920d1962046ca64565585c2134c9068731070a32c4aa081231056095ca9f5555ad0203027c7c03f1f1d53861018330947b590490b40eb81d61cacaaa94e10ab219746d4886d10f6163402e8a3ca9c3555407587a30f161e74398872b2a4a0e0c1fc87711e8e360cab2802d005e59b445488af1d1e21f41d78f1710da0c6c2a0806d2a4625b449592ef03ca189433f950f2c26538445c8a6b13aa15daa87d50f163157562ac963528e63aec01e9504aaab1cacaea80eb0f461e2c3ce87310e5654941c18f471b0659b4aaa5633930a0e542b655eb8a864faaae1c34b062d555626b87a32aca360c398872b005a3a3c8b6955510da3a3c3ce878b0cee1e8c2af85672a061124b0895c32caa59ccae055c390f62204b249626ab83589cb37835123a555567478fdf063a159cb1a552581d655543c59524aaab03ac46a8da9115222ac26d8bb7050e1cac7a35525ab821dc41fc838301d6193c3ce87a30e56360cab287311e8e00b4747886d0abe159ca9295e10a8200bcaaa95c2abc32b2456d8ad115a62b2c56b96a31599570eaf085732b8557864eb89d51ab6297472e889322ad555607583830c9e5554b5e55dfaae22c3aae2d683164d) (ReplayFast.packedGroup 6 0x56645f18fa31c6a574c7209156a94b520c1fc8771080e1e24a524c5b87f2035c31586a51f2e316ca4595170ee227f262dc3212d42035c37286e309b6196401882c310aa205c155948b0d52520c3528f970cfe18ac1fc87710e62101c144959918b6295c6f355e98c1e0e0ca5b559b8c1e4dd4a5bc2e712d5522e19083eb001a035c30684db07f21dc45bf8b9b231259ac3f496a12d46010435f8f9729164d0c01582810cfa563474e88aaa9171afc33f862b04b62edca459599111a22e4acd8a6a9f2f1034190447f85da095c1c64321abd2035e06b800b0aca0f9c1f5847f0642187a624c5e1244911fe4578627083621b41bd91de86435a4406b83e707d6462c190838308fe193c35c83f9080e24ae3b8878b2ab624aa23fd6052d22035c1f383eb23160c841c196a7007e00ec206847f0d9a1cc43c587a52a9a0d2c624447f881a5a9c1f583e70aca003400584070f4a1a9433f87710f16543c7d1867f298e29ac50e86770c4e3e5c015826b059e0acc0f294b72be238d40a2847ead4f5a84a8196a38d6e1aec0205503801a1e943c58205080e49eca8156a18d4e1aac020569dab8a19048475553aaa62baaa74d4e916755a463ce832181ae0f9c2b283210c3d4e7e9cf87008643035c1f385650016581419086270836549a822cd5f298d3d9e7c28a6b196a529c439833b18912f0e5e195489d03316c522904498b7312c6968f85160e2ca45a690a31b2d0c8606b83eb07ce15941c187710836462c7b386bd0d721aa4020832111e24e8c1fc8407081a3a02190cf670d521af406b856507ce106c02086b9001a0fac8c596050016189c7cb802b04d6051c1c1881b1f460fac1fc8771080e10343c487a10bd60084afe88cd10960acc0f2832d1c6a0c8407e8c5b2d3a5a445ae569d90e2291c5268c5914b2331c50f90912cbe455c574969d2b8a1c34b5387509ecf035c1f3960507d6462c2b2867f0ee25a84b51878f2ade37a4a94965d1ece58eab51cfa30cfe1dc4ab79681ad02545ab50c73100160f9c2b286270836477cb1a867f0ee21e243d08af31b5f3e8c5778f8514d632d46d794a6ad03357c7c2567f962a48b45925667acce2bfab3dc2a105113a06a8b8871148e3164aa58e8112561f5ca775675a41a0e12b39cb13201a499c591567184060acab36caff1b4a599e5888b45164259562a18d96ac0b581406b564b89f6142442a53b9a77222e45a88b0316925926592961d94d61c3450e8d1ea317159420d918b2cfd58665a28b5515fe2c8459d8b4f2c26489c68f553591b63b3a3e5c8690c361f2a790c2ed1e415336a9a861b29aa2ec41c6825b04c200c40aa800f299a560aaf7d4bf0c362ec41c3556182aa01aaa9ac62706fa1f4aa6ac2ed2c9153360c2806aa98f584c45c54bb85da59eaa52d64b29154f1e30f862309a6046c01853b99f8a0ad29cdc89505694d66090838ca6630bbc43651538e423a2a7f9c5050a121dba685c7252559340e1768725299a20f60ff804088f7095c0e340d781d6035caff40e185da003a06bc55901c2159c07587a32aca56b443380e10ab21cc47a3802d0abe1e8cab2856710d6035c1c1847b115221ec43e88e3013e20f4b408332907b067ca3c961c88f7219c07085590e623d1c26b802f005a157c3c587a3089255943ce80eb01ae0e0c3b893c708f619dca41855f0a8220f4ab794bd27e24b1472e8d030242342c3124e5d95fe2d3c9988b3a9a0715042af94bd258a55bca41886b10ce340c685c67f0fae52ea681d4a5299a07949d887d7294520f64358867107a5844b3d447b8f3a1cc4435886708f621f41db8f2b253d316eab08c5b2a9524ae72e8d0b2b7111ee46788cd0d7a3eb44174467884e2e5a115c235253d03862b3800f12563fcc3c480eb0ab208ac23d95650abe17ac41e94810e62159c1c18eab08ce454c2af85590bd61a9c2f888e90e0a0384778492b8ace003c07580d70e6208ac23d8559290255942af85eb1a06112441e8417005e00b4435886707064d64495855f0ab217ac41e85f110d6219c1db8f2b299a5844422870501c20ce29acc5592aca03ac755939a9a07157c224883d0ace4e146498d028457159c007822b1fe615643c6841709ae00b4ab287890e6203ac1c183f91d56119c9ac93b8a90f2c8464a8a86a773520c2af85590a821dc4a8b8871148e3164aa5956f27e24ee43f68b13201a395a9dcc871148a312c45c94a30d161f5c5a0500daaea2c4a233c86b10ce40342338f2b270653327f9c567001e03ac45785590f1a105c26b95650f121cc42b3886b10ce0e0c7558467293220f48a986a70c4a0df40e387610ebe5842233c86b10ce531c1c681c70c321d7c469422b8e62159c233822b1fe6003c07585592aca105c26b802f005a157c22480d707064ee41db883d10d6219c1c38f2b0c32533437f88452c214ee62ac956501d63aac41e841709ae4e6e2af84490ee21ec423b96110fd2545c4388a4d143e56e457592c327721c34af7874c9fe7159c007855f0ab2035c11584672aca150407583f90ee23aac74087a11fe6522c62294832996592cb598871148e291462c8c4b2a961fec4798eb11612571472b4ff390d659ca740d51710e2291c5268c591ab6552c72e93eb1d022c3c589923715e93a064388a4718b2395c8c995752ae248dc57d422b8ab2119c20b84d70abe))) (q (q (ReplayFast.packedGroup 6 0x529c0758b5e9787157c2e080bd175b4dac93c4383850e0e22190d54315e503ae5a48dbd16a1035e23f878b175a0c841c1847f119e03ac06b88a70cba2edca3588d32c9a209c8bf93270e621e343c78d83059a00349f291da81d70e0c23f8321175a51ac469964d104e1d748bf932701ae18ac1fc8771178603ac9a7840d25252f0e3c693e51b0615645e153e58aca2f0e02081210c512eb619080d707062eb42ac9375081a03ac9f28bad081a03ac2ac954c975b11fc3c4878f0f1a1cac19080d709b618ac1fc87712aca105c005856507ca18a40a6957925de049463a8de92be9213640d88d088ff0c841c1884d2a5a2eb406b952d0cae2f0c23f80eb080e0c842b283e5109a198c1f3862925de170426d879d0f4a002c092803b059a003401e8bb70e621cac1c183f9297e09b4144838f13c25404afe8fdd05a20cec1a891052b662b344ca8a76aa5b213423f80eb07ce15945e1832101ae136c1c1952d0c9e582aa5bd4b7040954b606b84db06421cc423f80eb0aca0f9c426879d0f4a0034005872b0c5205349778125006200f401d94bf040a09b416695a0a48b21c43fd9244909b11fc07583e70aca0c8406b8bc307ca1dc4314862b07f221345ebc9fd15dd21360a692ef0b8111fe398872b17860c8406b84db0706213423f87a31e8e193c46795650aca2354b05447f8706035c5eb8bb72b320c8423f86152a595666435861312d554b6a9684072a9b0c84314812301c257f2a96c0d70e562f0c26d9579082d5496586851b15e92136398872b1786035c26d884d2af23d1a426c84d01ae2f5ca81cbb70cae56725ebc32101ae136c1c18bd70062046c0ac838710d60bb4177953f0c514f9630a847e97af0e0c06b872b109a4f942038c35178618ac1fc877117ad4f965e180d7109a1cac31583f90ee25594b038bd797ae4a4e4fe951697af1cac93c484d86420e0c3ce917f0e622f0c19080d709b61e7cab28417001615941f28629029a04840189293109a0e9c4558849108a2f5c9e652938e62483417094c8909b1cac93c8bc30e561e7cab280d709b60c8420b85650c52053401896070f421cc431583f90ee2566442687e915c64a4c5a49267161d4a4e9498a1b143e316452694a71bb22c52949d293120e2c0c9338af4a5272d449338b10a0d353c43a9842515fd2136a418bc301ae136c19085650c52053433e803102420f9431583830ee22134834804104a60acc14481e5071e229452e8a1d196a529c5a4929316bd41a62969610909b21341619602a04f5504170827f2ce93a065938b051a3e2d2a690c80d16fd316e212870d0ea130d6b0386151a412f5e129960288ff18a423f896b05de54fa5e1c5591d0124ae14087d286430c843d1892b0d761adc35c86a506422f0c06b860f0c1a182c33f862b07061cac3c587a52bfa0104a5f8bd7176e2fd4a918e352a92531c5378a0b2b9a59725f5d06916192f5e1738e352a9924ae5e1832101ae19fc315838307f2316c32786bd0d7e24ac5db86630cba23545f589cb115623341d382810fd24b34a928b9b00164f9404f87a30ee22b8c61a8f97204e2f5c05183371102509456f89071436288462c8a0b1bf24242813d02716722c3c6fc89d31bb12f5e61a8f9717ae2bd473e8b0e97af2f5c6ec4e7d920e109473e4f9795fe2cec5a28d7b162130d65a78b4729de52bc61a492b81ae0e0c1908c5b0c9e1afc35e8bc30c1a0fe439587a3008259ac4954e81881a57fc0754c5b81ae316c32b8bb71d020fac7c7865d17860c8433f87710f161e8caf6950f2c263e5ca9188b9291729ac822ca1d2aa53e5e06b8c5b2bd22eda740c0d70c1e0e0c7404c5b97860c8406b860d0c16136c1c1872b0f161e8c62d8f911f1e1f347cb84172c12540a740c0eb1a4311fc5d8896a98b70c843d1878b0e562f0c06b860d0cfe1dc432986a7297e543ca4194c714d628746414bc38f3a0c86a458d210d720e0c06b860f17862edc19096a317ea316c32b867f0c56548c2038e810f1e57948229508a9f30aac153876ea08b5524882965d15922f2c5684e818ee23a0459f8b5716062d7c6fc8cd5298d3a067408871148a312ca638b4317962c1a740d04516b5348662d80d71786195c5db8f9729160c841f583e50cfe18ac1c183f90ee21cc42038e810d7a1afc0208d2110524e8c3b788a7296f0a9cb3d4d219a422cfc58a8b2516922d5c6bd8b029a4334849338b23163a2f2c57b4d2196262c4457a8b0d161234845874e818642101c06b8bc30cae3e5c62d948b0cfe18ac1c183f90ee252dca9188ef139656dc3c78e80a96f2edc30794b69ecf0b7c78b4c5b95de53e43c48bc30f421cc4a45838301ae183c5db8c5b2d462fd4a918f970cfe1dc47b394f915e52fd61d38bf498b753e406b8bc3176e3e5ca4583210c1e0e0c62d54f981ae2f0c32b8bb70d7a1afc46b952d0082206c9864daf85be532262dc67f0ee2101c3c494b72a463a025e1cf9729160c8406b860b0cfe18ac1fc877118b62f0c6d786b90ee20fe46d783eb2ade49e4a7c878f1bd21c22a7cd56f290652963b896809b5f545cae8967329f221c25e1cc5b294a522c35c94830642035c26d8f970cfa05640ab83eb0cfe0fe43b887310f421e2493c8daf2a920b7c5e154a581ae136c7cb8c5b0cfa0564a4583210c1e182c315867f294a0fac1fc87710f12) (ReplayFast.packedGroup 6 0x41a45ec54cb83b22eec0ec82e125520784a6b86230c3e046ca658030a9af1dc447988712906291462594c724f252d4a7f94a2a0e303ac3b8907129ae545c43488672c26520c9b592a9189f0ee4627550ba2fa29e2a6bd4830cfe5a02838c2e720e14be62b290f58c46187c08d84a7006141c683890c303a655f26b9cb4b16a62d645828041001e48dc2568d73164d41c6075961329061dc483890f510ce21a438f936b02464aa41c6896b0cfe099c153961b2a2d4aa60918bd912d60e1c314937511e60564953c4d50cf949f638e800ea1ff046c94950f58ee203ac87a9071a0e2545a87ad0c30ee203ac87a81e305da27bc1c2838d02964a4a4b8c9710e2d12064798480a1eb27bc143951720e22eba5c5cb8b001d430e06b873a89031c142408702a0e30ee4aa64f298e760e0e4f7838303c52ec6af1962a81d703ac38d87a101ae3ca45d84e8183063a025d8c71b06423114020873b024227bc5cd8bb103c60f0ca6a4bb1850e075c5d8838a9e531cec0ec82e12a153a060ab806a9cf3150c7214d79948a312c5268a1f11763e0c42c8e80988b204479448f38caa57ca36ed2f903c51b4e93b85c0864312c440787cc81d72bcc07583210cfe520c3cf87a10ee21b4c5a48b0316a22c943fd86d59cf2241a369c771290619fc5748871149a291450f8c4b1a5a22e445e8cff0ff62bfc5908aa321fe109477790c31b2d079e6258d2d11721fecb3340eb864219fca41879f0f42035c3b8855f0d4a1adc35d80eb05c2079ca968123011e49f20f3c77101ae1e843cf9483064219fc35286b70d7603ac17082f106ba079c5a48b1516ba2d4459f86410ff64ec445c81e514de282c36b952d11d61434af3932c83cf21c45238a45149e32d452c8c4b141622e447987fb16962bf45878b391d3655c4838937b114903ae0758b4916a24ec40f282e724f24dac9ce932c81d703ac2af86d316962a8457e8b4515762ce4020833f051621dc15a8a47148a293c52c8c4b14163d8c45e81e702da16242c885c900da034454246d381d615ac2af8871148e29345228a4f196a29646ad8c4b128a282c45c88bd19fe0a7498c87fb16a62bfc5518b3b1d361b4c0f385890b2217240368a8701a2004c6bc816d0dba2e1436a8ba1073622920f3c8bd11720a743159375114a1b6413792a681d731145a48b15154e2c0c5ae8b5115822cfc32087fb276222e40f38a6b14d229bc4ea8a1d14b2282c5e680eb1e9a41c420f87df172d31164388a47148a293c52c8c4b141622e445e829d263223cc3fd8b4b161e2ce47b1957121e923ce45e88b9053a2d4c57f8b1116761904954432195e6535c19085590f3e1e8406b95cd11e6574462295798b12164404a85f2988b4dd40f0936b0e7523ce3b88c4511e62d245818b51164a2cfc3fd961d1d6123ce3b88c4529062ba44388a451a5a312c5268a1f11e62bfc5908aa31676338c3458425234e3bbc6cb90ff218705b442f854f218523ce3ef8871148a312c5268a1f148e29643fd8dbd1b6a46943ee88f32af222e414c8ab51e9a2432ae8c2e10ab200240918bd9011e41a432d81e12a8157363cf83210ab2341e93c871d0e3e341cadbd41326d556864b59374a9af0c842ac80d70ca626245ec861f0b1216442ed914f26d61cec0f081d91056532e253800ea77312b400752f1895a01028edc12326d545ce01792f086432bcc19091730f3e1dc48ed8b49162a2c0c5a88b252d6659128edc7710f421e7c19091732772035c8ed8bd926d6535c71a51db8ee21e843cf832122e621c45238a5927720b84622948301ae18ac452838f23b6532c39681e103b2567671a86131759532eae594c8a3b718ac17080090ace048c3148bad09aa476aa5bcee728e14ee657994b7188a520ca65959d16a25acc3fd93b8ab3b532ca538a4518962b8cabc88b70ff659b2abcceb111e545ce190879f0abe45cc30f92770b8216e405b85f4a2e7157c19087a10ee245cc170886d0e3a1c7c39695cb0cfa00bc83495518246003a8b9caf311d645cc1dc8aef2a9b5544a53517385ce3df41c38385029a19f401784d928e20aac1338f2b22e541a631484d5241a2eb6658838b0552099a4cec99d23490c861908bd90f3e1e8406b8bad20d20b84a96554387725512a96d36b10da535e39d8565299f076400750698ee252dc1dc82e720d152deaae94a7148a312c9cfd54515e541a69cf906915dd4e7e3b894d703ca4e7a834c771294e29146258a4d143e55149cf81e515d236d4590966d116e41a29cfc33106720d6c07380df273d2eb61908bd917594a4e14383b6978749dc314812317590c86578877101ae1e843cf86550cb200c43158bc323b60c8422482e70aca0fc443651dba41a0b840f09211063a1cec19d806d0e3a1c7cb2094b723b60ee4aae8873148e291462c8c4b2b9e37245948b1f16421feca6751db85c20ce2190c62b29062b8c8ed8a5d14d62294575838f05ce0c84acc896b070a185413f92930e3a0fda8edccb523b6529c5a4842516054a4e1c28257296e515a5e1c79f0caa1964018855f1786483417081e110da0c7438e871f2c821704683d2771a0e003a5e1c7710f421e7c32a8659006218ac5e1841924ee476c5358aeb25260c861dc8320a5274a4ca41841923b62974452838f175d4a4e2af86290246095c129800f087a4f928edca1d196a)) (q (ReplayFast.packedGroup 6 0x99c1538339014643fc5ae8b51167e2c54592888f0c823ce484c50ff90e2291469690ff2b8a35dc8f4ceef21322c3a8c4c71f10d2476c5d64f37805625ac1d08123299130d68bf86b90cfe1dc43158c350c1e18341c7920d07420e349a48267054e0ce405190ff16ba2d4458a8b2522ea3cdc84c50ffacda21c45238a5922ea5a4a6bbcd77160943d61e2917f0d7a1c74434936b024625ac1c383b7005a0564707c4b7245535de57a864115f5341eac18bd883cf035c39d8e0f01ae1cec0f387a101d627bc68381e31aee078c4f783c505da430687f838c9aef0bb406b8d770716212408d886d0062187426e508da77254aa730c6bd261d30d61c3860f22fd079e07580d70e7630d40f38e0f83b20b84abe41e791be1e844f781e703c64dd41768f7d1c1e0e2a0f3c7a113de079a61ac0d70e7603ac61a81e103b2398490684d9296e0f14170838d0c2638d2730c2e12b39383e309886c986b1e8407589ef186a341c0f193751efa35de176838b070a046c1e3950700620b2440c852710a9341e3d089ef03ce03aa61ac7a113de23cc0f3c287128103ae06b80eb03ce1c6c39d8baf0c2a212c62789dd176e22bc1d4803109565a6a4eec71b050e57e461a88ae90971c6c3d08845211918568ff88a883cf03ac06b87710c2a079c42588670e3a1c7c00789dd0f4e540c454949917b219fc35294372a1d2776425871f0e3a003c09188690c2a03aca81949919f222bc5ec83a70d4e1aac9ce91e89097079c30a884b0f4e49e4abb41e78c2a03ac3b8961303ce1c2c43388690e3a1c7c4ee8b4916ae2d449b588950246341c3d38b031c1e52643158bb7074e25ac74083b9048a3a446bb8a690cfe2894314848f0f89383e32b8bd90cfe1a94b248dd29a0f2d445a48e0f0cae33e444a865717b219fc35386ab276201040f283c128ad277630a80eb1c1e341c0f388670c2a03ac32b88af07520e9c01889dd29124c7c251939c93bb1c7c43496130ee24dac0918bd9071a19fc352826703ee48e419880a306760ad44ee88951641341e0f3861501d6035c3b887b11a0e383ead194989a0f1c7c38e88692c26195c67c88af07520e9ca538031148a14bc62584dd1a0e19fc30d88c1077247a2683cbd926d5079e30a961301d6035c3b8873b03ce2d245a8870d10961e9c0e981dd16062edc4549499115e0ea40188d07001e159c5ec94370cfe1a94b3f484b81d6035c39d86150cee1ec44259499176e0a1cac6484b975e27bc32b88af07520e9c167803103c614bc0da84dd0946508473041e781d6035c39d86152c261dc442587a703a607741138235176e22a4a4c88af075200c468381e70772563c33f86ed0d4a230426e8a6b0c2e34bca1b9667112a383a0f3c00f0ace2f64a1b867f0d4a0cdc051887113ba291458f8b21112a079a683c56521ea129c3768296909703ac06b873b175e185433b87710f6227bc42581d7036a2edca4c88af07523f14167803110e614bc52284dd1896128caa18e6090971cec5d781e3050e1b5645788ab0cae23ba30acaf30c2a1cb438f871d10d2219c07593850f3e1e843b886d526d6048c4258cf922de329c32e9641010e0ee42fa94772ab9212e5a888951692212c33f93b103ca515c1dc83c307824304aae484b82462f646838bb72aba0ee44b546d58c2a1cb443480eb270a1e7c3b886d519f20e948b7862b0cba0c5c036833b10f22914625884b0cfe183c65383b92b9e4a1c45e484b8e3e1c74433800f0246329c31483b924ee504c7d046d58c2a1cb438f871d10d203ac9c2879f0f42035c3b886d51096462445488af10920ea41d3803109ba186ca1091e9871a436ca2b5189976e183c1d3896b1cf65834020484b807a00fc00786b72b06048c5db896b294e0ee48c446d58e3e1c744348867001e048c5ec8629176e49dc4b583b9294e504c8c4461595e603ac9c2879f0ee218545a48b5116061fec44a9279293e1b5459246158f42035c075873b175e27bc9c2879f0ee2185417681d7036a2edc45488af1092211442583a9006213742518e6107720ddc8f481872b8147a6311855f294e46265228fa198965364a5691a52c013986176838d056648a230ac7a101d6035c39d8baf13de078c14388af1d0218540078e610c16183c7d0804107820e0a740c2ef24692ebe67c81e1176d185606b80eb0e764e143cf87a10ee2078c14388af11562124422800f294e29145268a1f03c60a1c4f78e81175e462430a82e7071546261e093e4975f078c14389ef175d3a06256850b083210f4173838507725364a568dbd2c01313e2b2907081d7313c38d80eb1d0246248f494cda5b6562a8f4d189297e12cc30d86170c1a12aca6a94cd2bdd3a06627871b01d63a042b285672b5a12c430e8bbb04c653543e792db10653a0606b80eb189e422c38d90711d0256b4a9684ab0962098c0eb87cf175200c441992db23d13a06177812325522f6431495f925b612ac25880311d020102a96c0d7294b003c838c4b307ee1f3428394be989f313c075956e989f520c0759071189e5294a8b94830cfe4654a6354cb996a36daa52d5170e5a1c7c38e886705c2529419d9211005e41a400754a5ac261dc44338873148a312c45d83b925524daa627c0eb2906313c33f94a4989f41c406b873b01d6545cb0994830ee2313ca6554d7a6ea1642834c2e10246) (ReplayFast.packedGroup 6 0x1dc443880eb02be08cc3d88f05040e1c6ca89847f0ee240842798cc90e121594772c567001e074c39d4cc9948a312c5a58b0516b22c9c3f891a7199113ce5228c4b117613cc16990dc8e1311fc075815f04661ec47829021148a312c3b894db148e2964103871b0cfe22dc8388ee51c3a18ac39d861f0c46074c0ee84ab0e12003a772cabb15623b9455a50218e363bda4c8ccc713213c16103871b2a2611fc3b88ac910e22b5c56987f1149a291450f8c4b117622e40b88ef7159a109468f869d0ea61c4414c88fc9def157c43682e905d65292772c69d19911c2608c803089e7291462588bb21ba420465a839509e508ce075815f0e121dc41198e7590e21e9c6bcca4d143e554a119c0eb02be544c33b87090ee21e9cae48233040e584c6bc8b4b160a2b0c5ac8341151a45f45a0851b16ca29345228a3518965a3442190e31e924a5c77b4d7982be556a119c77110e6293450f87a72aa6584c3b88873148a312c45d83b9148e331c1198d7390d24dac05e92388467157c43682eb05d21e9c23f873b24b607240ee8227046609ac19b82b3017e35cc609948c834f157c2e586a529ca21b42198a1082bf03ac23f87710f3e069c38d815f169a2d7c5838d790e7607840ec9343095612cc01893d9001e1f042b3811901162c6403580a31ece2ca42128de29af32d8456e87a10e3611fc56282d3072a1cec5af8aab158a0cfc3b881c91dc9057e23f815f034e1c6c39d81e101d607646bc4e4f8e3638d26bcd343096627ce5dd8e4f001d1f062ac809729ad082e08c862282bf03aca8981a70f3e1e8441b847f0ee2057c5ae8b0315b2082c882452190da27bc0dc82eb1736003a1eec903139a0f72105cac115b20b4c1ca8aa716921c6c3d980cb09e6260c50e87c1164a10944f9852115822b64169839511761d4c534820b14b2263c18195dd223e05042678f5893e7260c4c8cb7318251f062af917d15160cf42b682ff162a01b487444f3932229ac1b590b11175057e07581a70e360c843cf87a108fe1dc4a8985f702be1f0488286cf10e2291c5228a59198e263c62589f316962a8455d83951c3a032c19f9043099e13cc6bc49f390e229146258a47131e296438d85f713e62aa454b8a9115360e5470e82d3234e33243f487cf048a28e41b888b721a604dc777894b02cd33262128a4d143e35e468f875307760ef491049f390e21c6c29089f294730e54169836a93e735e40658aae8f831c6c56d8ac915a62a4c5568acd0a420cfc4398a451896469c6968a4d143e10947828f83056a1d4c0b781e91a4d057e0af85f713e62a8455d8ad3072a0b4c19f910510e61b3c8be8a47150a296466381311c3a410c3e049f38abe1654a89871b0bee27cc88286cf0d4a45f46648a390fd21f3425992772826170405f966099932a44539839505a60d04097813100da47dc54c4a3998c221cc5228c4b1176032c51c8ab098c30cfc1a18a7494730eec1de80cb14ea0d0c0098879056a2934522892d1ab6312c51c49f38e3614845568a93067e21cc5228c4b149a356c4848ac92a260ad445d867f18c22b446648a7720ba5af44f94cc98d1e05c419f8873149a24240098a011a4d31860b885950bee1b3c8be8a77002628044968a399992108c22f4a0183d2412a290c7e91471126e1a18013014e21dc5228a4f1a5a25142d2816501a50f7622e845f098a14820d3caf3034e2bc21afc5590ca6593a0d3c1a701d62bbc3b888711f461e7c3d08771149a291450f8c4b06be2a845518a970ff636f445c8907083219fc4ce8a9a86bf1dc43cf835f15d10d8616f855f1c6a1c7438f872d147a519a1afcfa318c229146258a4d143e291c5758a590bee1fec3868dbd1b6a46943ff88b909de0ef41af91ed099e1f7c1b08597084e45a416d905086c30ef448190111402191c350435f89de1c343fd8a2506be0d848b487c5212a0f7424d89c121a531865228c4b149a287c5648ad315aa1fec6de890711721064566867f133b157cadb8e34834f1dc407587a10f3e17dc0d38b4d16be2b74aa48b6116aa2aac56282d3072a1b3c19f812f10e6291c52c8cc722d2387483d856f0f833d143e041a79f4617dc0d38b4b16ba2d4c5548ac329fa0cfc367899d10e5069e73a8fa3034e2d245a88aa715822b640659105072a55748d2855f0d4a29a4311898f020240820d3cfa30bee069c5568abd157644143678871133b29345228a1f189626720d3c8711f4617dc5238a4d148a32d452c8cc7131e287c62581a7220a387436784cf21fe31844ce8aa298c30e54065907b067e3e0c279c8bd09e63d1463041a7948a312c5268a1f148e32d45648ad315262b54af8833f0ff6069c6de82b5120e1064277841f0cfe05c456690510abe0b5c2e09169014602dc02580d114ed43fe5509189168939d631590ff16be2b745b08aab158a387419f8e74a1ff43fc0afcadb1552057c56150ff8c5643fc5a48b512bba2a9c5608ad914ae032ca7950ff8c5617dc4388a47149a291465a8a59143e312c8f690ff15422d1455d8ad32313032c0d350ff9f4643fc5568abd220a1b3c4ce50ff872a2a4c56a833f0ff6267438687dd0ffe469415a8691133127ce4f994faa1eb584c45d4f39a6ea303a79bd3751b1d30d68bf86a90f3e1ae433f90f50e5a1c7c38e886910ce1dc461a95791e6e46241c79551071a)))) (q (q (q (ReplayFast.packedGroup 6 0x142a85dc0eb0abe56340208e3506c21c7c1a485f52a7536de07588df0ee221c452387a108fe3f146db862b2d7a42ec5598641157142ee4c78991276e219c85d4a39912628e2738c84508fe57a47d18e7115e14d7e16f935e9ce311fc6c793750c561dc49e68db703c239c4b064db79b6e32148ab53cd88fe363c42295e90ee239049e64d8f9b1e429c0bf9504a79b18ac9ba9157114a07841c7873b279a09b638f826cabd31c6c96d95e78f9e476439d552984c2206c1e38c452a521f42af2c2ef2b4154b646b952cabc70f341e58e610081577644e92a8aba7206c02055d1877223429ebc3c527ad57366df8bb7074e3702ad0c60f2b41570600584b6ab4753a45a9559d8796470aac7cad3159a2b24a6f8d96ab1b1ae40c1817f0c52562e66486d2ab073ea4007555d8ab2188ca8285909c5f0f2c717554d878a38baaa1d52d0d7a14da99ec02d005e4cf2a96c80d1195462e39384b3231554ae07583c522fd54a63e5917e8f8300ac3e0533da67a00c24ffc56513fd43f6007808b2d0e003c5dd82e50c4601ac33f86b901462b8c84c85a521fa2c3aa8ec8d7266d02c6058800ea67b12ac99e550dac6a429aa81c54319a153f6975853b09fa1f32a79caad068229da668c89919a23fae44c8feaa9cb177c2c454d9976a535e33088a8a9930a1c142823aa96f12ac5da54ad8abe4ef2a52c02d2041527e25184a708994cde99b88a8a77b15942b393bca913098c0e354858e52071aa36c14f02a20c6278dcf1b27b141ce839946d11e9503642288aa88f70bb423d53c987860e329d8c62902ae4a9a9a4c2ed07154c2e1548386a5530b4c4aa528b84a60e1293fd27f148d4a1e12287c4a4cb20447df4f23912a3c8a92dcbb70c1a183c1d3825b2c0e21a41c5523595a20b4c55c523385d24a2a8ffd17d001d3b1629b8ec4a3fb0a6445d51f78ab216220edc1db2d5d46569ba8f370c3e12ac41590a6a2fb1ca4190917d008146260068727281945f6408963ea277054438250ff82ae00c2874c2ef25524c2c02050b390ce1844b0350b192d63cda7d4c7291f51425617792a8a10307941985071a6ea4f22825c4ab0a62103c32d84dc9e0b3c147ab9484a04327844574f05870e0e1408d8de093ff1c9c4ff4de184b600c26b9cbb71751357625584dc9aaf0e749324c4f8c9640cc452499d82ea1b560a3819c8c43194c8fe44ef817a10cc0074423a58a2d2a11acb471b6a2d3a075c0eb15e5082e04790a682bf13bc4ce40eb95de11fc0af84230e361cec1058c4f01d61dc431081df03a6077411b823526862edc25588af00620e3c0aa81510296429c6af902b0daa217444c800f2466543236ac8b90cfe561a310c47f02be108c38d873b041603ac36a862109df0a1c38d81d913c212ac9a1442395de03ac0af847f08460b7c277834703be0c6cb5789e10cc21cec433871d0e3e58d4b2084a32472319498f8cd2933b07844b8cbb7115d13be8ca80eb0416548c87a8aeb1f0a1ec4211961302be11fc36a89e10cc222a447786cf0a5e13742478ae90ee221c438681710bee291c5268a25143e1f146de8db504e60a540d684ef125a165c4f2836712e20932211c7711aba29ac4ce80eb0416548c87a8aeb15d21c343d38adf07723e14b09815f08fe1dc421188ef115236a45db8de103ba35cc39d44238bee1b3c6ab8171143e347c3a6874f08462da614c892c933b082c07586208e1300f43558ebc8417057c23f80eb04161c2438d873b03c207645db9343115e12ac4f047098e122bba425cf8515ce1a2c571470982be03aca91820b03661e7c3d0877110e229146258f850cfe212ca568aeb0ff61c22425c2df0abe0d847b3899d17de0d2493b923d0c3e54ec32e85f48e1329345228a1f18963e14573867f0d161c24571420b82be06cc075879f0f4211fc3b8820b2a46441456c8ad3155a2a4c5648ad515a23f14a5387fb0e1a291c5268a45056a331c50f867f0d161a443478dbd225a1ffc5668b850832107ca09936b11ee1cec16b81c912aa012c180420b8e361cec42588a911560a1c5db415f82be2bca0d3c64b0c92245a0afcaef034e03aca89815f08fe1dc41058e9310e229146258a4d143e1e9c87a83b92aa635cc7b3420b8416069c075815f0ee21ec45b488709def57dc3e74c6f815e003a60fc2df0e760c6c38e871f14792da6a898b690e3611fc4f9cc4f0e7607644f94b69948a312c5268a1f148e1dc4b0990f5298e0eec1de867f16d22d2c5548b530e1244b43868dbd164e165c4fa82db13c92da65228c4b298e19fcb098a4d143e1dc457687d7168a1c245238a590fc60ef41dd8a4518961f843eb8b210d16469c59d8923202244cc905864b16211c267b38c1f2b6d082e0758adb034e544c0af877110e22b4c56b87f108fe291462588b90cfe56f438d8f67159a3ac4568871b189e1cec0f081d9268623cc00784ab0ace082c01844f38e1e1d32119c55916d1069e075815f0ee208cc38d87090f4e55ac63791052266069cad9956b2cba544ca94951d148e2914279854314b20eec1de8cad0fc6248c859920a98df1dc4a8987a72cba11fc5698a93155a1fc419f966910e6291462588bb02e231ba664c5c108de16ea637d65d15a62a4c556833f10e629146258a470e363bdca8e91a70fc61c6c39d81c913de31bc3e787d3096220cc145913a8e13) (ReplayFast.packedGroup 6 0x1cec14383ae845308a40b98e690c46040407585210c3e1dc49d6958711a64bc41dc8a1117de22bc8ef80610082485c251833b13c221e4523898f2b15571e01684b6ab1722bc1c78aeb158e54ee44e836d27670b4c557422982e606cc290822917e139d60ef95c69cd306cc0b9852101d608a423f8bf1176e198c9d695871196010416688a7267a09b45088e6897e31dc473a4229845216be311861f2a42562a114c0eb2766198c11487b119924bbc3148f192b0e02f419592f117e108a646588a70cc22edc78c847f0f4e077439d960d10d21c7caf995b704da54ec11c82290b5e0cd2afbc65d2ab957d6b5888aeabe32b2ca6f8574abdf4de457155878796234a9d9d58d1e314eb61e688d2a67b00f400584ad024a18a2290c17301d64d440b981b3267a1c6c075847f0e76057c4f787d309561f3c4128b9b1b721ec497585210ab2157c30e8611089a22bc45493ad050e231c018804102a24ecaa2bc8af0c465006143814b006114860b9933d0e3611fc39d815f0a414cf60b9847f0e364cf439d8bb72312077c0e988af075e052cac353518cae324a0edcbb7114e076a0b9caf1036605ccaad534f86920302953c8690e3a1c7ca2b4d0f85a629644c795d92802343a8f4c503105d4656283850307ee003a81bcd7910e13b9601e803b105d120671a8ac282e703ac8f4882502e61c6c0d98ee50f6236e481b847f008246542b28567001e1cec0ec85650ace003c43588250e361cec8ec81d7036a1f4c47984ab0c3a00c40cb8481118e0ec40ad90f10139465638d886d0206422c13f8b9b1421040e47981030c3d3b960b9871b08fe4cf447992491dca46528f4c0eb217711fc85d51d183361c028cac0eb02e611fc99e88f3232a187c081968f2175465623f803f1046474281bc47f226646543d84e958e1a57724cbc50726a105ce95381b301d605cc4788dc2885f018474a862909aa188a0b9c1b32be21ec4af78fa3254e1fa423f80eb0ee200f427e85070a064d3c0b993ad10e2291c5268a45143e34b44cb8b5916962b6c5a08b1715522d4c593898129e21c342a187ff225a07944f295dd05a20b6c56189f506921a342178334932f2964281803d1f4611fc4cb9037177647a439d81d92bb140de314861f029a40da4cbc86710d21cb4314861f2a0a18ac452838f063a57620b9c47f0ee21564aae86290c56197c0809505024a163c02185df10e229345278cb5143e282caad8b5916962d045548b53164e2a344c0870d0ffe44b44fa868d132e029c0c68172abe34a9c0d995ef2be24b4ca6980eaabe71c7491e84b7269d57c6953850701d6140c9a787a72bde06cc3b88c8390e2293450f8c82a75b17bc9d655efa54e03ac4128823036601041e694d2abcf1c6c4368a112bbf4924ae6d1732311550e732800ea92b5254a95c5592a531c6c88b5495a312422c9afc27f173546562ac9195267b077484552a783663ae407551e9a01a1f5cad151d18e36579a87ed63f2d32003a85dd5e911a5425638d8f789c134dd4845827f0f9d09b6845873b04da0a226e1c8cf05624cfa6dcc8231ef11a8e8e886a298b705e40c180fc98af3324afd92ef0866370a61ac4ab2c792f5e58b8b271b362b0a0f3c8d71b5106ce57780eb03662f5c35e86bf03ce54a402041e783ce4f5c07541e781d6573423f88c9186a079a5ebd52b03652ec61e48b6f801e1bae2b3909486df1c6c19041b38f3e03ac0d986bd0d7e1aa41b788d71b7e37045db8661050a14dcae9885486df03ac0d986a90f3e1ae435f86bd0cfe1e8423f877116de0dbc4388a451a5a2ec43758871148a34b45278a0b149a287c56f8ae323d2028c85d931517ad1bae38d880d267a550c375436f95e20dbc7d186a90d7221c45238a5906de156435e844b18ae55e4738862b0c1a1cec452901b10d21c7c1c78e09001d315e98b8c5a86df156435486b90e3620343e78a1706dd2dbe07581b30d521e7c35c86bf0d7a19fc3d0847f0ee221144648c5715e22dbc4388a4d148a293c50f8d2d14162b7c57191e9014642ec5ebcae315be0b7c19c81e5008207f45dd8e350e162f5c6dc95de97af2f5c5738ae91da61d4285dc871148a34b45238a5915be2b8c7d191572bbe59545704b6f81d606cc354879f0d721dc42ac847f0f4221144648c571f46316cabc8e3526be1c7438f85f316de003a62dc871149a287c5238a590ab23f148ab862b1146429c2c485f3287a03c419b833303ca0b444998abd15762ac462d8ab498af1aa435c86bf0d7a1c6c3e787cd2c7e12cc30b860d06de21c452280411a5a0954a4a90fd146d0dbeabc8a3683671e7c23f80eb06de06cc46b952d1b7e37045f68bb70cc20a1414385370e762154433871d103645fc02084b718ad0dbe075836f22fd39c60f093752af10dbe075836f2bc536de0a583b48f731354314436f95e203ac1e592a7077239c43b880eb08fe1e8446f88450f3e57a47d18db710e2291c5268a1f131e42ecaf995a32d7a2b8c56f83b908fe1dc416f95f1071e57bc38588670c4604041b787b9120e5a7458755f39f461dc44388a4714b211fc452838f2be30f3416f95ef10ce1cb4b178622a54f0ee473880eb08fe2114af48fa31b6e0f2c3cf80eb11be39c442288490f4242ec23f83cd05be4a9caf7c86d2bdb1cec9e6c5650ace533a953c71d0e5a112402095cb254e)) (q (ReplayFast.packedGroup 6 0x3002b22c357134d1136b2280731dba59b443385670aca556c39a92a723e64f149a0887f14561044a7e8db9089a122ab36d5e72ab53a9e7539156acd354fc399559f807a3b94469817f2b3e188c31484d5288a12dab2ec86d2cb706e439a564986b2269ab22c8db119e2ffcb1ec8192c67206c99f562f8ace1594b16cd49001d58761a58884ac3710642868482a66b18a48b984d526b64cd433e46d38abe1744020817f03061b4c31456199fd629a2a00d53b06320c6c8b69400ac1b0b7c2b3856523e64a9c76c553b80b6052404d528d8baa4a32776c2d110c62f965f2831898032bcca898aaf05a62bc48ab8a5d12fa28a62a18ae2824b136442b4073824a01cc51485591b52197443d8eec945301cc092953b1b56195c09287a30f3a54ec600807311aa22ac1c793370f4a11fc4678eb50fd21dc43158bb7050e422c903873b25a62eec38588690a06148490b833b06a22bb45148ae92c1a5864568961b16395866b0c8ae32c370b4c2a189d914f62a1c44e8952ac332b345498ac92c3229dab06caf515322c24a928a7d084a5832514cabb15222ad45588ab914525866212851b2c1b004c51f55bd919e562e1e682b1174954ee092807322024c4c092544f817a485a989c7a52ad20d863d2847f06960d8468750bb99c215ca6aecd5d2041411647093369a1f1e941a595fb1c6901ce0398ae88b371e940a2407395e2049423f859b2b1658343d18073292a3e8ca27948d024a15646008d0f0772233c43d85890c56455c8228a5c9a1f343c4c2ca1b2aa5166eac581250f46583460087a500e642ec46e94cf15e2237446587e92a76586c7d193132b7a1dc478982d3130a166c54b8a9b2c322a8a4c2c39505a64e6456f87710a86261421292e5150d586e46e9340a1772bc4ac5955b024a562c3d187a52c1a300423f93412c3621f485d8825118e208c7ee80410896579c05c89ff23e6003c0da9206ac3704943d283512c36209446388230f0e3f72b0dc8d3212a4c5a9a0c8cf11964b549a0560dab1601ccb068124ac331c344a9553baa762afab06caaf158e582e3d2814515e554ee56b8b2316262a94580953b1511254e4a98d1e9803157c6008124ac1359745ad560596b21fc45b05603807a596a5ebcbd7151958060f094670e751f06b0987eb16a901ce0398559024a0d2c16f847f0f4a1f04afd93e326ea00c4902820b0b1217841da831703b2485c00784a72aa957ee3968c1ea9c7156432985d90b1101ce092958b08fe1e8c3d2807329c62c5c5828e952bf62c9cadc8543084a28844d185a301460d2c16f92172bff07649034e958f4a0d2c74a55fb824a350c43d85aea9c704943d2958b0696556c74ac47f0e3638d41b0d3cd183d01ce09287a500e60d2c1b04a3f947e1d32039d58d024a1e8cac5877100e62d6458b8b27160a2d845a995b90a86109451089a30b46028cafa4073ab1a04943d287a308fe562c3b8807293cf13dc268853880e7551c7d18e9500e61f5c57f40739f463a541a5961305be1f8c3eb87e1183e2b545518b1116420764a718425019a485c05185a313c6279c6978a1f14d644b468f88bb10c21c3c03990d29d2b584c1a58b23169e53bc58094af120e1c3452d8a1b07723a5295ad2b5242d57c67d1956f29721f5caf855f5983225b40f283b91bea0d8aaf8d6191642217c72e54b9964653bca5194b8abdb0b8c95a55b586ae179c048819b28f127ce38d89f2ab1b1c6c23f95ed1c6930066a1887b119e16bc465958d25b2300252dc96d0146296aac5c79d0249553e19e8994aa770b4cb194985930a15b2a67c5e71a7d4a9e0da800e9a671094699459b8b362a6a6a1c55f1a8616ea8efcaeb0ff636ea7aec5590ca61764776c0d70b113a5677689e49bf7028c4b68ac294b7296c2d181e513be0cc416889e49a8716e493b852099932c443fd8b1898af208c84a4bf19a8637222d7c8cb119e265c96945218c3e3d743144125824a2bba237c7d9122d119e92482cdacae188a0b9c1d70e750496092847f02e6159c2b28867299e1cea114d3e3176d05ce092817310ce11fc3b88871148e331c11482cd1f8a22bc39d838f03922b1c75b8aae859b159c2b28867176e1cec0eb800e845304940d985210abe2fc2092c17301d606cc29082291dca049445486230c3e231c28192cd115e5ac40a5962c84db2d1ca778b4f1d2a2afa092c1730cc22edc0d9852104523b940928e3505be07841d5871d063a57cca828628824b03ac0b981b30a4211fc1148ee52bee16bc3d886610cc62edc137846f0c561fa43b88fc5294e291c5268c59143e049443682d104da2bac44e8ae315d2553c570426d95962ab45e68466824b1dc42d780eb02e606cc290847f04523b94afb87b10cc2198c5db826f08de529c5268a1f148e263c62c862b0fd21c7439695f30c520404092804308ce09b415882af254d09b638f82cd040a09b4953838f077254ec575446795a62b5c5498acb15aa2ab456695b52be2260489684cd00fa119a237c47f0ee2265c6648c57016e11bcadb8f6710da1cec7e294a705a207245238cc715c22abc6fd8a788b5f03ac0b981b30a4208a477291df1152188c30f88c70a0616bcafa952ea3bf03ac0d981730a421e9c23f8229176e19840ee873b23be562aaf9c503096d562e3b89036a3bf265caf94ca3a14e328c4574e69915e) (ReplayFast.packedGroup 6 0x4eda98dc55726354c8638c9320a6571c7c9955335840642b20b9c71f02e547de32e91f6a60f1414a8d530185c64eba494c03f125148562c3921488a31c6422852eb9166544a0bac1752c61474e2d991d2a3c70f9c8f14c3985a619044498c391c394b96266840083d71fd40f5874ea5a7076c5775227aab62bc26a1c68b1e45328646b95e3233128c60e48d14931b011c127432391a60ccc40d88190f0d092eaf78aee83b701cc12581db22022634b3f855f0ba216ec444871b06463c5a4c6c1db131a01ccb3f498d931a01cc12585af03b5263612581db146201cc76e884b8e361ccc20894fd0e361ccc20889c50e6a101c8ac92a7142221b48f993c5069e21fc4f7848b271e141c4c646d395ce2b8c34595028b5f1c6c0af873483b701cc42581db0abe17542dd85b90da6350a0edc84b03b601cc1a888890bd216bc16f91b725ca077c90b80af001e4dac2b28e348b5f2ba44258351049601cc44485e91942238c51885af2a022bcc9698ae715c6554c9138adea5a72b5c16992d2a5cb358c30f95650e794b4ea778b4f29463fea425c1db0496212c2af86230c3e5484904c5bb26021702425c1db049632844718a3100e648244258ac6a34710648d1520986960b7cb0688890c46187c71a953b25d6356418c81df0e5e2784a4f920890972b8c650824b11c64b4c2d78ae103b601cc425870b22b244141a793bd0c3e21b417496689097150ca91884b2c322aba969c5af15e536de79289e083b7092c65080731b6e4b4c1ab88a7176e076c16f8889062e0c640ea80dd242d4b4e6db8ca10496229c5db866111c628c403981e10e6a1cf443388690e3a531418b831d082e007443f953b0c524bac75d84ff091536de650824b176e18ac47185af00e64b4c6db81dd2ad113be2e885bb09de16e2969d523158e2abc57082d3220a077439a873d0e160fe451490ba9b6f157c39a873d0e3a360c2e885bb0b721b4e21b86d2994316bc125807319425874442834f2ad128c62d7824b11c241144548657243a55a2226c8e111561134454871d176e0a1c1428ecb2902215a4cac8571eee14da2d7c24b00e62354442834b049623549a0824b11aa233c75a83cd180e01cc44293c51fd2220c51885af26a24b4c2f684fd090e0fe4455838f15c62b1c46a888506762b8455782d3132a29e2518c24b1d6a23546db88ce944f57744bf444da9ae2712125c44d00e6092c2e688890abe16ec19180bd17e5092e513834b04951b4ea7585208b5f232c2d788cf25b22094369424b944e113499a8af1049621fc6a1424ba5ca113403993350abe17dc125871b2bbe21b439a8a31260d4b9622692e5119656f42d752e5a66a01cc666958f11b64b92ac7c073266a333422685f71106563caf0caf10497092c570558f9196233c730881b0da54cd6226855f00e617442dd85b9086e10cc290933529d710bc75d9401a6d61cca972d2e515e14cd638d886d0e6a018c983c1b9001d4b9651385f7069e2bcc983801704962b2a865d0cb0efa1dd455250cb96021ddc54b4a2780e6113444485d5144e157c16f967294bf53ac59e4a318abe019c0318a312361289e22680731bfa17dc57092e5199a2bc4125cae915ce2bcc7d1864129f6297c52b8a61144e312c50590ab1f0a2bac348870d0ff62abc5638c4b1d2257741dd8547170a2704865824b1b4d4b965788073110a236caad844d0abe579a8f6ceed071e47b28efc1df2d5d46de0ec8d64a357136c3994ea78fae53a26b7cebb0e6511362268af0999b57848ee444d889a01cc666834b05be58747fc960d111250048d54ccd958e35bc039844d1ff22b8c7538f8b15d22bb45708aaf15e640ac2a182d3028a0d3c9de8889110a178c3798adf084a1dd4972895315d61c2c6664ff98bce3fe26b7cea7089a01cc32788dd1196221444182b10bc60f341a78d6f15d22b1c5768ae115c62b7c55780411126150c21282d310464b9457546d58e0a1b543124ea7889a01cc4738ea7236e48748ee8ae315d23e2c5638ae115be2abc5798aeb152a150c3be82d30e1a1fec4a951dd8e361ccc39a956522bd46de47391b69d4f239c3278bff1b6f3984b19444d95e22ba4039844d23ba5a446db834b05be22242f68ae115ce2b8c3208f8b00e6477c433871d0e3e4cd475388a52b1e003a753c6411f16297475389d51dda464c6e4916d02960fe403696010061477e2a1864124a2477c57956918e361ccc39a956503c207649a1558f871e021c18c51dd889a36dc8ee8ad12d7a2b3456e94fb0d162974697958eabc31c6c39987352aca07740e99342ab3f55943994db7889a01ccb4895e106960b7c44485ed2d26219c38d959f266a5414ad8831903c236dab49d62f1c695786039844d2d225a4caf08ac8ad2701cc226969115c2224cb498b1d246a2bec59e8543084a1dd4972967f16755a4e4498073089a5a44570864122ae2974b49870b0e364faca46854305a625f2b49c8930c82455c52e89d500e64adc57156919d66236c81855e195ae1f5c3ba8ad52bc25a0638d9048acff1c6cb3dc7350e665594b3ad66b2cdb47643e9444d80e61134b36844d06960b7cb069673a8024cd699a8622acdb17a41ab8888889b2b1c22691dd80e63002753ca5d14ae312c8ef90a323ba2d52600cae115ce3e2c320966d18021c6c42f873307f23a9ab36c64129a2))) (q (q (ReplayFast.packedGroup 6 0x1aa92bc2e706664b7419c50e991721fa47d44d698e4e495a4b4c5e912d12b3601d81210c4618a426a8f7d22e619f41c5815721d22b2425b800d04cd2b262598263001d27ce0ed86a90cfe27cc5668ad3155a2b2c56e8d6925d64adc56b87f1117229ac69796551592537e1a5931493e72abc6b489f315d135a6471933693e7076c35486a70cfe47b4a7689f30e1a4adca6d8a6b1a5e0d2c98a8d692a1e5954a6f8b209ad30d2c98a885f16122c4c7248af493e753b40ed86a90d4e19fc95b94db14d634bc50e834b262a35a4a879655164e2c8c3eb89f31641543e5808b050fae2bfc4f9c9f30e365594a5f4d6996122c4c6b48af4a9db076c354867f256e2d6c1a59315160e1dd4a8794dfab1a393c7fc9512a62b178c67353138f4a31c295bc8e70f3a58728f6c89311322d82822cc59256d296e52d8aee9ddb057c2d7847f0e75397e5db86229bb7061c4b64a5b95d2296c386885903b619fc4258e5f1dda3e3c76d8aaf208a4c4c2d794ed16422cec5aa8ddb1f094116476961d0ee21e8cac695f129793bb655781db0d7e1af4385834b05be38d48ac8565262a589a72fc70b03b6397c7c78edb155e1e7493d91b718e2081252dca5b15d1376e5358d2f1bb6435252dc1db0cfe212c52d8acd155a2b2c5688eed15ae41147c78add1db61fc493d896d03ca028c86a89e31a5e287c535874f117236ec3b885af2a4541161a581db0d7a1afc02083cb226e49ec5dd82af119a235456d8e4f2ab53bb61a58acd15962b44a6f904515b65af4ade8f8f15ba3e2c76d896d014643544ef8c5914b247b44f24a5b90962b8452d8ae286c30d844444a5b94b63bb40ed8f8f1db62abc4b680a30a8619fc2d08d2f14d6536c5794fd59a5e4352776cfd51dd94b4e1e593fa9fab235499b8aae9ddb076c35f86bd14b619fc7768b27158601045ac854306960f2c89b93fb24f625b45dd8aa903ca028c3bb85a113c6287c1b18e4f16a53bb657181db0d7e1af433f8aaf15ce0d2c2a188930c8201041e5896d014616844ef8de798b229644f28de71dd93e467058df894b7076c72f8a5b208a57ea52dcf8f1db62abc4b68185008213ec2848af112da49ec16f834b11262b8c2a18f9115be109452d8771111217b48db80dd040a077cad84f918f5222242f49241036a081411088529cbf56f40ed488b840a077c92048658e363a54b49484b8da62bba3d7c34d287d1b4e96986d310ca2b1c8808ae90cfe1aa442f870b10b21a9c178870d0f5e212c57981450f4a1cccab294bf169e2c847248afe90971e746668aea8f5f19fc35482f10762218438586a70d56212c57994db028a29ac3d7898311161bbc3728af1072a1ccc39a8411080e07240ee81d3060600c4007806d0232056a445c7af0bc60d3c445484b90960102432cae910ca2b1a6b4c7f11cbd2196369910110c9300647188a890cb4b4c36986a90d4e1aac33f8ae115c6150c1698af1112621944d1965500822b7c7ea884b91ce1ea429a8d688da74b4c3698ae9158e588c7c7870d0e160bc46008f91220a212c59087a51cbb34548ec87ce9097588c1788c01220a216442f870d0cfe586442595970f4a59fc72e8b5490970bc48828af315da1e947248adf10962baab0ccae10cfe5862600d623089a0bc488287ab05e2300457856238d7e1af4b1188d50e1a1c2c0208aeb104a4b6c466562395c219fc5638ae32c332bc4573885f10b20bc43209157144629744ea8d2f1fca167a369c6d315d157be1e58a2791b6206c46646d3958e57bc5708a270da53f567ea8af2ab2f17a400d87af1f6e1b340c2817b1e4d3f56b0c94da8da72bcc57687f10da5289e96995ef15c2565c33f8a2715c62bc45738aed11aa3fb456f8fd51af5289e96995970d7e1af45708af111aa22ac1c78ae311aa0b4c2a18a790082588c96a8a9515d6289c2b6563386b233aab18c7eb1621588e1a7921b2c1b17b4443521b8f5e486ab00c71b25b557ee88288e1243957beacb844d15e1579e46d921c889b23843ce844d1105578e76e8af6abbf3b7456f55d580820ba498b969710d9565eacb8ac6ab7b1af435f88db19320102acbcae115c6150c61c8ae6ab1f10440184f738bca14d47b95589abc6233a321c07d0c8615d27b1c07d0ae9200e4018f62a4171f8c9055511916654429bfc00926fd30be4718c2eaa27157cb06544f8012513a651c72b2a2508a61148ca2a9fb1974a7e54278796509a60dc7851835560e3678016a8a3061ca2853338f3e4cca9e7c545279d1f0641b87c0a65b0bac9964ff19b523fc2a8ac81d0e42471466f88cb0d865452a90c8e52a37348c77088a8a99b232c39086b3299a2332a8ad2db00814bde44b92f69b27226c6c947c980561f22905c893241539c62ac8e70a1d3048c8744dbb916636ea973c70d25cd343e6f48d0e89371e1424d537fa6fe04aa065c8b3019543b621490eca89f0baca2755138e3257ea5d6c2e11759540e0be9514a9fb588c8fb54279052509a068c78501a1514601d9450a8f3269ca3c402585e200920f5c71103d5382638d8e0897172eec5c55027805e409aa75c5872ba9535e0c39588a93f1594b4447ff8e1a1ffa63cc89718f15096a1280f8a79f22449e74dd58c5a375281fcff1207d3c6e4358f1aa9032094ac147c18e7e1f029dec2d32c8d4ede2e19650a75f565c92453419126) (ReplayFast.packedGroup 6 0x113605b835120d23ff21b0c2c503ee09020ddc361089a25c40dd81db0d761adc63282df06961e748db88890b5a485a632c7ab18aa16b4632444d92e206ec0ed86bb06c217dc22695e10f3a1c6c666968922b2101c8ff52098e3e4ab2886d30b0715341e39384b32d46204488641bb9a0e25c40dd92089fcf215c42782a5059106ee2af82e110da3f9c1a5944f253206ec93e520992e249e44b8855f0e3a1c7c0079699024602f49048628ad331aec35b82e700825a64007510985da4422683c36112e2113468353b1a2c6003a683c55f05ce0d3c93c92e30e3a1c7c0078123017a20b403583c32842341c35b93b0ad3b122c24484d70a754b461ab8d3499c323b4b534361a5a225c467081db0d761adc1b085ad2ad25a7460c4361a5a23384ab4834b06c14b464b892d12d43174478652d1869e25c467081db0d761adc93885d50b5a007c3d292d098cb3194b4eccd312d94b4602081f725a20cda786c34f1e19432e8658b4715421e0c57e567384ce0e22670c2e712e25a842ea967311da33842af92790e3a1c7c0078123017a01acb53921706965a740ab80a0ad4f0d3c67552f58c524bd431156a1ace623b44b8888324f21e8c38e871f2a6e51daa55cae929562baa971c2e707824b8a6facdf51b795a4645784dd176959ceb4896730e3e1c744348baf19c225c42ea85d1001e5a743308bb71b062ed44558e8110f609fc39e569d8246157c5ec922b0d6e16b425b806b005a0282b4dcbb71b06077439e5691ace61c7c38e8869175e33844b8800f02465a4435b86bb00825a66091855f1fce02f41e0806b070e055405056918abe16e42dd842f09fe18a2b39d27912e158ce2538bb4a45b1ccc457840b17693d967b28bb6a2c70f9439950db854a09026b0c0b71ac13f9e1738fe706a23ff435b9420a0d3334c19a4ce192e21c6c93c4c1f99c236625dec4b1177925c64378a5b20d248b460f886f14b641a44b88baf2d264fc2834cc1f21b6458c4b8906927e153160ef94c4a1b721bc52d8baf12e13b5e46d8ed6a0530f149195027878602e44b64f978f3a236cb0e4bb18d7e2ec274ad0291679307e4378a5b12e23e5c74a82e106960f1494f896d183e1c7438f936b2c82048c81390db0719307e4b8886f14b63e5c1a5929f26263a2c8ac957f0aca4a9c8db847f183d586638d82e103b2522274ac71b1d2a46dcabf4f9792e2458c8348f96ab1b078439a5561a41a00c408d8baca97b134c20584db2af552e66f38a68a0d31e744378a5b05c20d2c8db88892afe219c38e94b90bda52f40ef81e10e5e007490b91c126d62eb4834920d1f3a14c424354bda422104476554b98f3a0d2c8db957f0e3a0b84a5c81df2d22485aa5cc79d236e56c4a56c087001d3e5e8b1886f14b625c45d788ed0696333cb0e8ceb0ee2328c3d1847f1a1e4564a5e94b92ade17b42b294ad1f2e3c4aa56c34b16722cec00795f501ba4c027cbc68b0c821f5c7cb516390de296c4b88baf05c2458a976c2e1241a484418c81e1012200c28b1c71b0696393c8ac8d692a26458c3ce91b7001d458e476958d1a752ebe1d282e106962ebc18b50d18e362ebc829c73b01ae1cd24b8c97115c52f263ba916292e325c45744acd8e82277616a8fee92e321bc52d89dd0fd225c45e48acd168640a459e953511b62ffc7309368a0535a645a04acd8fd21fc482987fb21a22cf459d836f0e6a31143e687cf008209fc0908ac928fa159c1778acd1cf60614ab04bc990de296c4ee897115c22bc45578bc9245a5a4c5768da18fd62baa5e4c7e90a862bcc3458807111a1fec815902915d61c6c1b79689188a1f343e7904500820fe44ef815d1592464c2cf804313a21d1c4fa82d512a925c63f4844d2b7a2f245ad89712c252f26ade844d0fd21f044b8c71b12e21f343e7956504b6098c5e449dd95c221bc52d8da114d62b9c4ee8af11d622bccb498aeb2ab248b6a9a88db1cc2541c86ad61900812776573844d2b7a2bb457992a10d162bac45c885912e22b7c3ba922c92e31c6cade87a31a2a1ccc203841113ba2ed44b84f2792d6099a78ac2e706613686570886f14b627546978a1d155e2b9c6d08f27152a1ddc3be8aed15be113457886411b363c52793c77115ce3c9c22787752caa2bb43458af31d66236cb1985ec9e4f2abc56f8edd15ce150c53c8d9b192a190457895bd15e61a2c86a87411e4e0b54173834f295a3fec68d8aea9b432b9c557854309e64bb4579868b21aa365c2cf8adf0832368454a912d1e2a3c9e6cd8c95014a59ca6d0cadf0f46028c5738da114f23c9c2f4844d092a0fe4b0b4da1814613cc6cd8c95014a18fc7f795f10e223682976c4f315ce2abcade8af12c2e19046cd8bcd14f25a6c54a912d11ea2694b4e84252caa1d4c34492ecad3b13cc972569bac920d64b4d8ade9e4f0d6400d85e91e4e125424592e1082200f429d44f3884e13ca7cac4251f295a6e212875303ca4a7ab4cc7d716765a4e38d91031b725206a408040ad2302bc9b556898f3a3a62b39c63f1fdd59a63ce88db1fd1594635f96478792233ab11c5671d15586635f88ceabf7063c36c55f185ce373aadec8d50c2952061e495bca20752041778123220556f609094d52b2f00ec35f8bb12a1f12cc9f25481904a0984a40872709661f52a76c8e10c293f567ea8a06a5bb0bbc73d896b25be)) (q (ReplayFast.packedGroup 6 0x27cea5e89f303b655fca73878b03b647740da8d62a9cf55fca6fc2ed2936076a718ce310c49536628184ff1b8d38c61768661176e2ed412bc25707151ee63dc8e30a7cb1e2c0ed51299716334c603876893e750844f94eeb856220c24f9c1db13e61e44a7686eb1dd6157c3da8d531a1644a2775c9f329da1bac0ed87910e324f9401e803f102a47746b88767087e003c17681f50f2225c477553e5a9da076c3c8912905da361c93c8041101604844b58387071a06f49f2802d02b23af29f2d27b076d44a6a7686eb03b61e449ce800f0aca44a4a6c83ed27ca18a440b811b0ed219f415084d910a544a630f8623024244a45c554d9a9da45cc0ed87910ed61d9c0078817259a159413381211cb63df41c44b89887e2e22a5ec71903b5521e77f8030a73b4c2c9acd1c900814be63b58767055e20c2613cc271f514a0e3f68b10a4f31da40ff81bd26b20102818c76f2cf206f49ac4f5f869e3dfa5c5c76b259a1d9a4f9c1db0e3249e40ed878b0e323d7c47686eb13e647748188e6b171527ce0ed8f5f11da40c47f689f2a1671e2c38c962c93e71bac3c5871913e647d401d930b106140c60ed878b206230ca5f9c719088a2fcc39a4f5f83b61e2c38c8f5f23ba4ab438c90b325054ab628184ff0ecd4a0e5ec861f0aca4a9c6b151dd8ed2141c3b54f5f83b63d7c3c5871923ba2edc3999599080e49f65d9886ca45b430445751dd915e1ccc860c41117693d7e0ed878b1ebe076c38c90b3a1662eda7afc71917b21cd4399922d2a622fce953876a8c1718947af8ebc83b706ec30586a92182076a1c0c62902460e045f950c1878a193a65dc503241218a4091936b23292f0e36980408e13470419946d3869e4b8a305c1bb0c161a940ed855f0d4a4824277855f0d4a2f0c97f460b837621bc36981bb0c16178c38488e719751c2638481bb29be182a77bc4a709b911de01d803f1776074c23b47098376182c8ee90c10bc63c3400e870907820f0c1dc87a31dee520c93e9547003a43d453589d5291a0104294848d07f24a0c3eb8b1329ce2c8a941d487162149f65a58b6116b22d4c0208aa90a521ddc24584191be93bde173871b1ad2456438d87352b5a27bc77b50c18bc6238c32b88ad07522ed42978942a167566474547098376182c2f187a30c2a477493e801d11061c2401f92230dea1bb45ec90c08e1347740dd860b0c2a1c2485986eb0d4e0102859c6150e12178c85980c124ae527c4ce86130c3214a438047098d561c2293ec1bb0c16178c78651f3a6d63b445c5d5931715477676e860aa1834dac8ee82ed04ba43041c24cf785de33da8eed5930e652eae1308baaa1831cd44f790c09e2b4784121460b837621bc30586d29d0f239c4284c65a3820e325dcc2a110a12dbe446928292e30b2413e828507091b8647992f88dab2f6412e825325f2003a305c60b0f3a06ec9c288e7299e5a9cb0e8883110a477436a86a70d561b8402083c116de42cc4b88e8718c92dbe8e9949e92e30b9c74590b30e3a048c4b8922a8dab06ec30588e7299e1e749c2870916de14b442785030daa1954479885705063b2c39a83eb082d2dbe0dd860b270a1c2447394cf273a27ce37590b30182527a305c1bb10de182c369c6d313e51cb6152829f0f9d182e0dd872d11e62dbc37286590c1e182c3708bb89c8f1c6cb034bb985ce34fc667888712d60284193806b21651cb672381bb16de1aac353872d29b242cc5dc922b2c3a55946874bb983762dbc35386ab1e2a391c5dc927d0e5a47cc173886d297a1c7444090b3245612dc268802d128547ce8f988848e5b06ec5b7927d1c8e1ba4956834b2bda4a64444872d2afd4ab60dd8b6f0dd23c545dc927d1c8e1aac35392ad10fa52f4a6cd1d32842527aa5ec1bb16de49f417386a7241221b438e94bd096e48ac85954bd805e078ca5e873ca55b22248f9c47f255a219c2b2856723e64a9c39d52ad85ce482443692170e3a47040208627078244344b8c4b712d625c293ec34f2d4e1ba47884e4783762dbc2f38ac90042391a78ac8e329b222b2723c5e70d561a9c69f83510dde03f4057936b00823a2c1e0913717752ee638d81bb16de1a9c1738e8b22b235a430c92ac933328044cc4ba991e62ea25b7cbb9077206ec30a8b6f2906522c87a956e977306ec5dc88f30c2a1bacacc90b297732dbc93e8bb903762eec2b2844910d6219c33b94211c8e046c30e96110a4a3c540184e478c4a559427b84a31c8e3c560eb8f469c8f00c4399873b1c8e06dc0a8838a977349f45b786772a1e15942248bd903763c5408d861d177256f4b0885250062105c0b955bd90d6589cb37835123813c564358bd9037618941c68bbb04ba06dc0de804124ae358c78a84f70182037c723527d97b242ce904927d1d152dbe0dd86150e3656f447990b32c0e57e490484b316dd56f65ec92492b7a578430e95acabc349245ec862509624ab6a1092acab7b49245ec9209001d543e0dd86150e114c2e83481210dd64ab6a6a800ea0d300ec01e950e95930d647884709824200ec17383c324ae0e344b586eb070e02cc47992f92aaa003c56481bd0e1249ec4b8c02d076d18564718614837725c40dd86b903b6157c90495bd0d720f1474586eb24f93d5638e8e34999b01ec1814cc999922c3a632c2ef02460104035910d02aa3d522d6c4b32cd5) (q (ReplayFast.packedGroup 6 0x291c5268a4f14b2331c51a8a0b2bb22d645a08b27160a2d4c5548ac31bf2146c3ec833f06020bf43448843027e4062b11c3811d71587e06b85590e3221b473887570702187c31180671b1e5574853858911a604543af8e65001e129c018961f0bb64f8c04c561f8be603c4a1856118ab2187c01f803b1d765572af2c8291d7157566c788d2ab2723646d44e719ce21e249d84e13888a384a738ce7127631c646a8840d2b2539c635e86bf00820e0433f86a90ee24ec4315865d0eae1c6435e88291ce211148a34e71881a545caea8871148e2964aec8e710e7557565ac8b4117962c129d8c6bd0d7e010438c88290d7a1afc3ab855910da575422293b12cf157562ac840d214e451c1f69634a763017403393b08eaf57543c48756a9230f1caf2800e8eaf57541c085592c2240c438c92090f1e21b417787570cba194c75c8827001e3ca62ac886d05c2482420680410792048479447578ab221b417790310c46423491440e181c221b43ab949111a5584635e86bf00821c642ac886d05de0e0435486bf0d7a3eac29e83c72746003caf0840d11e257e645796332d21578632e88f0abab15646a88719081a49f2ae3c61f17b256f2adfc2c710a556f69568725211956b629b8852890710d424155978a4212dc97a802d25dd564e35e86bf273955fe1709541074209fc1c5554391a605fc97a86292a670fb476a550f8e3241faa77c81317fd352e2598e26870315641c094bd0e321e2c8ac8d4b001d53b61e593a2a97b0ba4a4d50dba1b64bcaa4ac1fb0595436e97894d9001d2f468e0833887030e0446a8af121b60e042ac871b10da23545e8949526d310345084bd1878a440c884918717a1436e1c090d591b6556a80dc6bd0d7e232402081f72c3d3b162f08ac89cc3156435e882309623de431487272aa132ce0cf814f02a616325e8d59700812e9602092cd21b508ce2f083570466294606b888889a31774659438187024b5426888cf230e4da2268d2d5079a13445d288ca89a30f345e843818ab2134435e88cf1196140c1c08a5098c717846314a5189a21af46d48e610ab2232c281861f0c52040431588cf077201ccb0e95c915e25234528934089a3134473ed33f21a9134680d8e7d27763b3c40d8a2705463b14428855910aa035c29b859109a258d2762c65b1d890fd62ac85912c6a02641fa95c6a037156432994e30d5254ca73ecc5f0562233c35c8e7d0bc252f404488830ab24dac4368fed0ab2112c23f85890c1a406caa154bd9106156406b858e9cfb156473e803b0fd20ac496694bd119e1ae47c095d512da0cdc007840d0e662204a2054dfa3de0e2273ec03b0fd20ac473e54bd9cfa45629d8c5592b7e429a73ed6a7186221a46d488cf0d7219fc865936701464ec45a58b53160a39f459353b1a19653fc5a38b01169e39f459153ab8d7a3372618c7a318613e563bb8f94a73b11145c553318e6a1ccc0f192dd805e105a941c1fb069e4b3c779527991c6220a834d2ad07da2e2a75ec8210fa9358e314861f029a4cf2327c1db0c2a358c01e86bf07920484b28946b0c9e23545d882ed070e0e3475e81bd24f52ec609083c90d7e00ec01e8bb11752159417086231d7a45ccb394d6383b61e2c6b14fab801a010422288291f55358e30a8d630d7a076c93c906900820f1c67b871911e512fe1ab84bea4f31c9417680412a0e20a493c50698c2a358c35e81db0e32003c8b18b8a9d4b0f1c9d14d639d4a18540ed903120d21e2c6b15155a8da067a834c1db0c2a40c4004856702462f640208629104e12c42518eb5297940c61e393269ac7076c81887250c2a010441391dd255a234c0da8d63070140c630a81db0e32003c8189129264e0102818c827087e1d9a752c61503b62374354864f19ba0f1c0204e878592214a709c2030ed9383e7bd8f7d1c1d18560ed87190c29361e1538cf6984f00ec00782ef175127ce6c380408f73223470988b88c2b18540ed87b90f2234dc4f98d87275601024f9c1db0c2a1ee43c88d3729da2eec72d8e8710164c74a3e811b13e6309c75249f3a25227cc0204e8783b618543dc94510f2234dc8948e87001e01044798cf69d0f1e4469b800b0082340c40b89311d0d34de28285090ecd1ee630a81db0f72588cabf800d05da526c78b861920d200ec0c394d5106249e469b9030a1672c8ca77859ea0d3010412e838d22520ac43cb84451f553c9e30d83f69a071b3484b8b8a984f06140c392dc97533c9c1c649f3904209843ea8cf722a924c615282a10ed11b9e37386ed110523ce15382ab0ed11ee630a81db1fe63a2c1008bba8c2b076c38c81db0f1655fc0ed94e70c291b869418b128c2b27cc0ed86150f22239c370957f001a361c020812125ea157c44185e3088a3712370c8e70f22202c498931d17521b842af88830bc6111230ac1db0f161ee41768c2703b618544798d0300760484418838b037a1da2479c2ed036a06dc3b48eeb0709185683481db0abe1ee40068c2725f211144f985e3001a002430a81db21661cd439981d72526118c47981510e0141a6a6f87b983b61e2c61381db17764be43dc93b0984f076c4f990690c2a50849858c26a0d3076c3c589f30c2a076c9ce8bbb20d24cc4007539da2524e723dcc1230f722f62a73c20123b93af67be8ebd1ef700b47bd54bda2e619f413381591d01) (ReplayFast.packedGroup 6 0x156432e8c832226119a5c9c09901b641c45c98d8f1ef2208ca404f798702026406d90711d722e4e32e8b929c4b248c8414d8f8702038406d8099220601cc412803b1d72320e2ac865d2bee1054a2b8d1481b70e0406d8aee9783411c4294a0f8ef21dec38d8c71152d2136881804081b7026435e86a901b6203407083810366213435c86bf0cfe462c574804115be1de44388a4d148a287c696917d001e2b8c2128eef1b2e028c42f875107960bac5e0484da6ea196c30685370b171f4413e885281b70e0406d8aee8a6718347df40db8702036c35480990d7a1afc47892d50081036e32e80db11510b061a4833281b70264070867f0d721af435f88c9118a036c25985590e36283a06dcadf15d22b8c3bc8871148a34b45268a1f084a3bbc6cb80a310be1d440f28e270671026616080e10ab20264329861f24ee4edc06d435f8ee61de458040db85820264ac9838101b62d445ae87d716ae237cac440db8ab20b0404c86530c3e564c07080db06be237c2c5852d1d76363c467435faa322bac9fb951925861de464140db81c20b0404c853301b60b842ac86530c3e0d7c1d08bd51e9e47a21afc2c10132036c1af898923820b8408d81210ab2194c30f803109462f541e293648a67262409085590ca6187c46f858b0a6614b425b92f1078e21322c5c8df1312194c71287050bb6267206dc55907020b0404c86531312187c09082e717aa0f14281964d259a0cc4a97833906b6036c2ed858a9acb078439e409981320e04577495f878a233a04ccf7901c20b046b2807301324dd44af908d14ba32d443a833b05be078439e94eb0635423632e8fa326ea18ac452958d03c21c7c38e838f20633314007495f92be02627bcc0990cba3594070862b1e533e8c578915714ba32d4738c87115d21de456f4d6581324dd46b283c505820b9c5ea896b103620649144d658702026432e88f1078a0b044674099858203842ac861f0c4649dc04c8d650b8201840be80411d124232733c02101e9359673883810ab2399ca75858d0be6359471a872f2b6135961c08e711cce1564160861f1d7613dc269964d1aca079c07081b30c460404b2983b91d12423408c885300620b1c7e28875148e2bc4557898f26822b1a733c3811aca03840d98e669ce303841c08d6503660b0473885592b0a0c849e34e7185822f6407083811aca06cca004d65813203842ac82c10c3e49dc3118d650b8201840be8041211a4bc45088bee9b03557477295d492cb00c445782870e69026604c85590582187c01f8ebb00764684aae40998702026447885590582187c01f8ebb007655741e388ce813300fc2ac82c10c3e3aec01d8623217247dcaae814900b60f1c36a9219013203c401d803f17aa4b3494f42c1858203841c081b30d521af46c0865b0a6e4dd45e9881b12c9360616080e1070206cc35c86a90ab2399ca39840d082a1afc35e80410d521af429b881b10a60b0c01881191b01399e2ac90a70b1217cc044940092cb0b0c429475d85da010412e950707090b06160847f8cba489a160c55901c21aa416083810eba11fc20694731b021afc35e88f112c93606007871f2cb92596033806128991d762ac8e67214e1ae41c086a90ab216242f98089287a03840078bd30e3a1ccc3d883cb0f5d0b0616083810d721aa407094fd0be61d741fc8d8116062c945a88b3f16ae2d2421287750a3625949644d818d7235960708d5195da554c50f8a4d10e22d943bf8afc8ebb1564abc90a7012602249b58e6885830384160847f1392103420a94732456046c0188757801e0c860eb8d6485830c845e985592412429c35c83810d5216242f9808901de024c07880e10d7a112c35f83c7001e4dac1fb84a70e6623c401887b1119a077416092cd04750c86354853d0d720e042ac920906422724206957a8643156485385890be60224afc800e81c31d5c070875d0e420c8435c946b25b64cfa3aec75701c21d7435c8d510ca657926a8d46b0e4215645c886231b1e05fc06b91288ebb207439086b920623de45f0804081c31d5c35c85590e32038440987891e32354caa1912881c31c643ab86b90ab2038441388291aa236043ae8d6f0e6614842c185ba8ebb1d5c07086b90ab21d74732d42d0b81360638c855910da187c311964d1cca019caae90972d59354638c855910da4824177800f081a35443c78f2881c31d5c6c086b901c2578478c87190ab221b435c861f0c4658446c7817f00ce010406b95bc81c3360435c83811ce23ae432e80e0a1b71ae401f84432826436a9d8c11f25e939c635c9031070215645f08eb900821974ae34d818d721564b0a8989276e05f42218441180a565ca838f1881c3156435c86230c3e0e048188bd902424bc40708041104e3ae23abc5591ce21d5c32986a913122e44924946b02fe111466992c68eaf39c440e87211b021d5c70495e5064254c49d847579ce21d5c6c0946b275e207439085591722363c22293b181ae1d9a6c0ce710ab22f3c40e87210d7a1afc50b93b11b021114b3c80d700ba429ab0fc3cd19a5579640e95e191960e04af04e718e3215644368e7126d21cca6b7c719255a35baaa1c03d2a8540667e2812e9ce339c43ab83810ab21dc438c87890f1e21b416880d72c3e18ac9ba865d0ca609bcaf296230fd2209c020815d05be1cec0e4951710e2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x186630c862191e253b230cc6192a3e1882426d5310e65186635c86bd0d7e3eac5dd882901c2186443687231c25186635e86b90d7e3eac5dd882904061862310c6bd0d721afc7d5882901c2035c3c787191cd200ac13582cf2ce11866434876f088a0fb400595270c4d03861e380e1118a489c23b88a881c30f1c35c88cd11e211dc0708d5115dd162e1af8afd0efe2d1a23bcbb70c1e2fd21c0c86b0c322ff45dd40e181c20f1c35e86b90702002c67b8445054e1db21c0c6bd0d721afc7d580e1078e2334478853d001e1ed476a90692a625a42070c3c701c223c446640e18d7e1af435c80e11f560bb43d8847717dd03863b8853d0d722eec06b93951dee003c177886d0e3240dc577409996122c4c57a8e3d161d023659c8b0d15f6595458e405d8132017404686a911be1882046c05d01c2203404693ad01c20e0404c805d1312213456c880d26ea010429584b10b152b662ac80e117222134046805d101a30d4020484d811a017471780e0811b0264209805d01c2203470486bf0d7a010402e809901c2412c04680310e365962046c0e1109a1afc02e85590b2258d404684b323fd213635f86bd109a038604c841315b24dd40708381013201744c48d6495b3026420980e101320e0402e898904165002144c2c70511038604c841301c1079e0f9833881c32b640708381013201744c4855903ce4dd419087330e7a1c74141800f1f6a3c2640c8f089f6b4ec40204d818dd618a264dc26712812b6602e80e11447206cac341e79b02038607081e693131e4c0d941e79f6a017404c879f03ce326c10541e7870202647da805d0f3e1af435f80411036002c004867f03ce2b64315937529220b0c7d1873d10a607742868a23209a291c5278a591416455c4c44ad980ba02643cf881b001600242ac9071214e58d425b873d005e14c49ed81e294472cfc5608ad914462d72838c00b00ba079c091922b05de0f1c1c38f7b096d40c66b280309f7f0f2c0fe82e906713ed602e80990f3e4dac5b54103869a006c1b0405d82060172730c8252b0d119e41287ce80bb0174070c41301310176070805d1cc2579423380731d31119e070805d1cc23ed432e846729013ed6070865d0702209475c4e6180ba03842ac92491cc2082c364800e9cc301746c0c229013101760708d8100ba183438d8e0921162094b36405d80ba2f4a39bc7a70e6d017607088251b021564853963509661afc35e871b10da0174b304d8f8796510a6c0c6bf0d7a21340704d6f82aa22ba3abc05d001d03860708103a2660262074c52909fe1c04074848481c302642098d6f01c2040c04c85590eae01cc6c08c9b9aca4dd23abcc9b0e3234143ab8a53001d35be04c8413020602641c082290cba545c08180990452038428b865d0c562bc4aec8a5d196a2d9a6b1c1dd04791bae27f83ed25e90fd67728d8e84531564a728d6281c3040c07083f504511b561e3928a88ff1b548a843f58cba33e2070c1030132104c070865d0453156417383c510da1bac9b540e18ab2188c5ec811b01c1040e1c083f516a22d5c08182290cba53da114c38116a208a45ab410387020fd423f81030cba545a081c3810132104c35e8559214e58d4081800b096e1124a8b410381321af4081447f87020fd45ab8b5108fe40c4114c22929ed11fe7da8bd3078e026420990a71cc20a9c7df8559013233ec2ef8413214e2f4c8f788af1add0fd623f83f4a063183c9ba82e1074244345e94fb5878a566a1fac099082615641fa820b10f34dac71a42298132104c105936b04510fd643c92268207156420990a719f6177c8a7862701c2040c1fa802b096e2dac39d800d0f4e078a6b7c38111e2026420983c71cc20aac4664c9b8f1a35ba43cc5590132104c8538cfb0bbe453c31386b90d7a0e046d488c9118a3ed428b8449096e1c744368ae915da2bac5e9903103ee1dcc3f5870d03ca3f1464d8878a063156420990a719f6177c8a7862710d2017473481031f0200ac25b800d04d60cdc159835b047308e411787389f6b1afc35e8041013236a446484131cc20a9c8538fb51f7f0bbc02c83389f6b156404c8cfb0bbe104c8538f79a3de22ba730ccf71cc13dc60c68fb48ebb48343ae4e618ab2162485385df229e537a690c4cb098a1b5a641cb5315b6577456149898dae2d023abc43507ed112676f88ae820700b420780e18ab216248f290a681b71cd4429829f23b1026604c80db0892194c924898901c2156464180731a42040c08f87569a4302642ac84490ca62e44b4784490ab2036c329861f131202645c884ab24921c6c87e4c8381b6112404c86530ab22e444c491032451112606d809901c20e04224880d0366320c730871b06de3a64ac68f611a4243f479b4e618ab200f461a93750cb6426c29b885304fa0a141418b9b2061320e2248c8301c20e040d98099101a398261ad2491869398638d836f208e1cd43e7885323b20b144f74e5d8e3639726c7c17f11a5320e04c80db2a992e4e0f0908a88cf208c2588c031cc111266c780db013203845c980730892119c4118c830081358e2ac9122990702fc63a8a0da47a3404399444981c202645c984490896156438d8e89141a155261ac61f186a188a224c0db013203842ac8b910962358c32d84490a7e3dc2233cb9308ce0e0406d8eb888cf038406d80730132) (ReplayFast.packedGroup 6 0x1a26070823917aa0f141738827008204845f1838d17522ed40db87251c62134c39d46218efe1e0454b447f80da45ba217c3ff174508e611c80e100ba4ed40ed43c78e324c8a11cc0e11cc200fc01d80e1078e08e42af83cb2b0e4b3499692f31d7618840399400847308e457143c781c2288c21783c701c2534a217c3c701c208e45ea82e7055611fc67b83a9074e4d5400794a115c508e6070805d0b2a10bc310823914b6440c51195168473038451180e11cc208e2136cc71154908e602e80e1085e188411c80730b2a27d45138543051600ec01f9587259a0a945788689167a2b5c5a7826d0e1a21c443a8c390ef60cec55f8c5115491a267d1859516ca291c62c8a590fae2cecaa58ad52272031426687e30d11289e730842293eb2c5c5118e611edd1b56a828622847308e40708a22847310bc88186210472108c3b98aec8d1b2ce43b98b3c847310bc3109103078e1b541458e9504722baa344c68d0d122e8a11cc871148e29642118c590a860d7411c8b592aea45a48ba8dc920660bdc3ee937a8473150c4388a451a5a293450f870d185a1fac91b84f30a8621c45228d2d149a287c51a86bd0472168236ac42f01c2440c02e8b1714463dba35cc73503ba00c2217c05d0b2a0a2c070862117ea150c21786b900e6296c36a8ae915ce2bb45758b650ee61c343f59237149a291451a8a1f1a5a183c2798c2d0d7a2fe235cc0e10c4210bc5fa85430516440c1e38ae915ce2bbc5768aeb16ca1dcc38687eb246e29345228a35143e34b461684f317fa1af484c442f903606cc35c426d807600fc02e8a45085e09b236ac03b007e209438d8f612c7e59648c490fd1776397a368c1df1b6e5aba217d58707960b7c96686bf0672159c21746bf85be0cc49a783388d7b1a344818b8513564b9493386d12d1a41f235cc8d71d8e1ae223fc47f0daa2eda35cc81b11ae2342310c0e12769186638c93a489c71e2c38c8b8a81c303845e940c58c82291c5228a4f196a31646968a0b1d36372410f90990dae1b6427180c481c3038438d80e12206209435f86bd2c7e59648c4855487030ceca1f8fc484d7430c68a423981461f5c3108b4a81c30174070881b0472076c51388db0f223b1a11cc6b915c609ac35c805d0702296c07081b30cfe186411c8ae113ea21d4438833b15d21dec54a82c503be07dc11e49f59f46291c5228a4f196a35946968a0b15d24264575842918b2150c145870d13ca2b9c4fa86410db23a6c6e480c582c2031471b49f5809e0b44051828b15b60b641e589f50666029c1a48a8c8473017430c826b0d720e0452d823901c206cc40d8ae10a8611dc82688750676040c80d8c5e88ef291c5228a5915d211dc59d8ad5157a44fc5a944779f461c3464184770ebb19048ab4619ab3a0382307cac72bba2aba23bcab92bba2b421c0caef0d722b8c070823904d606cc1c08d510d7e1af49b58eff2b1a1d74ab0438181c208e435c826b03661afc1c0904d10ea0cec9eb810320350e06070805d0cfe2b845228d2d043e4264051841904721af470783c707020b9c7df86190672003c15384071e4e0e3211cc6b915c6017433f86b904d608e452d8ae10a8639c45228d2d296508e657786b915c608e423b82e1078e0d7402e80e12a3a0bc435c826b03661af433f8d7710ea0cec8db8d8719ee0e141c6936b001e4834307904708163bda6c3c2a7253d35de2a18a47148a293c65a8c5914b234b45059667011a58ac3209193111e3a6c8ba8d2126f508e61e3838100ba1ae4135867f162a2c245878af504723bba23bc6b904d6017433f847714b62b846c38af11f463ca45718d772b4655c43208543084a1c3491a8dea9b0f038413581b31036235c42882a3238511de57780e10d721af4571861901c21ae440d84771b0e413223bc6bd01c2383c02e84770cfe1ae41358ae10366291c5228d2d1c120232707c61926d5382635c867f0a864114b154d8785ce07dc9c34477878e11dc6df426b81c2206c3c4826a9acb2914696821f15c5354640d83c7024633dc658829f1e06483230cc00b00ba0f1c09182ef2386383c88640e181c201740ed88290c3130d61a582df27d118663c5826b8e324bf2070c26b0d72017461a8a5b078e0e0407086bf05c221b430c936a986b1ae4571826b01c230d46a88b470ef64b4c5524d518ee61e049698aa0986b2bac576826b01c219fc5fa8bf98a8621c45228d2d0b42028c5268a1f05be0f2c19c81e506c62ba230cc12319ee329c478937c84d7038435c88290d7e1af4135871926421e340ff8b8b177610d4a34426b9f562eec6f440e181c22bba11cc0a3047103860708aec84730b9c6a840e18d722b8c30c8d65186a186402e8ae10cfe03844388a4d148a287c696821f15d619fc6969099014610642a186bf0d7a2ba4386836303ca1f5c1e5833706723efca4f8c8310d20bac007840707ee1834734802b04d608e45fc82b2847308e41674c358c3230d46b2c77315d130d661a8aea9aa321b49b58d87067130d635c8ae30c3219fc5fa8871148a34b45268a1f078e42645fec0a315d21886310836297eb0174570462183ca3ab230cc82901c2080c99040e180ba1ae407086191aa2296a30cc6190c422edc5fa871910524bf25fac7191052035c3c7873b050e27bc14188ab119259c256ccb011da642ca4c4d5251625)) (q (ReplayFast.packedGroup 6 0x35fc0d9410794b21f8c4498543020e069a2b8c71b2c5e393a11cd46b079615c20d9c06b0d52330c62185cb0de64924223410793f225bc4a4898f13ca1c3c38888f5049e059c88581070d45047e08f86bf275608e40d9955a8d7f047c35f8e7c836701ac0d986ea913b1f743ef891a86872a541a18a78847308e457846eb8a5a206442746bf80d61aa408f86bd8796233a293c829119508e69a8806a823f01ac46c88df244d03863cf853680d701ac070805d03b6047c11c8f750ae1047e02e806b03b6047c07094ef244d138e3cc8dca887b572c7ef422187da111208fc0e100d6235446783cd023e017403581db01c2235466e84e2823f017403580e111aa233c0ed8eb5079a3012035c06b15dd039ea0791a881c7048497a406b80d6157c07080e30a4e039c4cb8f191d72047c62195b71cc5047e07089970abe047c039823900ba10dc27f843d09f2187c2908a1122e6360c429873d059208bc110833481cf038c03580e101cd155638c87890ecd149e071806b01c2039c4cb909501c201ac07180e70abe3a2401e82390a4e35d4a1593b88a4f038403580e301ce047c039855f17da08e402e8419086e13fc21e861f2d36432c4388a4d15d2287c5758981048d047e01e855f21b5039e2af8bd505ce140c07340e38472038402080e3023e0f3435e411f81c208e403580e30aaa047c039805d0e3659fc3998f17080e284208fc0e1047215c4071c0e1047201ac2af80410a4e1bac0718073017e310c2dd8a0d0866119497a8a110e7a047c953833881c70384035823900821bac35f80e28dd7157c0c1817f1b02310a35fc0e1047201ac0208f19233220bca16940f18863bc499690968aab157c6b9825b074e3a045cd94931e42003a293c06b0abe08e40708041024218a437580bf18e901ae02e806b0a4e155452d8f7500d6149c070805d0aaa296c11c85708aab149c03585550d7e461c44e88671b712276258882300ba2e448b9933a9117043c0d483708d7f038411c806b0aaa4cfc35e41a78fc6069c90546bd91a644f4467455580d6315c571806b01c254b4293805d047215c403986bd0e363454b3f91590e66101c20889c5118e2ba42aa87730ef6003c0e98aa48aab01742b8871b1dda01cc68a8ae12cfe1ccc2089159080e4a9c1fc92670c5622bc4b29457008204540a8886b0aaa062419881d328a51af607082390ae201cc72e4571a67e51aa293c06b0472038429383c5230e4c2c020452780d608e407083c505ce461c7ab8f0500822edc25581210c491216a898de888ef043c1b8406b80d62bba071c8d3119e204c478406b95c615c424280e10d7a01cc5fa805d01c608e42a1806b10e211dc01e852715d21dec54a805d0d7e077c8b9935b2d5d1f260438e748dab01b473a45278a862ba45738aeb158e2abc3868c3888ef21d419d8fa308ee0b7c8db933f00820b04198888b066511de57487c922ae295c08ccaeb0e1a183a035cbf50a8615c424280e10d7a01cc0718a4708ee22743e4805d14b20b7c62c8fa304720384aad8dc91bb22294573881900da0fe41c7904511a639d436a831910ce4dac193917300d60b2408c88530a4e19f244ec23901c22b9c82288670e3a1c7c97a800f023e010236ac6d510ce4dac311861f0232128c81846d59c6a4f3439c46bf98e239d443386d48d7b2fd40718485047203842b886bd0d7e1f263208ae68d7f204c7d18bd3078e08045dd8de922ae321482646bd91e2337499f88ce8ae3038c578448580ba038c11c80e117aa0f1417388cf11e2211440c8041176204841c681b7038a1cd2125c1df0e79038e125823901c201740718b4914b632845ea82e70f922d5c28184850ee21ddc3ba8aa71606039c4fa88671ec91216071805d0472092c52d80e117aa32841e287c909fa140c5ab82e7162a2c942a18b49167e039c4338bbb1c62184cb4888af07f2035c5da8735082206d45818339084a146c051857081c708e407080e3048f2bb48cc8bed267d038e571824b01c2038c02e82390bee2ba43b9848509be2b9c5fa854316ca291c5268a45144a287c5758ac70e1a1fac91b889d09e6255416d82d911f6001c47a89c31356369c972824713fa59f431f8916890b20dc417933f11a5038e571805d04720f14125883701c22f5477286bf105e137c3f48ae90ee62d945238a4d148a316451a8a1f1a5a13cc0718ae115d6554c91b8bfd213230b435e87ff1529039e43691db0c51038e02e8ae916ca293450f8a4718b21dcc41b823901c22f5441784fd0a0e1fa417383c5161a2cecb45870d03ca423c94f8339185a0d6c07180e70916035c24246bf874a4864653811b02461afc6d781bd190709fc1334c2d8f4e30b2628c1df06a60c5a3e4c82f0f920102616c8d313ea18ac5db8dd92b320fe465d49f597b247ca3e4c3c911a5092e0708e8515da092c57746898392414a160c2df0581092e34480e100ba2b845738aeb158e1f244fa8fc5152a1e0455782d3113a2b8c43a824b148e1c4c38a8c59198e36c483d846f11ea42bc03a862b1b9a40623f7c7ef202527d65bb8bd30a0e27d460247c98e32456434482391bd2159400782df0e32017410081d9038e1f241344bf996ee07ec5e9943918092f4e0fd8ffe858302cc1604ad785b241ca513c06d1bbe4732511c71928c127d638c878f1eca182c08a844912c9) (ReplayFast.packedGroup 6 0x26c0ab83190e3a21f456cd2470e65026e007809b00620c6426d887d288911ce32e8614810f0e9445588d515e60b841d2835706320c5c901864f010e238c46a84731f822b6417083a506ae0c6404380912406193c18b92ed298a07640f0800f19f21c7420584d50e661e2c90b80b3024e32c487d83b91fc61f3256cc357074a480c32788e305c20c5c18c808708e6290446a8fc111c201b45358a6f13aa34bc50592ed2c8a53140ec800f19f21c74205862b0e661e2c0469695242e15ec0518ad90b4249b2239d2d10baa0d5c782929d016e08dc2398ca10b79412e2e3843b0f2e38cc7dbcfb72d39411e79d83ef0ed508b696885d51e0a4a7405b822d08e616fa822cd210ae540de00983dca063218416a82d711f6414449388070e9d1aa646c8c930d5222aa813c02f03c528ee44d8a3aa0471c6c8b0501b91b2480280cc4c30c0d404e2a586951f96167c1ed849c9fff0e948ef49878c5a15145fb49218a6a1eb4245406f85a6152c08580a500de166449089869fc3467c34a8fe09fbf152c44b86951c913ed647385d920453ebe46d909e9f57199c2c64fa38bae199c67d4f8d989a350a7bac54d0e2627927b2c88711121eac4764cb98b9632e27abc1590cf53ca626b84db0e093c9e2ed91069cfb214473e884e9e3316dc0c28b8a9e0f34dc7c68b8a9e0b0d5c16f8e071ffa05e48aa4ef78f320b7c66c941925053bb600e848c9da72ddc22081fb0f1e1c648ee8bd3265a003c1748ef1265635fa763c4db063a572c2c386749d731bfc3838c4382a60672495d3810b1901fe0ac87270e76136c1f3892b0061012652c8c59112215148b3857304f604fc2668917120200a449c89ab145a012475c807f05ee310c89089e49d73000c200404998b215142b984cd1122273c1fd87e5188601fc024804713ca1eec9e74c4398b215cc2668bcd188623d2275c8910006011c9e7824909d612726b2cd651f293ab644687f10eea3a54345885f1c913a569178d1e9d03136c33c4e7d8a6e00bc1644e71805619e2733cb610d0a2cd2731d32f0f991ede3db86009cbf4a8c4ef4e5da6ee0102727cfaf16c138f658e8b270c622c6a718c8670aca2eec717c2011e7538ae4dc90889c272c742a18b0c9c1f1a2c6718c2b043d377e851805d1483383c5208b08817702ec5e0c1d9210d02ee38c879101762f048b1902497832f044738ddf0175383e5208f0697831e44b0e48bf95e218dc57040bb8f22587405d87190f22003c17293132b1a2384473886d14a6017c03288bf00621ccc20882e519fa0d2c2f683191c56409c1da48bf91ce23843c88719001e294c172886d0ace31d405d88db1f824d1c0328541178215543f4896d07722bcc45f925115c12f0647388e10f221c640078a5305ca21b42b380bb00d2019402f93131c1e2f043b28e2b1c2645da715c357097e45547334e138ce61c640d0815b061e23fc9f985ec9c1f1e4405d803d088a33f423285169bb700fc1644bc18ed2477440b804081771e4438c800f1aa6384c05d8b8b00824b3421d893110a6214447390468177158c3c887191aa64c4cac6803b01760b246ed8e0f03622f02709c7910e32003c3b4876b102e42b405d8c189c1f1ac42e685ba9bd74af406a4ddb81761d946ed94649bbf202c38c87910e66593440b881518e25634203840b008200840188cfd06960b7ca368deb1bbe27ac05f8dda9bd702cc6f54e09816606546f5c09101e9377e71584070bd931563d58c549b9b1abc37f4dc3a68a2d84b0288b89b7325ac96f83869b63171c9384daf976a2ecc1c34c09912a225c597425785da095a288c5c70aae14446044d878aae163ca20805900163024a9e85bc9aef238ca674d75816e53d26b9c177034135964da8d2d236935762ec92789aa307840184c2983f630a267bc58f091a219c2ab855d108e47d45154cc383920c1265dc6332bf532864358561254e0c5a63acf3f166a2d043168b1688e711cc0104c5791c64802621c2d50fca1c544f24c398f322212616c721180b1e649414bfda1d607ec9e8879901ca0b2a5fac465082e11142c28b9e97bf4ab425b4bb1830a1b1a5c8cb19214615da56bc4351c45296e208848c8d8f1b1c02e86cc81d7017407549fd948227f42ba4a418a8a150c58d4a0d96622cf48cb8b2293eb1a044fa49fd9e7e18b459a49f983a207cc11f49f5948e29145278c591a5a282c6ec91b30dae0fe48d149c389fa14243834997812e0d5c2f0937301fd1bce4258733007e0a94379884e90971ccc7bb88570de711d482346eb91c6546a354c66b13c11a8e2dd80b5008115c646288c7031106ce2dc85bd0d821b0c031800f008220945ef411f8e361cec0f081d92686135401841078b0a35748a7406ba6be462202ec10700d61aa446e88cb00ba076c9d58dc2820f047c62b810700d61aa408f88cb119e209499f4107820e01ac46c86a300ba047c3548239036601cc425857115811a8e08f91032901041e08f806b0d52041c96b86a28d7f290442846a3823e041c96a8e7c820f047c62b806b11be2bb408f81b300d61aa473088d92d2608e4039805d15e22b8c5638ae115d20104449877328aa2d943f48a47149a291452c8a1f034e13cc083886115ad041e02e8ae116ca29146968a4714b201ac44987b30d9e22cc2fb85712b522abc6ab8106836701ac3548e610472))) (q (q (ReplayFast.packedGroup 6 0x4c269b1802d02a64c228cac00f00824e5c2039194a7ef1e7c77f53f3a7421cd29f4c71113ca06bc3a851f1a4f647c460c53db9db60f3c380803d0a714b6638d908b04d63b1a172c2e305c91ede50289cf0f6d3dc636c8f710dad3b0696c92d51d820102974d2e925e935ee3408d7aa78f222444285cd11d938167d4928a8ddf175470283570f4a1e2c16f8e07016e4a748909217037a3c1462d8cd30dde4af42dd53b98ba21e8c6ff843b036213f4b4e53b78d0a335a9b5c40b00612b66057936b15b2003a077c0ef28ce4c4a9dac5691a094ec646a8e049b971e946e553ad869657b4442928b2757328c71a503d915240f445553a58e3e078a379c6f3270f0a0c164537d81220d2418c4ec79d8e22ba9b9c05d11b219d29b2cc73115222ac4e58159023d4d7e045800e9b17362c7f3535588c651fa35ac6b30d694d462b49208a2bb45741c2534f86ae179c47f534991aa4d1e46788cd1dca4d0e28486c6a657237444153239aa20c5a713c81d1c4d4c4656b84350a7613f481242e585c20b94a9f9342a6171c6c81652f58e3622ac454815900620a1c03f8f46a5e71c6c3e9967513de2ed437088aea5e31e6494652e99152302c26d9022a5cb1e8ca4346b58d6a0102715ce2b140d4b86282818500814b7e1a6942e9bbb00343928f3a81ab1c6c39987352cea27bc069d1e30a061f3a041c889110e1ea4476404581a60354022808299eb003400492a71bb9203e4079580845b0b7c1a88ffd253a33d411651f5801237148fa850710614b5e9458d1ca5a705e40bb8338a593178c47652c385c20e2a95ec86725471f3c28187d2a517158c2b0800ea26b0f0489a526d812605642c65267888634dc9e144858696121287dc03d2b4d34a669491b499ab2e3c9e84bfd85ae0b6c55c808715a11b863278673010e2abc573864f0ce65a9c4708ae515da193c31586732d4e2ff43708cd511aa2bcc82c88a70a8a225c9238d992d4229ec6fc8573140a1e941fc89cf0e661cf430188690e361c7c0ee810121f60e1a923cc59140a37e4b508ade99ab2ff45f5c3590baa3c42370cb0d0c9e2c2c33996a711aa2c64342889711c22c4c5fe862b17d6280c62588b90dc21fc4173926697d72c3434296a117d52ff632786732d4e235447080870c562ff45798aaf15c22b945718cd514d627546cd8a7899ab479c8cd83b91ebe40aa5fec64f148219ccb5388d51f822384043862b06b22ff455f8ab9156e2ad45628cd523ce466c86e83b91efd33565358a6f1a5e282c2d08df90db2028c9748ab097fb49b43278a410ce65a9c46a8fc111c218ac17386d32c922ff466a8b131c322c3a66acfc119aa4a2c5988b3d16b62c045a38d43185649ba66ac7b31f822c6c58e8b2915ee226ca638cd5248d4a2e573928b165a2bf45a68dd719aa46f2945cd7b15f22c1c8de8ffb14d629bc16b82d513aa34bc5058dd90a321d047f7526d8c9e19ccb5388d51f82238431582e70da659249368bfd25162b8c5738adf1af62ba2945c64f0ce65924b5388e1169e1e9438d87331a360fa46c14bfd86b22ff293cc7f123cd49b65898b111c32499e6168b0ea48f37e459152359b323164917ca052b5d48ae1768569293548a666f95071f73337c46793a31f71386657a8b0b161a2c245208dd71c32365a905c5d9197e163488396369c4b1a4471251bf805a3dec8df83869b87520ca634d599b862d2a046cd2f13aa290404689fd2d29343e58c8b0d1616262495240dd85be0d2c90b803b0306081493d4059a36e0b7c6ac8e1f242e037402c964124824dac20687389103175444085c72bda1e2c16f9299242e1cc42d48d0ea2e315148b2857324c601e40389170a407098c9a451ff900e0eec45d50558e1e41528fcc8df262147ce165803b174915762ae855b001e219c8f7c4130e6d07fe39281ff1f5a1da28f5c723088216e435691e98b7a3c642dc4cbfa69632fa8f2c7350e66078464b51db812e19a42c651d79a6e2e2a8d1c86b23d5468631b8b1aa30f316c669517da12e1dbc75f8cd2a2eb1da48ee8830a2e717042dd843b0be9458e7e188b89d7f061c75f4d318a9634c28b0c5930b22155c2f95151822a189a106c1fb0f2a083260bc5e7182d44fe58a8637166544f640b8815008144ce17d85c09f4b10e47d2420d8e420832891d33b11a544861a48ffca217175c67d510395d243f63bd8a94a1b741cc8fc50bd91be1abc46849218bca006c4904943a17a250a621cc430dfd430e3cf958d1fcd42ee2ed8faaa167466c615919e9a631a54698919aa15b226444f90a395e6426e02e8ae4a12b006c82d80b71bde05ec970508f97a63b4c0fd8b77180e060c19a908d8882284283ec7a50e324a0c173907c9a07187c20d86e91a05420e9ba950ca0fb21ac4348e35155e284417496a7158e22643d282d10e6a1ccc0ee83f907ca10341f3934316ee2b840ed8aeb15d22b943fd870d0a8a334485d8685117e238c573507391720a7445e50718f4e2daa7f1c0410d664b5a662c71b175b22a439989d389b62712239c5cd24f110f6b188b12825b04b40d0815a8137274c2ba4087810e026c63982e1074a15740478cc50632078443f8ee30b19021e1d282e1010e026c004834b062e0c640f0953b00be346c5d6409b99f231cc46a808705c20e9423991d701363b8c13f95c2813710f40db827f001e) (ReplayFast.packedGroup 6 0x82217c5d50aae158c1a88d74856f0adc2179088842b146c6cc8c59140a1b7c0c786d70d1e1a444eb8d5b146a27446088783067a004c22f908907a60fe41ff84f5136608548188b7317ed13d601489030ff25a320f8caaf0aae16c44a381f10abe15045798ae114f22b94576862d09e907c60f88ae6928f07c42d885572516157c435854110ce2b9c1178af315e241641178aaf18ea2b947d3822f18ea4d144e889d5134229743019247114a04041c7838b036e40b2183c48f2ce907c62e685570abe158c2b080d523a61ac435681f108e622241a7894683e3035435686b10082474c945886b060e07c46e7430781aa1ab435885b1060e474c2ab855f0ac615844a3d2b1284259ba06ac9470f16035227ec9c309fa310a06ac94713324a2c10085b10abe219c60a8dc523ba1da42da8ef128460354775499990d6219c60249478b9a3a8c47388e324e2157c2d885572562251c5448a8d0fae266454349478abe155c2d892b1251a251c57849998abe158c2b0928b10d6219c8df49478abe4a2c2ab85630ac221ac433894716261f5c8df8b10928f157c2ab9345155e432c2a0807b15da2b7c5728ae915e62a5481588bf002615d44e889d713b627546258909128e297445d87e122ce40d44cc51bf84c63aac3e792bd24ee12d441982b1237e16fa958c905251b29e4557833d1529457e53a8a8f028a29da751c5cd110e0d3c441856122be16fc05f8ea3251a1e740ced36326120672946c5cd110e0cec2ab855f10d64a34381899d281222b41c38904a51b1734443833b110616c42ab855f0ac221ac4338d83251a067438384d9060e19ea946c62b0cda054c0a681590e0e270c1c3852d09ee1f34ab5873b0392572474f948ca2bf111c27c803d1d7116c62ab855f0a8216c48af928d0b9a1abc46593170a0e3a8a946c5410abe155c2d8915f1f720f1481e4ea39d4616fa940c6c1261d3ee62af855718ea15042d883c5155e3ee452e924715e1457e46a88dd118e232463a915f14ba2bc45ea92479486455a8afc8dd11aa31d446389d522be0f14570857307f257a2705ce0b22cd457e46d88d522be523a914c89b1669457e46e88d518ea3ee64ea8fa795c2366453c4e6d9cda2cea482cae114f22abc4828ae49e8f4a2c9d4938e8b63158c2b085b10d861b048e9966e8b6321ac46788d311aa236c2d891a915e22e9caad45b1919e236c2d888d511a63d1c41192269e8f15844358447259a02fc94085be8b634a2c4358f471f7220fc2d89327008208048d445b18ac615842d886c3118a59e27a3d28b1e8e231c7c9d3170886371a7a3ccdf262d39b69148b108ca3506c381430790ce155c2b0830711c63004455866b1dc20a1c7a344f58d0a48d2183c5570abe1e2c08f822f15d22b7c5708aeb15ca226c9d6411f9b9608bc38d81b90f16047c0ed830725d2235443d88e309ea194494585610ac639b4ab2908b13de4af43e784b5106600b426a803b0562049ca6a8e689cdb158494590231d564ac46c1844889eb1c6c93b902309ea1f32328c5b90b7a06147c98fa70d950c1e08f81b90e364d9443e95ed251638d208fc1b90f16171c2ab8d1b060e48146c38a55010e047a183c78b081a194428841b99b9611cc68a8e6d2092171c2ab88891a360c1c0dc875717663f3c06a50498e361ccc68a967f2aca021c8af4e6d8e361ccc68a840d08160f9cb3f808725e5372e6d887a508e6372c38e8e6d26263454399840b07ce4bca736cdb115c236c473681db2092151457250498f4a4a346d884731cda076c6e5871d26262bac923932d2832412454093932d4d506655b862d249d4cb692387a508e64a346e5871d26262a0c55c904980f641242bb52478f4a11cc5738db11cda076c57292472d4d372e99681f32516003c1758d1b2d4e23546d88e6d03b62bcc604834f265a07cc007882d07724a2c1758d1b24e236c41178e6d2c2622ec6e58a68a65b1e94946822f069e3c3c00f824105960a8c89b932d001d503e3d28d66a72736c411781db0a8a18b444d89a920724e4c544868519ae5a8453d53b78d0a3c8a923c22f0c5a4e4c342924715d94e4e46a8af2a4532a1c59789a9157940e65428b2d167240e455d51f391aa48a2736cb7703f61e9422187191cda4a3421d801f045e0d3c8f94dcb845e173457385d514f2174456f8ae118b24e4c0ed8ae915ca26a45578087158e42b46e593ad95ce18b457693b715e5372e2ea88d51b964eb29c9cc590b9a2b9c570873f0e324e4c57285450c5a15cc1fc906f0e654e4ea078a950e324e4c78b540f98b2173457385d514f25064a078ae4a8332b844d48a23155d503e02e93bfa0fa2bca9c9c05d0c2a2b1c10385cd05be44123aecaf11f162b843ae8ae6a597125c9c94ebd8e420aa48a382211d793a3639091c51d1a061c96586c69f030ccc1988f810012081281ec8ab1dbe40f28f4cb2d0a8a2c3a8e1caf90a8a2bd2729ca9d0a8a2a62470ce5311c2326499f49d395462a5ca618a9a91c3470c35a919890af23340c388ca817302e40074475a77e2b5444f8b2e845f23843ce8475110a22a44558159050a00c426d84d91d9608bc7f346f193a622a223ac79d11c2215c44188a911561bc40928159132a00c423a82871d952ee61578bb88de7212c379873498f717443cb843b18f614248f44b8f8f322e3aa00c2b10671)) (q (ReplayFast.packedGroup 6 0x91c18b893f21922f6421b85bf0ba60274096928d0ce62fb495e8aed15d22bbc43a8773148e293462c8a1f06c639b2123c86b01a20cd49458fbf1f760ccc98b83c50ac6158495381bd03e608042a0815506360ec45f692bd048e2bbc49fcdfd03e1091e5578ac71f8a01741698247168e2cc45528b4f09fb28ec3bd8e4a848f2ba47e2877310e6046452240d1a516158c435805d017e03441e2929f037a4dbc79540d19f9e4a2c2ab80b72bda150406894f314ee2ab4565807b18d2155c565805d159e02dc8e980bf0b5218dc3168adb15a213f498b8f5081a302fc2b180b723a616a4051928b034a155c2b0886b0a82091c46983312466589c3f493e727aa208c0f280d115762afc5b18abd193a2d92068c05d08ea29cc169834115d23e6c0688a47166228ec5a740d186820b4c7cd877326e2291c5278b2f16222a8c82a893f00f63654b4280d10c6a3fba539ca75150a29cc5448a8705a631849b84247a516155c1e59317184a29e45708aaf00ba0d04123890509fb236427e9066848f0d0402e8ae515d224145738247135235145b24fcf8b524a2c2ab80b72bda2bbc67381f0847b074c11d823d0f4e007a7cdcb7910e61dec5524e578d5e23c2328c5450c6a0ffc72b414f8cd22e7c0a786509f1700fc01d86c71cc1351e04986691a8d399e31a8574972b2e545474d599cce35627bccbb31a353cee6eb8f178c622bc2751c77522993a3e45c94db2aad39562a085451d162b3a5caca7b150633c45ca4da980da45926ccc7a3225d35d6572854515c1355699883e90e65353e03680a301f534d696a83cd1fc534660ec81c69a072374679c8cf119a209435a4a5394a63e240074cf195061a145404cdba2b2444c0074cc3973a2a1263dd35f0631310e8f68f8b15b530460e9966298131564259840d21052f162a18bc510e930162a18cac9803150c72a887497ef22bc39e838f1985120e203848297e7010440f8d7097b3172c6aa4b738b2a1b3c3408b7329452ebe18085770e8243da5d6c869066a070490b414395b2485a062ca45018a312c839413b8276050c36c4b8f882a19bc26e4b89816e0d44010944f1e0a53d25b9c05d16612db604a95b094a31784444482bac0e4dd23dac6030c0204cc1ea8b968eb329a445e444d86a238e20dcc1b900cd0bae1a880b705d621ac6a7928a85d70d442ea905b16f6110c3ac818705d621a42264759905a1d62175c5d516f6110c82d8187089a301c17482eb22f91d6684b85b71de118560c391288acf10ec38c8dc5251602ba2b2c1db1112019c02e88871eba1e7447644858ab24dd42c4858d28e6103c4154449812a35f2041c5dd010508b659d8b4515fe3a5459041bf8b8e3152091c5e106b243aa057cc7b19b5019e05786610cc62edc117812303b6017430a878b0e321ccc1908bbb10da06fc5dd805d00ce0f9499e92f880cf2eec5ef800f00ce18a20dfcd3725f20f9450841758f165632057cc01090a048c0ed805d0c2a29441a881bf297a05d4057802122b221b45d6879903f643ac0078b8f23ba0fb468141bf82461214528822d06a208bc0ed805d0c2a21ac2b28567001e080419a8331016643ec2228eeb2cf105d6242812303b6017430a94bd015e21b416f8174815f0d4402e88690e461ed40578333066a535c67941758246076ca5e848506a2017430a915902ea221444481bf0c3e34dc68141bf845e11240df41758246076ca5e9159001e21b42428a51045a0d4402e861501ae2e240ba887b115105d6a7a8bb10c4605d4a81422d86a2076c02e86150abe175497880b716f608b469a802129ea1d648ac4a51824640ec0ed49c3869e43aa305c1fb0ed9121624285670246076c38c886d00ce189c31189c920fd121609181db0f6a121402e86150f16182c7478965115e1cd443693cd1dbd182e09181db0f161ed424289c329ce048c0ed848513861ed43c5860b2cb63c5a305c123090a076c4e1878b0f6a5554528860b022a44a47784a51890a08bc09181db0f6a270c0068a510f162fcc02e8f8f23e929460ed878b19e2238c8e78bf293871e2c3da800f1776189c20d861f0296475c69b88ab0882238c363474986aa2db2242c22f00ba048c0ed8749037e22bc30a84851dbd1d2609193e4837f06fca99874917bd082e2208ed4837f140c41895f300761ed483441238cba22bc0df91f70bc219742ac8123217258d490289c30416408418584a710da003c0e091f0938719742ac9635229e3de476f8c0f2b811b360aa8287062a0eba0dfc1231b521974a7594731f9e3b0c2f0887b10fe17748e0801f082a06fc68c89e102960ebc4b28287050a0c844348243242d06fe32e8559081a105438c8f3b12ca21b40df96868247270c4718baf0cba29442e385e10d9a42e47bc865d0012048a366c65d0d99294632e8baf0ab216247e79473229e0d445284947928e017417749db8b121b3620a939485df2bac44a8af28247156402e812305de2f646078f8f0d9a4c7c5d449c39b52193a4a3c94713b62dcc4e14bad86b230e2293c8cf19ba149ca494b7391aa1e2c38c8bac93b73e6c9148b529387251c23a822f11aa0182417d38b1151018617383c512be23342848ee5105e4d9c1558941071a0ea40308126928f30245aa889b166d16c63eb8b2e89eb098c95e442f8f3a3aca0f8c1f1251621ac1a8842f1ac2) (ReplayFast.packedGroup 6 0x237468185a30a4e233491888cf1dca1ad435982ab05ce31949b345a38b46234468194fe934718dc8b845a391a220dc5638b1b1a0622cc2e685d91bbe178c02e8abf213e47fcadc8b53166a2c1450d8a21147610944d182d31bf6168a8ffc8dd23fd427e55f88dd23fe2d2a55fc8dd1d49234656388dd213e23447528b4691a3340c5a7870d1636178c58085e71512017459885d9162622cc2e68ddf11ba234451d920b05a62d643758abe91a32c0439f89df1436365c33f88d12d4e1fa48658d1ea41718dc62c8a3b05b21f7c8b8509f845e179c2ec88dd00ba427c19d834b12092c6e2e685d90bce237402e8b1b161229fc905922916461e74442833b24622b1c83c961d156948c646e95351c6148a62e68d032732482e2e688dd164e47fea0b88ce9d4b4e8c718452791ba149c75286b4a3ef1e6467251f1903247b6a4988ce8d2f152c34b80a70b4127e600d89f90a6a17947b9848d07ca52b463780faa3d71ac4925429b8ea20a6c3a651d7869229c28e7c5c706a20d2c6c351bf8302495a8dcc08901f504ee3408631148e29145278a591a5a282c452827b139e152c2d0813b0db227943018161009e245c1b2944a921b1f7c79191a5121a36f27a5c63d1e952e062a58b80a32b5544b5b517d91be3b3c35a88caa2b3371ca9b832f0e461dba305c7950c15313643a8c4d23cd3dde4288f77106944d63c888db29da204ca778c8d109e0f3427d8040a267141c42751298c6e0122890cdc5251542361a6908c96fb219c5be928aa11b02dc66a908d27a1447634f9268a20f1ad446850f7989a31e2875d0eb02fa158a875d62502fa002a67fccff100a4472864d2cf066142e63c780ea990b21c46428d56a12f173c5bd5095900a30fa847c16d1179420e8558d269fef23b47fb507f869e423a833c3b91da53a3628290249c2b54547464c7b970601ac39a41759dba1e2c0ba82df069631c497291b7003a00b41d6931118f52e0e3908cda942b0d2c50a82df02461784801809516da2e0c01080fb050e265c70a80b30062067c471916c83070d2c16f83311832060c994505986960b7c100833118321b260c180c085731b24007421d8572087281ac78b2cfd40c60938c2c99571a746554b898baa2e226bdc62d1af534d669a8d028a2354dc288453b882614ec5b5873d005e4e9269ccf2314d634bc50e85a51a721d527e1cc711cea46dc7c7c71d001d243e3188681121e46d27c0cf8f1db63e027b2c34f1ec93eaeb3a90529daf1e8c8dc45398a7200f427d94dc9487019c32e8559231654a2470c79f109d21be46c88e084d721bc13584759dae11d2437cadb18860174521426b84d633cc56e426b91322b1a083c8991166548c7e192eb0ab219744378ad1115e22a4083871b04d61054a2b86cd0dd23eaa083c65d0ab242e48fb94370bb61be4083862290df3f0c97588b310de1b3c32e9498a05b07ec09383389e674a2c94e8d6103ee0bea28fc4011e66147a01ac5451122180c30084eb021a00d424e4fe383ba3b827e7d39103b2023a65cc6b1016a32e27abc64b1ea301e463446498c9213346004f158d22461436c4ed98d2248fa024cc590092459276bc05d2a45392e1a685d3212933ce46c8d3519e538c635a88ce9be306147e3411181720444b5b4deb8bb61634095808898bb14e427c86ad18b9370e33f8c5c9ac3173c82d4d5591aa23323adc75b04023516047886c9a3337ac2ba4491911a12425c4c2eb1711018602e80609a0b225491841b380ba06ca4fec56b13f933b60478d5499d708bc9a44ca19166370a083c65d020d2e665088b98993b4a2c8994c27811e482a612c86f01950fd60c083f4980f22648ff4acf8abe38c255ec2e91ac12ab608e8c2694ef4a2cb214a7385c634623a4c2e30e91267e16f937c927f15848f544efa51613ba43cc5592a2520b617391348f930b7c89046db903a37c2095c55b220d049ea1d8a10811f156c36d400f811e003a08bc117001d0446088800e823b04740074085810a003a044c089001d01a6034800e80c7018c007405f80be003a02dc05b001d0196032800e8087010c007400b8016049a004c0090255158e004812681830024060408b813e022c36186c119a6158a045c09f0116587c2b1c82d10f102f65548c1b1609022e06895ed05be027c01e803f011610dcadb9413232a3b640ef82048117027c04580bd10f1091e45f8ae48117034400f803f007a0794af682df013e0ccca1985bb0b82501c1e2841924ee13e4603921703be39d418b9325011633ac76b887b1e29022e16f81df062e0e3caf6800f1cea022c036805d0bea1aa48b68f57076a105c38282810fa24f8c39e88df0e161dc41238871149a287c3a88422848f2ccc58a8b5d19da459a068c2df013e448405b929d079a0f2ca198fbb280e341410287c9001d027e433886b0aae158c945856101a20cd41998fbf03e64a9c1e293171f76027c8d18ca1236e04b40108247133e3c12123d0c927422fb48b6412d886e174c2df409fa51621ac0688335037a0ccc98b812d257a0f342b183c503e608042ab8541127e027c539819f048e03d407c85d3004129ce2b18561254e4a2c43391f917b24fca123caeb15de4a3457488750e1a183c522412d90d6034419983cd0ac601741e2833525163efc7dd93170ac24a9c0de81f3040207942ab8867005a)))) (q (q (q (ReplayFast.packedGroup 6 0x1db2519d06d15e516762ce91f703f60d3c6c6886906620a0c8c049ff8a0a3ad24d6c8ed1865265e46a8882907b219c94587670ed2110c41e497786a2294221ec43d0f16584a3dbcaed15d61fac574443d8fd2265c3e588d51d6a317c7dd89ad1fda2bb48018ddf0f161f2c3f48eb50cfe0354033894712ee2fec28d843d168a2cb458f8b0f1baa18b43db443d8fd610f45978d7b164126b63e588d52d4e1f2c3f48eb511aa317c7dd80d500ce1e8c3c58aed12ee2fec57487eb15462cbc5908d65150d265e5ad878b0f811f2e3c587ca93133c5c572444986ae17844cb84488f971f2c5768da126a51f063e08b4c92ef2bf43f58afe910331ac395858e8f972d2c5ac87eb16a5100e2ec8f5d11110b361738d690ab23a2c88995912aa220b43138c0f0082535c3e5412d85ce02dc7fe9217175a098ca10812d282a14043ea420b9142556c2e3864f0abe082a10ac5c708062c2c59887d7059a2cbc5038214859b100c59885d115f22a743c189ff0a3617545408013137211841fc85cd1142171c59b8b0b268a0b343eb8b2f0e3608543998a0914061e2c51a8c4b165a44643f892951102335c88288bb0d22349a201c8a1268a27fc16685c70b9a17542e88adf08062a3c6788a8914fa37e45038a050fae275452c8a8722ca229438d806d071e286c0f88e8b22bd100e57685c70ba217542e682cd13fe2b7c4c488a1268a1654579851b0d0a4a945038a05140627544dc8a59139e312c45287d704f61f844bb85511ca6151445c878308061fc43fb89a5135a41824bbc38f0c06180409a83d512ee146c4d4916500da286c548802900261e0c4e3845f09d212724dbc06d1a7926264db8a7d13122c4c54c8d0f0f0638aa4dbc8a1268a15142b989d113ae31644ea8c4b1ab6281452e8b95114a09ec4db8aab20ee2d6a4dbced90d0a436a10ac2cd0baa17342e88b9513fe2a745988b3715f21e0c28d8df90e361a3c10a9089136e26e462c8a59146615cc88c8e251ca908564ff82cd0baa17342e88b9516622be428d86df031e1c6c59b8a9d0b2a0fe41ff888103e22adc7458215067a36b474f8ac691031c6c4408732841717342e381bb041657345c149ff8b9a2b9a166c8a10b8e17346fd900d1d4e17342e38da51e7e193c56381bb1a9a4412105c55f0b8e17340dd82cd04162084b51924917050b362af85c70b9a06ec06b8b83088227fa105c7210abe1da41058767040216ac16693349bf7171c2e68da51e7e06ec05d86f69b4b3cfc83f81ba9a9b1c847b34d3d871e286a69ac80b0f9d30e61a788ed18712f6e5ed910d0c46189c280804097b704845ed439b873609e44a84d038fd22f4a1afc35f1b4a365a64bc86b0b112e063cd8d8c947f3804a394961a29e36e2344c31b03c215242c78319081a4f6218dca3f06351536340868b21450f6602e8af2818f0b4c3bf8871148e331c52c856b1c3a1f5c3f187e115d61c6c06381410c7a0c0c3448ae4818f2bac38d82d3215a21c45228d2d149a356c523898f198e245c48d896f126e25845c085fd07b21534063907497030b4c8568871148e331c17f8303067e07240e7905303562b944c6c54b20e917f6040800113190f6616990ad0682166417e88f5039206ac8298b8115c9031e20e83d90bfa031c22e453b88261e8c2ee848d091213e429d4b71912e1fdc34c82b496370cec5cf812b157a022255fc8f3260a214a50dc2df2565223e3b78339104e4cfa1d0c159111e1cec1d08c96911f28fc18d833b071e18ac578871b15d6223c50d8aef157e160c39e877119112afe5778af10e362bac447871915d2219c1c7862b0b1e104c56f87791911286e51f91768743078451f831b07420d2c57743a183c205648f28771147e0c6c19d83a1158e42b41c7862b19122bc21d5c71d16e10c361868ee30756286a186cfcf16362afc635830d0e7531ae38f8f8e96373f3c564c591157f10548104a1b9dc6078450d831d147f21a45b893d894373b8c0f08587143528861708cf91dc619740f08ec7063a286e39d81731f1d0c166358304930b1a04805919692a700bc95f48dd8d6a47b237bd1050c9e2b1a377c71d2a6d108e2e684231a7a0d5c3778557244a025437b94788ddf108c2e680d5159256d401086ef06ae02dc4b6929d21f6461a377d34f03b6173456492d10ee234f4471835715da035417080b712da0f0c94e86ef242e0ee42b181bd25860e3c46e8b61169657d45a948ddaa8e584c1238b6e8b6316c431b8f128293052487544239ff21734564802103e2533c43e80b71a9a16ea0cec63d1235035646e94cf11ba34d44a986af08464cac3d188dd110e114c1a580d523d64bfc0ce84f91d71254e4a9898508464cac3d287a30ee22374619845300ba2bb456f8ae515c62bac53c8a950fd610942a580131cfe28fc33f850d1d7200ec77283cd220d2616a68895391ba108c6198ae88b47232c62f86b48a4f50d442b8c5f0081108e211852711ba0f2c1e686b519ba0102211c5cd15c62374b53852707961ad446e842311961fa41178d35128e168c56388b30b9a17646ef85e30dd6432c5748adf29a24ecc4a944238a4e0f2c1e680410d6a237469a85a30b9a17642f185e7261e2b1c4598ddf00ba25e4578898508462b7c53c8ae524162baa468d36525d1168e1e2852681332c3c5888af50eea0262293c5cd0bce) (ReplayFast.packedGroup 6 0x1f3c1228c172ba20daa60bc2d3072a224c4c888df14b205dc45284cf00ba2b944f2875d15d64b5435a475d91261c543ef875c97e720344098aeb22d22ba20bbca5911260e54452862b1322237c02e898f11420b4c1238ae50a9617fc571836d0d5e170c63b83b91b9a1c0c85e852d02ee574a595c71b101a1f3a3aec98f20ae1ef43ae4a138bfe418c0d493bc93230e541ae8a5913223104573499180ba29644498b2b072a4294452475d820a0dc22bec279282202aa1d8c57d0e65093e127805d0eba2bca127c24f0eba29641ca88a107622cdc5f991670bb22c621d8c24f14b2224c1ca88a105e203541d888a50fae31d47cc85e10e3615f44c887330f4a4a322bec40d0afa445a1d8c0d514b20ec43ce88db2bce22147f4833b198e304c0e4930b05a6093c449839511420bc41ae8a9515d6241453c87dd0b8e368c2cc8ae31eea443a127c75d14b22bcc02e80d5182e1e7412783b1967a284c598424f94b2224c1ca875d15e6229431580d51142017463a812b1422133c1ae82f10762263c66382d30fae1f8c7cc871b222e4aac0478f8b034a39bc19d835105fe3d144c8806d123e10544ba8b2d049e09140de825902020dac01883b902b635cc19c4e6f811e1c6c508805d19224af4596933f082a0cc40da873a992309140de8e6f06d5305e3ae8af301aa01746638a5911260e544448eb306762bb44528c130fae072468a8f988ebb32443ae8c170bb249c40a24c918eba3ed460bcae7182e1d744c78a5911260e5445082d31e9a2294267862b1922072413c8ecb2616247c4b18017040e073c4c481a9222251ca648cc1714b2224c1ca88a50c560d74620875d198e0b4c75b830300da3244572879d0676320467482f10ab2429c2c6840d0bc24a345718adf142241f43458ae9084a34e2648cc170eba0e5452c835d18822b945759689081a54aa019c033021d305e52c88a111260e54452875d06ba2b9c57689890fae1874575475d9e2622cc52c88a105e20d743ae8ae103b61cfc663839505a60d748378719182e2bb43eb8aeb2a1e1cd40e496751d6e559419d9314982f239c8048c170676324453c4f1395ca2b8452c839522cd34d63908d349e2301b418181c920a61cf438d94ea9d8f104c2eb90cc87af0f5c85b4eb58802407c2164ea7a51642fa74fc2df253a45ec7fe4e5f880a4a142c74e5583be0e3cb574e53ad0215ca727c71d2aa138aeaa8838a9c4b28441994e1d977655cc4e486269bf71e240754dcf85ee3a826d6c79501d5144e28986830dad363643592532515355605896b698f7316452c8d5710b6190a621c8ab198a422c454807f0f4e360a5bac86905a22dd25f9d3451c9e22945b04bcd977605640aa915109665ada5d7c0b706723bc41018baf00811e1ea70878706652ebe2e7928b23d52cd6044858e965f00343948b2c921b1f744864a65850e0554018461d8ab21c6c829806b222d18465dd95510c4e52dc5ed419790221f3c12a947c815f4d143278c42813b1e8c597809d032e1c6c05781db130502be057843b2241065e2d79226813b3b74597801d0b5e1e8c579809d1376193c30881972919184659a8b59164e2d4c8de8a6b13aa34bc5eb965f1e8231d41fc84192321065e5718aed048e2b945708a7915d6366c53291bc813b2cbc76e85af0f461c6c5d781db0c9e31ec1d890530a2e02745dd89ef03ae59d42088dc50f9e00c430e861108ca20840ad8ff7032e2fca5d7cb2f13071e8c38d873513061cca597c5af0f462cba52dc52f14b52cbeb0e92c919f92b368ec803f23c5260e4f78411080e2cb22d7caf30b5e35546c689831dba37f42e887a301a641b476b801d27722b9c5978b1316222a645878acd143a2eba597ca950f463b5c069894720da17446fe801d27722b9c59789d5143a39b45768baf23d240e25d7c2e70e1a1ddc3a684191f6e16fcadb848b2d3a0c9c2918bb522b92cbe5358ae911721a145978acd94d64edc572498395e61e8c2d78d5501a641b44a38ed7089e29047e08edd251a36b45e68b2b153e2c345418b1d15722fa48f38fe10c6a18e453580a513aa260c6978baf159a32525e6cae10c5a2b92069c71b1a2a27bc39980d30fa527766ec83f90dae586c10f451994de282c5358d2f13aa376428c8741179a27747284dad9f82290400e8dad16562c345418b1d1572479c5328d9a9b5b22e453288b914d629bc6978a0b15c61b5c2cf850d0832121c6d2c3f91b4315cc5704d8d8b5e2b1c76b91049aab16bc88086f68b5f1e8c0438d550b5e019a6aacaf3010e2b1c44c87a31aaa21a438c871f0dd633f41a592170ba2028c5208fc11d1e29ac69796a49aab1e8c39a87a31e3a1e8cac681d925ca0eb46aa4d658e363454b3a873323c61044203803f23b22cb26aad35f143535361738cf7091a453c2958db9105a507a69ecabf0f9d343e0eb803099e31e2c8244c5f812a1a22619d167136e45925fdc06d14352c2e74582e71f12023c1318b2d257a2c2a5c3c2810fa12cb63e787d30a0612d2585cf7b15f350841c24a8186aa3c42519c8ed18611ede00e853a8b3b1e8c2098c8101da44c2053c0a7014a2e1a152c59d1b1a0a94a4a443daab61edc21e87e914662a045784aa39cbe087a30aceb50c2a3552548c9c323ee07ec2ce85ed10d203946e74a819d6a355446a83cb030e221402083250a0a)) (q (ReplayFast.packedGroup 6 0x4a440e8808e84971e9c125433d9422101464b43038aae178482e8e0702f632ca15dc685298d01661a5805919f909e6202858884e7235404e415f9a2a057cac687332cea359426995651dc640820afd0d102bd09be1408ee083571c84220876f0b7237c42de41a98e4242120cec86d25160fbc7a18444826f0a3c15d410f98de5ada067c77910e1033638d958c81971c8478f40c980624d2c65b40c791c62212040c359012a29c491282330b1e49b47404055817623b4271404b87da0f947144033818e2bcc52c88930096081c0408d570065012e60b8a5911260e544528cc705e2560c7e2801700960152040cc1714b2224c1ca824f114a009466382d306ba081c01986471e8a18f41a08ae514f22bb45708ae71b5a176c064403394b2224c1ca88a5099e00cc13c898f05a624044a780cd077a0204065800111150336019898f147206a4065c03314b209e44498395114a133c66540c99e22452a055c207220901567a2889305a600cc52c8395114a133c2be89e504f21b3c66382ff0ade0204326404b8066296413c8893072a22942678025131e331c1698c25067e4d0417f8f451eb201542b7804a810300cc52c827911260e5445284cf0356067203bc0f501f21794010404b8bfe1932019ccc705a60e541818eb7004a263c52c8893114a133c0a0804b006624047ac894f1272305c1a089e50f7a0dac1b88169008e01dc0874055849e263c44982d313ca032c3de8a388067331c16983950606296444988a502823adc063824f131e09cc88f837102d2011c0198637199a043c4a6898b00aa02045af4055998e0b4c1ca830314b2224c4528141131e09cc1b88047223e05a40198637021e252c66687df0096015475b80c705e23f1453c856b112622840558af3048e2baca85820d21a62b8c8768ae8815719042b583b90c56224c4508b4318ea2cec8c5820d21a62844ab8936d21da5a0a019ccc705a60e541818893131e09cc1b88101009601540368eb706760bc460b834113ca3f143858ae10f4200cc39a873303a6103450896b718de29e2040c0cb0689012e66382d3072a0c0c52c8893114a050475b824f131e0d742a0856f009602ac13787df04e6447c1b881690bfe043c4a6893701020d045a88b1516661c6c6048cda8157012c2b78141099e240449c808106822bba03bd167010101560128aec8067219c435808f03a63244a4b4025818e093c4c78cc714b2224c1ca88a105a620dc45287d70fc6133c019856b00aa17dc31e80251d6e0c0c0368ba11202247c49c89750bfa0d04064833d16be545c7de8aa70e3641c444e8b03164a152c06690d32165009602a898f14b20e5406388370fae224c3f188a5099e18f448f8975019e17fc4b182d313ca02ac0128af280ab00cc2b58a5911260e5406388a5099e1f8c66382f100aa01dc103833f220a3d14367864c80ef01542cc8a5911260e5445287e30fae263c03b405586ba0bc44508a59049e031c41b8893072a229431580330ad6133c3f187d7131e331c1698b332a2e54248c5871b20e242e439a8f110392445418181411202247c326893912ea1b3c2fe80c32ada17ca019ca59049e04dc0638837162a069c4b789491126355c5af83df072a22944c78cc705a6009402a83030ade01d401989e508ee0db209bc3df14b2031c41b88930fc60e543eb88a5131e16643f28b19004a01de02a8137277a033c0d4807712e5015652c8893072a229426787e30fae263c1698901123e15f44a7896312ea27940e780cf00aa1d723f2c59914b2224c1ca88a5099e1f8c3eb898f198e0b4c6ab81a7123e25244b78963019e00cc17f833f039e00043aec1a9274d00ce52c88931aae0e54452898f05a615bc03a89e5021e05a4019459994b2224c1ca80c7114220dc452862b099e1f8c3eb898f198e0b4c1788eb706060cec1a081411f8a240448f891b129e24e44ba85fd0ade01d44f28033077211dcab78b3723162844779918f169911de1dd83bd042e11da019ca39268200cc10b43df94b2224c1ca824f018e20dc45284cf0fc61f5c4c78cc705a617dc8b3863d227e2c64480891f123624e44ba802503563adc18183410bf906ae52c8893072a229431e84cf131e0b4c5098c76818f296444983951142017445280c7048d05de59891671625031e6638a5900ba26440bb8c17018e224c1ca88a51e8a133c6098279005228b4367856b0c9a06ac3ae87e483572964449839502ee2294663805d1322305c0638f45099e304c13c891f12ea263c3eb81ab019f224c1ca82d306da4ef414a80ce8357224c52c8177198e01744c88c17018e304c13c8395114a3d1416984cf0ad61b3c32685ff13ca06ac0828395198e296402e899102ee305c0638893182609e44528f45131e0b4c26789011272247c4ba82ff0ad61f5c2fe859907be258c055878110ea29346ad806d03920f5c61b8ec715bd0f7e52c8177198e01744c88c17018e304c13c8893072a22947a284cf123e258c05583df221d031e4498395114a18ac45082f11f8a0d04576824714f21f5c2ed8aeb16361c6c8388ae3018e2b7a63bc57d13c9305e1278aee913b18ac5cf913e8ebb29644498395114a18f444e84cf131e224c1ca82d30eba284c4f24bf391be20342d1417782ee29644498395114a133c4c888df00ba263c1698ae513ca1c2c5f9875d15d6) (ReplayFast.packedGroup 6 0x33945bb89990096284206bc3f901ae26d457240ed8bba03b2717ce75242d1af606a8e2f0d7944be0da820497ff035440994ef1ab22ffa893c8db1919396e01d83c91751158638e85611cb50f9e38e83e70e650b8e1719252919721a44654e638fc22e825cbc71b0f1620748128f611cc52dce5b98b3c8293052c875407d94360f145f1814912d901d603a807d172d4486994964089ef13dcadf511f8fa2554425890b1905a0102465c71d2aa242c235ec8cf11960f2440c86bca2334cbc22385070f993c5e86e91e68b033c5c03688670b021cec45781c9071e445693f8872a22319bc771865d176a4dfc12b510f8826222c726510790ce1632842c7ad0a62123249ecc6f0669148e49e8926880b006c1a6852300624b04202828303e631bc8dc4283847e0a0c1204523881e148c24649f98f5a27e2365c8db06ba38bc84244ef8bba0b9c7c4855701962e64889843709de54dc365803b078646fa86fc7f7170926de4db88a4a1b70854ad24a818aae171c9028a550cf122064408e3481df0d540ef8a81214a03bc00f50d18e361e9439a873303a610345d98d448bab3b742ea927100420c0c5c450cda78a1222863c71f0e323e6285ec8e7013a1e8c2ee84130912123437a9204a173103438c879d18423c9236ec9ef0db942de38d8b0aa14b077c3d28355047e090c15091e11b65427e6e5822f0b3a0272844c78b0e3208bc9418ce516ee07ec1738507066e59fc77547b79dba1eda751ca1d1a5e3a8a842cac72a6a47c44654e2f878a57bc9eb8185237d23467f888d089eb13d49454d59807e00ec3634cbba9e25302056c199015a03da504c7191c5d27c685a87d10ebe45e249ac9f1126a32ea427d015109d26d684489b51ab6312c50492a51ab1264e1a581e1241d1b26ac5899285d30ba43644c6598ca25b283bc08f0b8e411c93890610e3a103471a8d86a0c32844a9b92169cfb003c06e93288913104c244848d09f248ec5b54bff91b62ffc73e84fb109d414e17082631a89412698b88c71192142a789c5e106ae317a5c3cf13093928ae5c3933a9327580c1e740ed882633a44c987a31456164c2ae80ec984b2a945918b01184a2d1a2cecdb1045e3b5c29d859d0039411e823840d239d411e2ab91cf1d12144281fd12d11e9224e3d38892a0671e9c44990f8a03f025477188a71ecd402e0478590a0131b0498d4fed8aae437a7dbc5571c693e6638e8c6f17593a1e01f88191d0d39c60178e709f1f0b7c8eb4f6786a6517a5e8c3c517a22f8a7a1c00f0b193cde3908f3698bf02547a18c5e9e8b02546f483491e874c040474f37903e1f525b9cb7316453c9678891169da3219c768808e9e3f10345d946bd8d8e1af402047838f062a5278bc5930b1e3b8c0b9808e8b3b167429d4f1393822e12788c08f0aae15be100856e9bb73f9c4ca8ddb0a6d3b1e56f8aaf152a1df405d8ae88f072b7c3c18aec81db03b400e4ebd98d64792740c1dd18a537760fa8ddc8653284419496b688b7116c42946898aae02541a485c90d1139be20c85549cd707cca644e2b83be431a714c09718d64f8c0184a6390ce298c0474e1d8e3659d439d4e079aa644f4702d2fd008137c650883349b9b104c38d907120451d8e71a900f11a60ce41a38763040936b6aa88e1c9b471c7438f94ac9ae71fa45e996129adb157495d4cdb85ce336c020482b83be0d1c792921088371564b518d812785038e6b680e30ab212cc393882b083535b6071800d024233ee01d82e719b70f0c5d440e38242038c79b8bb3179b0f0c4b540e381c62ecc2ac8187030a56845e6841a81c715645d9803d01c6061cad0841b096e00b4090838d155a06f473d8559024251cc2c88185030e336c188833699b7156409094730b1216440c28187253603c419b4bcd82420e1c4b584ab29aa2f340184ccda4123de45564a3f8ab228fa665c71d0e3e38aa65bc263290932ce13f8b9b14220a1c57c8e2b096251ba64bc7df0fba245a599cb3f164a5acc340805d166518ce304860520c618cc48d4c91816216ea400ca07100113a64e78a5918ea1f5c45286030c021f8c3f0813507b613a48934ab789521f32468d03f0f4a234254ecab5156e49bc5584a9b95362a745508aa51fbe2a5a63bcae70a9a2b8a61bc79d23c930963be8d1e8d930cd43648330982f4d2c5cf4c13829a5292604c781171b1dec5a34b37a7b22cda5bed0eb0b792d7e9e98030966f52b418c4801a0e63a6c4004b3595321e045894b31a0664dea062c88d01892c6e95c9164957b1c74254967494e310ec0d88ea719ea1daa51cd13d27e928b621d879b16fa2e3247fc5ed11fd284e64c8fba93ff232c46692db1f75262e3568d6092e70d3455e48e18a6a23824b7c5c50c8925360ef8b6c92971e9c89749399a364da474c48dd9d161fa4702489da4121442449cc5303ba3b8a261c8910c622294300860304f6130c09a8f589117219c38f871d16691f9687d83cf05623af23decbbb2d0e5ada3aec8590e9d1936131825b023a044c25480308c8f00f457c46158c02123c36d45ff8ece27fc30a45fd805e42d22ccc5c50826157452a457d90ce39ac945456f90ce411a271c8df22fa3b3c40c88dc88ef157467d43df8f4e077c18b88691ada4f621cac03318cd0db608b803086d7302c5da43598f4e3f0a1a2c89511790cfe3d08fc283a3))) (q (q (ReplayFast.packedGroup 6 0x432c27593e9163d0f861a88faf15d90da644885450c82459c52e8a5714c227544d08a0b0ae618042898d211bf20f5420089a507661f5c24e420b87c2027c105838f009231dc02e8ae51122151457386410b36281457684ed1bf227444d0860302022f8c1b48e768b370e3c02e8ae51122273c3008603091e04045f18e772ab633f46d987311c3913b61c78c7700920174572854515ce19045768df909da26a4aef8a7889db15d45fd8aae87c3082c024809f18ee017457288910a8a2b9c320916714ba295c53089d51a5e2684505860315da37e41f0895500a6166c1b484ec8b3731dc024805d15ca2b9c4d482d50e26464c3a08d211fdd0f861058049013e0174572916714c2282c5738c770c822bb46fc8a5d1a5e27541f084ed1352166c389d5e314fd166e10f8fe51ba913b655a8ab10f4627721f0c04900ba2b945738641013e31dc105916714c2282c5768df906d30d2c6738ade84170124365804911b6333c02e856b1142579c69f92b0813f17541058049013e37f41a5834f15da1baca7f409f809215ac45083e106d20b9c68d8fb90696027a1b4c3690e363b0402e967f10fa027c71a92b086d31c6c3d283692cf50f86105955a87773d548304369878a0b9c1a7940f013e0ccc3778e8a8417012402e88db1f2e1e74442906506761b2c2b588a1120901ae17388bd11720ee43f493191f525a2438d8d1b0f9e2dfc034826100ca495a024c06b15e615ac0248ae503b6193c05d8ac720fa4412024c06b106e2b9c57988a10ad602bc32085f70a8a1a14024835d0416312c4d088bd117241cc7a486010c0613b40858369170a25543df83e125ee1c4447b420b95ce22842b580af0c82274452b88a5248e0e3c16f820a80932b9c57986850a8a22842b580af0c822b1c0b482e713a2295c452838f00922abc105c34b17c90126573864115e6295c450856b015e229413d8a0313a21a142a2806b106e26a47d38f4d06a225a456f926300921b6453491851fb105a662589a1117a22e483986010c0605a42768d2680d72b9c450856b015e19041058c770776076c5728a4100d61c4c534859b14b2273c17388a50c060e3c8494713841631dc1dd856b15e622840578dec80d72b9c3208af3114215ac057820b18ee01ac1dd83b92a222bb437b8ce101391bde5378a0b1bf22bdc28c8ab08b3729a452c856b04160eec0ed8a4100d62b9c3208ac72bb2441438d87a524a10eee3c5856b04160eec45088ed11063fa404e85ec8777228461c406b91420eec02a83bb04162b9c450856b015e19042cd8a6b14d2275452c88a5071e286c6d9806d0aea27f42a095eb0c9e01ac5c1459b841615ac450809d07760d2c16f8c7715e602bc2cd88bd11720ee43f4896d24f61e1c1008c6f087e40922cdc34b11fd0eee1058c7715ce2bcc450856b015e19041dd809d0dee166c57646f78ad6076c63b8ae7114202bc3208a6b14d2023452c89b68b37544445c83b90fe225b457e8b1f01463f546fc43bb8ad6082c0ed8a4115e60d2c1788c77114202bc57387a50e2631c2105c56b07760d2c105859b1e1e03ba2cdc1db1142436a10ad27713e1082e1dd8ef7042a082c4d143bb95ce19042b588a113060eec52e8a6113aa282c4a182eb0b361bdc4718af292870eec52b8c4b14ba27545738af3114215ac05781db15ca2bb42a286851286385c81c4943914226e21ddc9831142250c1dd89b991da41924a1c98315ce2284320859b1286085610a89a3914226b24a1c56b0c9e15b4aec43bb8ad602742b581db15ca2b9c57983bb12862c024c1cae715e622842b580af069e3c3c5f5907f03b62b94342894315fa2c045588a7b0fe234ac4d4494395ce2bcc2b581db15ca1a142a288a1015e19044a18aec92ff3b6449149439bf2281c4ea8cd72071238e5728aed172a1a144d48df9156115b60ed87190ad91ed603d91288e271904450870b0e363284a5c948c8dd701744c1459b8ba23fda2b6c64f1f565594a8744eb8a8a316452c89cf24c615cc45287d707f604fc48d891711f60ecc275453995f63f7c58e447394d6275450e8421a25a1f8c4d143bb912218dc41b90cb0ad615142fb88a10d0a0eec5428afd1542146c6fc8013140e28144dc84e908bd0eee3428637112215143f88cd7117229ec54b8a6b14d2275450e89cf0ae615d489687e10fc601c43da40c79286135c29c406f95e2315c5788cb722021bac5728d77045e2b7c617843d15d615b4575822f087a2b1c55782d301aa2b9453c8aed15e622642cd8d7515c201ec03783910726238c23980c715c60cec34a902f15d21084389871512fe312c69689a1118646b449783bb259525fe4e8897f2081108634a82d31132577480e92fb13a21084733901091c72abc06a960a8b37238c688456d958e2abc6bb8a7915be0354579822f071e01bc570859b1ab901be5638aaf05a60354579889911c615142b6897f189634b4307870d0e261c54574906f1c7211cc19d8ae300de1a5487988f721a6230a2b6c56d2d4e2a52617c8e311563b7c61792f4996f3b5c57849cd83e632da166c2e7059a038c2ac8d6926ea203c889825b223d13be17385c70f5233f47668f65003a155c2778d4d1ad20b3488985872a6e4652288cd871f121442373d04b1c6637fc3cb86e68a3b147401489cc936b061c6694117822e5ada025c7192506) (ReplayFast.packedGroup 6 0x29ac8398d268607011c57081b30b8e2b8c1108adf01ae2ba4573805d11b62b948da89df13221af456341b381ae10bc0d9802115be035c41b8ae904422b9c4508af308462b944c486850b361ecc1818ae30a9646d44ef8a59139e130a181c1b3044222845798017158e2b7c010842315ca2b9c4c4859b008e2b84178855722120b9c18185108b370884573868515d2223454a877d008e2b8457594ab276e1c343fd81e914de255c74a87b914162b8c1ce8303192e25fc53c4423836608845748af3002e2b1c56f8a950efa008406b804715c22b9c17885591d161c2c1668aeb0ff63a5457183031b0e0fac44e41b381ae088445087ab1d663d9206bc22115d2228457680d715e601745728ae7131211cc0238ae105e249c43db822115d2228457680d715e601745728ae7131211cc0238ae105e22b7c21181b30baa361a211c42315cd11ce0238ae115ce17742e38adf084731dc6948ae283672bb40238ae129fe105420684130aae017438d886d223206ca06bcaed1142011c5708ae904422b9c45988ed14662b7c28d8ead0eea2b8c82f87a5152a31fc82f85c71166401c06b91ce8843176493880d519d230c49e290bc84430354579822101de17644509271028a2b1c1788169216e556a110cfb501dd082e1318f211ef62cba0b4c5d90ca6538c2ac8a3f02564824aa840ef808e2b82057d2ad0441011e02384210bce05a41ab8889015e166c10580ef194510862b580af0e32076c572842114ba459c1c78472884315ac023820b02d2166c0778423015e1c640ed8ae50e3a1c7c06a8af313aa28741a590cb20c2108454d4473815e1c7438f871910d205a4a62834b175a590450d44238ad602bc38c81db15ca011c06a8af30b361c6c836842323cd10865918b1f15ee29fc3f884208847178c534421585be1f94abe820124f502be10581690ad6166c02380d515e602bc9a78aed0846076c2608ae4815f05a41a588a10ad6166c02380d5042a1e2c9e3847315ca29040578ae288e70d2caf69562815f05a41a5878b05be22842b5804701aa02bc57986370bc61a5492889df117a35ac8cf42158b362bb42b581db15ca05a41a588a10416166c077929903c2432caf6804701aa02bc5798a9514f22b7c574902b09821734444928b08e622ec45c87d7077219fc575927b0b723a2c10a45e382d2316452c8c328b3705a495b804689db219c2de85bb0d5a48f2275c199016603f21f0c7270f9d05a602380d502d21e2c275879d07c22b941058af309822bb2275c1690f4a1e741f0820b008e15ac45081f108464a34274890482d3082c0b481f1155e011c60a80d50b9a49c45798145158e13a617384e19a36556a0b4c0471ff20f84572820b01aa2bcc0b496a711ce2bb483e84c195be2b8c7ef8ae882d30f849468aaf15ca18dc2a288a10ad6011c06a80af15e6130453c8ae30d2a366c0b489d0898315ac450835d12090f862b5804703b6193c3c58719158e0f8473b8ff909821ccc1fc8a95155e0b4c53c954f15c51306023856b03b61e2c1f0864f158e03545798c1501e50f862b5804703b603549df420b8ad6011c06a85e308a63c3404e408d83b24c04903806d24bd01f636b8ae30a1a374410f404993420922023c049008e01f41a8808d0416232471c420b808e01f4024808d04160d441f082e71d1a1e1a1f0c07d008e01241f082eb18ee0174572889115ce19042b584c109c2491c3c593b505be2b644b644e18a8a295c4d086148983435402443e1808e113403e420b85d60d4446293431fd21d7ca18408d808e01f41758c7706a201240468827262e1e1c16f82e72076233c73b84e915bd0236023804904164c5c66e8049008e236c046420b91a6012203ec047009201f41058369a84e3eea105c049008e4f8403e410d9f26110c94591590b81027e40e8bcf28d63e4c945408d80ba2e5caad407d808e012402e8ae5011a459c1c79135013e30d46d9807d23b2556c40e8efc813f2b9c3208049008e023402e8ae522ce0e3c1f09247069e25044f78e20811b2984505856b0092011c02e8ae515ce2284571878b011a113c79d85ed1d662bb2046c04915ce19045308a0b18ee017457288910a8a295c4d086010dae138452e89d50ae60f54260851f106e0da2023c20b021a21fc046809f00920174572856b008e0b7caf684eb22ce0e3c18c94c5242e037489044eb821a012446d809f18ee01745728ae714ba29844ea8a0b15da0da62768368808f082c086887f10f6012404f808d0ad617b42278c7700ba2b942a28ae70c820f8452e804713aa394a1f0c05d22ce491c1c782e7078a1c245f1410d8092027c046856b041617b402e88a107c20cec1a5834f0dd624141e286cb268d011e44885450c8215ac52e8a5713aa34bc4d085750ae62ba473686010c06011c26083d508021c340998fef134a25f44a482d505b229d455a91ad02190f8604f808d0ad6082c2f687a31109023610585e915be027c63b804900ba2b94573808d07c219047058df889d3012402e8ae515ce190446d91671f222bb2046c20b0bd2027c63b804900ba2b94448854515ce19042b588a1071e13a446d8aed1bf2281c502808d139e01b43018a1b02022f8c73b44e9841617a404f8c770092017457288910a8a2b9c320856b114259a45768df9140e28146978a1d011a13a4b53827b043e)) (q (ReplayFast.packedGroup 6 0x1c8440e85fe8dc30fbc3b080650671034e0f888a100de021c03e864f05ce4d4446880d31a361c6c43e878b1df60cd403283f307d2408a0f8c8a100de021c03e864f0baa07c406987a3023d07c64a381f123e601820f8c8a100de1754043822f00fa193c5798ced213e07c45748e8b24121c74a9b906128ee21fc454862b15c22b945768ae70a1715143428cd7156248d453d407d88e2372c23888a100de1b84285864f1b5601f4454927110f60b9c6c98d9b1a364d4438d8f1d00c9366e23888a100de1b842858dab0c9e01f4454927110f60d3c1738d9a9b2711c4450806f0dc2142c6d5864f00fa22a4938887b045e1b4c1a782e70bda364c6cdc3330e3656543994d9385ce039416581f315b12ff6316889719ae1fc47f08af68a170d3c3278ae505ce41fc0fd8f5f27a24a7c1dc80a315e642cc6c38b0888e303bc578407d95ca2bcc44b88a1045e021c037867724e2372c3d293511f821b1452094c717fa2b845378a0b14d2273c5358d2f13aa1b4c57288970c5a2bb430186010ae61b5c37b8101091e0fe42868cdb00fa11c42854bfd912e08bca638a69139e29ac69789d5114201bc59e8ab916722cec5868539163a28ec249844f2c92087c5fe82d52122109c7f74d87808e2bc42b58cec8acf1e5c2b34ced85ce021c11787190f1621b494185af03e24d446764061845e23540304d77883252bc9e18b229ad72abc1868ae0959331ac5644289874e096c14442799dc609e2281c7d30f9e140c57c4d6985be4ad26aecfa90f9e2e8c3e6836d196107b638d87cf1c9a1f340849470800b07b40d680051b4d3536103877b06b642046da43299ec21e844a9411d85ce3a2c5e787250e462ab4a9b9407067103c605b80f125163bc4a118dc681e302dc173905b0b821104a118ffd06723bc40788329023a4cd24cfc34905be27844cf93228e5f31ac39795389a971c7c38c8da318de0d247174d3fa48248e269cc5612c4934ce1708349078a267c5f190eb066524ce457838f126534ae4b58ba91dce34466ac95869a1322bc684825b1dc533de40688d71c35339e16b88fa99c3291c5228a591896200c45c42ff8fd2155209cc13905fd332e3a787530e1e10aa65bc2991a4d317e2ef827898af1c9c3e64c3986da1f3250cca19130130d60518ef0986719c48884c3184c64862617d17f0e6900960128e2c982b052c2b14bfb8302396a5fbc08f1a392fae0478de8927b2fac49e4bed90260f1a5f5c723262e10fc3b74be584024b5a5eec25b1dc12dd63f88a451896293450f96a916e90c0e1818d609747483420a873b03b20c548054b97811e346a5cac5c3197d2dd63f88cab084a347c9108752965b248c8ce83dc957f176c1a48c5e881f2a6c9a54279811e09e42074a9b8f4e3a02542c089001e0d6a53ac349194e54ec8b746ed90a21bb44294a6185ce2be40a4c149071928fe6f08b2c925305c45b4464d8ef61ffc3868cff234a3c8c0b88d2686db098412d864d00821294494836c8eb300cc3ac41a7a1c6248c0d344ef8bbe1eb42774a0785f635824bec9d512fa0bd46e44a0583be178c64f4a038d6a23c24fec2e705560abc416838502920ce24f8d19917da4c5a3dbc3c505ce20649a18bb103021eda4eec875148a22346568649174526e61769488936f4a2c2e0498393060e224d2d14f14ca0e2a114c67f1f824dd411449a3a27a0f1a4c1c8f304cd25fe19792ce92af1e3438c843b251602fca9b840720d20fda4a1c7d30f9e580c28192cc921f1c7c8f7414f805a170c0a7440f811e16242c6840f2c71241e0478f42920b293c50582cd210518465d98610900332d4166880091ff1de448348e7a8ea2492471d68d1741070e95588d30f9e0dfc2ab87cf0f9a57a40e19277081a018c2e047099e3e2dd231dc63b0e112326095858d0b12022404984150e3e2592248c88d140e29745358e9b0dae229424884c926f5231616f8bce913b177c88747bf913625f46c947b9ac962fb23dbd45124b20ce23d4d2811d9e01047dd96468c173a144098c8d0c16141498b477d98e20d0a384c89113da40622f4c5cb0bd11af638c8d3510162afa30ad1a1161117a621d87930bcf371449f928b2acd178e6d194668b9b20947dd459b8e3e21a44f781e3199639c2288c59100da2fda23bc79f0826175c29a8477091a077400e44778f3e104c2eb8535269611dc77644ef880a040c02044c3976a22bc7f18d148927124c31a86008847392c181c97325150b365278a0b148a312c78a424f83b617841a88564836725842c682cd0b1d035e11080d7031a06cc1278ae2859b136c33c814d17b9093e0238ae10aae4eec45080830bba0bc47b28351278a441456384ef05ce17743d4888305e222842098cf714aa4b049048c53229e336c949910c8367011c57088a10442063406b93bb01061ea42ee859521990636574804715c2088417888a115be06cc2e38c7715c610941818af3111a063457282cd158e441412789df14d2169445e8dbb1f0a028c1a783b90fd20ccc6a58a10859b0c0c1108ae7031a2b945798adf15d2011c57081b30b8e2b8c2128c7701ae108c6cb885f059a0b9c57587fb1a723a541a7877d1529108e5748d2f14d63c8c1668aea831b0c0c579888d0442011c57081b30b8e2b8c63b85e114f22b7c5748ae70a9646d44878d3321da277c697818d049e) (q (ReplayFast.packedGroup 6 0x419476083eb1fa24a3421e8ae11aea034c00989a900f6261c91a8d1913ae07343418687031e28d46ad82b717910fae8238c7e845b0354576834b004201bc7828ae907d60174572820b13122bc423884730aae08b21f5cadf15d203540378af3049e31fc18688ec849f018456390ad15c2076c57286850c5a335a116c8811901082e1a588d518fe221cb0e8d690b524eaa06ac22f15e203bc3ce8061158e171c2178c8100de0d2c882406f80de011c5708fb524e62bb406a820b15c903562ec80d515e60184563855922963d740a28aaf23b63af2105c20b15be176406a8af3045a2b8c2ab85d900de093c557818d0f161c6449f9116849f155c2ec82df19fa0d2c651886c845b018456380f31fbe41bc67e420b984210820e8cae318ee2bac5748aed15be152c81741c1836e320a040c1d1010105a62ee87a30911038e04b8c6b186d034e570862d15cd03062c6858f081219e2043cbb30f8e49f2041c25b070a0e244348bb32c0e2e6c1f68b7c80d71f345bf84a914aa00c2030c2e700c201ac2ac8d1b0182020c1a5806b00ce2bc417380610ab221b402e81690e32411c069808701ae5402069c71d0e3e55445d48d591195021e035805d00ce2bc4030816905ce15644368719010e0304041834b208e1c7438f9551128e2bcc07183b907820c9c7d080412d6e295c60785870c562294765838f0b35030604193c506a20d2c035806705ce01842ac886d0bba12140158e5f0e3e1c6432287a32aa2258424483c10835020e035806700c2017406085dd11123d7404140c1810e0b9c03580610ab221b4060871f0e323e6483b40c180c201ac173855910da100c043871f0e321c745d685652c82030444280d30b0636b2069c06b05ce01842ac886d0e3e1c74aa8808700ce01742c8865b0cbe4dd4abf88ed1d964a4c2cd40c18e3201740338af1080631dc4a3870b15e61dc43ce87cb298e08b453587d7143a3092043c06b00ce017403093c1069e1e944bb8889110a007c2ec88ed010e4dd41638f6a810f021c03093c1069e01ac3d28c8105ce038c5e18977003e03042ac886d2be207047278c0e81830cbc8e082831e71021e369834f00d60b9c030855910da038c7af923306662ea4aa883f12c1e093c8e0406b85ce01ac1e28087069e1b4c814833301822ea4875802b0296326a060c08721a20182043c06b00c2021c46a882e810f0184043808f018201ac1e280d505ce39c406981590b3a49ec4b690eb071a0a9c1028bcf1751034e1e282e712822f8c0a690eb06720a9c1028bcf04cd021e060806b01a60f1406a806105ce30cc738820b010e0fac2ce8be307ea05342b1459d82b20eda1f5c06b078a0b9c93d80ed12d9082e790872904c63032060c06b078a0b9c6d580c107d63ea41318ba728f625b410543eb80c20b9c5cb80c180d60f1406a806105ce03046a2859d0b5e54dc1f592048b5f023c2d7962523820faca1e45af9a560e322cec06b00c20b9c6a2808f1b560f1406a896d06660d444b081b31d86164443f83eb12be23345569342818301ac06983c505ce021c06083391f7e3cac92b814b07ea158a060c06b1b56034c1e2806105ce03b494f927b06a225842ce8ec301811676772818517a903b60de81491e55021e03580d5078a01841738ef10e4a080468592ab253e4e0c5d88a6112be06dc43e873480d701ac578806105ce03b46a280870e3216bc2ce8ce90bba1e8c86645af80d60b9c03080ed1a8a1c6403785af0baa41da2d7c06b15e2018417380ed1a8a1c64117808f1a3601bc5728af3112e3f0436240ed80d62bc4117806f15ca2bcc44b806105ce0034619871f17de323c2ab864f01da1bdc13192bd0b5e4e3a37bcaf1045e2bcc362d48b298d193e610878b1e49136639489b888a743a4a63422189aa299a035c45311420184173806b0e362c2c6a2864f03b24c2a035c8a10442114c030806b146623b4b5392c503e32bac45084d903e21b2a26cc8a115e62b948658a5f0d0a32845358a1d1b7a1b143eb8d7680d72284110845300c213640358ae689b31e742098ce90bba4f1424490a10a622a02035caf315ca1a143ce845300c2136419f834f190201aa26cc0610f3a114c26c85c719fa1b2e0c68aae89b32bcc572868500c21e744bb8453112e0b9c365834b236e023c90b80a31cfa470418c920d082a164426c86f7117222f43f483b910a6319414f8ba88def29ac697919715c51b2e2298af315ca1a14035c18d15ca225c55d806b18562a72229c06105ce30843c587191e22346caad90b90e65088603085d91142088422986cb216e5232365c0610bb249c4173834b19fa328c365934b184e07645d183168d970b9c01789928c9f018417390531a8a250c53945af8ec220ca29cc78b1ff223b47f441f1a1b62bc2069c3c5224e1b2a030c06108e101f60b18d2680c301f43278ae5114208bc03781f101a627f42d78b0d14f6018459c8af3013a14e22d7c1f101a627f411788a100de10f44a3864f05ce1bdc9a88ab11612193c450806f1fa608bc03e8af319da16bc45c8b0f15ea3a8c53546f783e2034c4fe822f114201bc21e8947010e01f43278ae50c5a29ec0308af31f8222e404e86f694f7034c0f888a100de193c1738a7b1b0e2ac646a83c5119a2ac45fd9342956323544af4a7b8c9e48aa4fec22f15d91d861e089fc8bff) (ReplayFast.packedGroup 6 0x1cc02a854d013a0fc4579409d9af618b444f851929b5020602c806f00c22b1c03381db15ca227c03982d30096106c0408af31f822b84a6d862d1ca22b8a040c05900ce01cc570804715e223540308ac703b629040378ae5083618b444f82d315d2234453c8aeb0e1a307a033c05915c2016403780670096011c578809d018202043cc8a91138607ec3cc83510e3242248ee80e501662e92060c04715e22354226409d80ce016403785ed138601bc2f6804715e23964040406780b20274572805d15c2011c57880672062020204ec05900de034c02c8ae1207601640778af1013a235457980590bee29040308ac7113e1e5c03982d30096015453c80f3024e307c3859282813b40ec02c879700e6486c5718061158e0b4c02a928d0836012c0778af10bee290444f854d14f22a547d380f3126a27644c389d115e60e440e589a10bfe180c3008d9115d501ce02a8aae80b30154557804b15da01649e0807301825a9a039c09d00b202349e0806100e603542398ae481ab01845638af31132012c20d868506162b7a060c41b00de0184563805d15ca23545788c770c6200cc917408da782048c00f808c813b01649e08ec5003e2ba4046c34f00961e64152405980b2023404e90028177041405d409d80aa01bc0308ac7155e035c2108af0811b016402a801d010205a40c6405980b202060308ac700de0154882405998421e2c788808111aa0164390881d179e1d9c0578e268103220c38c83b080b3489c025c0dd00b2012c46d87912776417caf3848480970184563805500de441402c87910095016611780dd00b201ce02a8af127821b2a02cc06f00b20154217405981ba4eec46d80730b8e487402c407381ba4eec75987ab01aa01660c6805580b20d5c02a822f12d22bc403980ee80ab01641ab89a700aa106c03981db15ca02043168ae08103015403981db15ca0164576806f01024b4469d84bf008e2bc446a84c115e50206039808d01022bc40238978810301543d2877100e6076c572808d087a016457683570186106c0378061158e020457e8af515fe470c38682df1712267c38984bd0a9a39fc213809d15e6235467593b511560ee490b838f01461efc84c82d905b6277c7f79458813b57d40518bfc810301cc576805503b62b9402c841b15d22b841278d7b15e64ec4571407380b20d5c037844914a2178404a8233004208dc3a4821501020c7c04793d924da030202cc073013a016411781bf08e1027602c811f00de01cc62a833f0bd901ce02c811f003e429202cc0731f2e047c03982f11d8e0154046811f02ea01cc06a8af300de01844a38c771f0a29ac50e8aeb0f3a2ba43fd82e5037632ec0f28c1924f6060c0718059238243ec50d8bb126ba45b425b862480e705d45788047011a01bc4bc81d111da0274105806f02ea0744476805500c22bc4023808d023e25e41a582df03e258747c080728417015457441d180ba2b9420d811f00aa0234037822d03a105d6186808d045e10f4033811f00aa01bc1108ccf0bda082c0ba4221845e23540ba411f8f46047c1a5961d19d211c41178272823f1e8c1aa84d107be077c6db847081bb08bc238408d86360b7c1a580550442023438d95ed262635a406e8471023e346c99480648637015411081db00c21e8c6b242219b320882185c7f11d1e29ac7518ae28443088416f8fcf1a350886110830b1f2e2bc402e8ae500aa2ba4571806f18ee2b7c20d86311a522bb2185c30b04430274037822111da0c6c6d880d486370884185caf100de31dc02a8af305e2106c574886515ca18c45718adf236a34bc24842e588362b9402a8ae914d634bc57191b515bd08861a5806f06160b94444805d00c21c6c0ec87312cea023c110858885cb21ec38d81d903c21ccc1728a5286170c6c1858db28a7315c45d3430b812e0174030916d06160ed47c48281165e003a046cf13011a11c446a806f00ba234225fcb0f1fa63862046cf1308e23c4c5708061158e106c02a8af32c8a3c4c38d856d045e35d444c8ae50d0a3a3c53489cf14d627541ab862d011a18042478fdb133d085604a8c630e92407c0478c4880ab01543c582df236e4b5a0bacaf308362b94342806122c629bc5058ae10c5a401205dc6330c5e181204ec5c7199d0156571858308e216542c1806f00aa08bc3c5871919fa05d42f64055889a235411782df013a2f3c57984bf06ae0184563805515ca227c21e91e71fc229ac0518d2f183225b466c8f410402080c87d83cf004210647758c5b02f221ec07a8ed52959027646a8af30b0612fc1ab822f00c22b1c02a8ae5113e219c4cc8021013a10f48f38fe114d6028c6978c1912da3d0410190fb079e106462d887b25f102764cc84bf19e101562ca806100ba02ec1a58055097e0b7c29c8067266e161c3908c2d159e0854010887b18b60b0202ac05d0696015443c858680ab160c05d834b0b2a01bc02a809d11da58322c3c8c500cd160e0308a150b2a0b7c82c8bf68acb0da49f044858f222ffa239c61d00cd10be030956888432354882441b80de2b9a204c8d511a1063602e8ae500de2b9c54a8ae915be2abc571818d236a2bc44f1822f11aa356c57690031f2a29e2201c06f07d62b9a1f8c8d500de018481e43eb80ba2b9457480d5219601bc0308ac715da2a5456f8aaf0a360b4c0c68af111aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c02e8ae501ae0d6c63e8f3f114a321c52b8049162906ce429873d09ae05f429b84630b7906ae18786dc82fb135c7d9853682eb138c17383c5067205d40b482af1ab22f520bac2e7078a0e3419c805d0e3e06d40918181185d05a610288130aaa2f54282945100810526023814b09c604041c782e7078a0ccc19c805d01ae363c0fd834724720d340f982230e7a0edc1fc814902d2023c54d85f3036505a602e8ae511663cfc6ef88a514ba295c4ea89a10ae63f4c30141499f764a2c2dd8bd50b82119440c8d0080a70f14173805d00a605241c24053808e014c1e282e700ba05a401f82ab054e0a7c5ea929f02ea0e1c0be917d1ab254dc2b085b30b6e02dc38e8f7b06b612e43d083f7080e56b20bec04705ce01741e2805302d20aac70d82a702ea0e1c1c7929f06762f5433f825301462bc445980d711e21b9437486af02fa4fec1a68db92a2e474c2a48ddf10ea291c5228a591a5a22942d0861482fb011c19d805d02fa31bc095818daa2e060e06b8875148e296412388a482fb011c19d803b0146017457280d726520d6c483951710ea291c5228a591a5a22947e4861482eb017417383c500a605a41558bd52c4a1c740ba92431ab105d6029805d21d60534b12810105ce0f140b482a7253e0cec1558e1b17aa19fc5788ae51166035c27186e90d5e04ac6ef80ed10ea291c4e782470c0505a65d48267005643aa029c3c505ce01740b4825d00a505a6a3d812282a72f8ca9d82e280a7091402984e3244d014e023815317aa257c02980bf0082206447840ed808e4392029caf102a62f54173805d078a03b494f833b034a028c06b805310ea291c5228a59144a34b40ba8b211c7a05a20bac7e9014601745728fc9232e2cec0b485fb0f8a1c343eb8b39102628320b4c0a300ba22943eb838f141a2f8c40c817d0081014e023805d15ca2d445928fbd16662cfc2a58fc913be34bc4e786030c021f7c3dd89e51d36014c4df4153808e0b9c02e83c501da4a7c19d80a30cfe3eec577805d15ca21d45228d2d1f922b8a091c385182a0e3208fc227045503f6173800d0792158471a82c107d21cec0ef8efb253e0c3c5e840ef98721f3a072c0852d6d035e06b8ae511222bc2071c047119a280c46940dd808e4714501946a81af0174578888d15e5035600d87ad069a017429a85e50d6a13ac38386ff091a054c26d84ef0cf501be023877115de1dec54a810300360ee42f285d30bbe01040378ac7078a2bcc2958ae718ee2b8c570877101ae10643a2848711820fe453589d501aa585a06bcaf31a62383c572836f05dd03563b884190e8a121c46083f9082229ac5da89d5115e18ac6ec406f808e0d345028aaf0ee2040c2f28ae70bbe2b84577835d079e018403790e115e103062e98ae30bbe2b842a185e515ce31dc3b8834d00e62ba45028aaf007a03041dc931707862bcc56388991c1e1d143a18cd081830d3404ec09d080e389204ed00f0e65023600d80730846040c04680c103e6027410480fd201e00f40ca92230a621ae204ec0b30139030600d823f066e4b7c0e9809d80823c04637408d8206006c62d8041041214ac960832f09160f9411f81d318dd02062ef848880e707ec09380678e324322030c77115ce3f1419d805d15ca2fe4574877915be108c00d8ae318ee152c0338773148e29145768d2d00de46cc57889890e86224403082f313c9019e19d8fc517f22ba43bc8adf00ba1dc45738b6515da01bc578898900cd01be02e88d7113a36fc6e0933302b221a438f867515b2495476f406780ba2b943b88ae71f8a0cec5b2877915da2b7c211801b02062b8c63b8061071e39dc1e28be305ce40a4191818106661b1c97084fb1c4631ba030c54b0ef22b7c448833b114a383452e818b1a5e46cc8cb8743014625f407e85df15c101665578055973a29e2025c3a51441011e02a806f00c22b1c02c80730ba23c3488280670ad6012c0ed804715e201541f8407380ce106c2b5804b03b62b943168061158e227c02c805500de02045748b8900e6142c1f58af28103016403380471b962bc2025c05905d641fc0338567008e2bc4025878b03722b94576804b00c215ac81a843d00aa2abc20d862d0a8a0154946856b0096018456382d314f23e9c56f8a950f0601ec4c3923513ae146c42081cd0d061a1c51a8d5b10860e4c15b406795c20164040856500ce2ba2040c06715d201bc02c85c7009626b402c804b05d6023400e86e71486020421e878b0e32499c97c841908362bcc57286850096018456f87831fea3cf453691628103155c2e38721179e445c22081ab065a16f2039c04b15d9019e0338ae11b620162033c05500de0184563910500ce113c39f805900aa100a033c73f00ce012c02c85c700aa01bc0308ac724e2175400e853b08064412033c059009601540308af50ba23c34ad980670f46265a033c05500961bac4bc4059809601bc0308ac700b201cc169806703b629040408aed013a2c247e980c11dba2bd2060cb0f00c22b1c0ed8ae5113e106c03784250eea34a49738c751c922c442048af2813b019c574804715e2016403381db15ca106c316804b15da0184563889f00de027406080d52d4e23545798fc119ad03560308ac7008e2bc402a806f07e24412060d5e3010102760238af100b2019c0ed8ae50836012c5768061158e) (ReplayFast.packedGroup 6 0x2b92030c34114f202cc01e833b010a017457280ed00c2235c98b94310a962bac42b833303ca226c38687e905a237da042c34114f2165463b815d1f8a0cec579805115be0bac2ef808515c101463bc80cf084a2914696914900a220144038522810b02cc2ca8c770ad6150c0428a6b1a5e32d46cb887115be030417540858f422b9c2ca8d4315d61c6c68a8e9903a602148d58f610816104426987e92cfe55ec8f38ae4810b1e8468a81d31d321c6c05986b9032a0214b3f8227284a2ed477c4085880e021479642eb8f5a02343d68103003613ac29a8f7311ca44cc02042e583f6049c5c0828323023bca15bc0b712e64a2c6b0909705f607dc3d7827d05520ac44348a1107da1f5206ac7ad0206237c06a42a58a0e4b34a0088348547170427c846b088d09f605b834d0669091e38e871f2a6d065e3b9874e82fb536caab88c082d3226445e4149816e1eba072c0d716b2070c7088b4a8197065c0658149158d032e06596a31022157c1ae819702d2462c1238e990e3605f4b3f872d1f662e62058c0b101c9065eb5188110d761adcb1f805d0d4a09f443487270e4203aca9b81cb17722144151833882fb5a8c4088a17032e00ac06586b70d761a942af963f0f9e4624b1b94f9053e429c2c680eb02fa214a13ec0cb2d4620443e794f901d60a7c428805d0d4a072a023c0471a9909ce0238a8484a7011c8b0424f808e45ca123c0471bf503ae02380ea848b011ca8b4237808e55da119c047293108be02393de845b011c9d0422b808e4312113c0470bd50886023835a842b011c474420b808e2a9a0f8c047167d076e02388ee83a3011c2f741cd808e2d5a0e5c04711d5070e0238b5c837f011c47841bb808e2c0a0dcc0470be506ce0238b248357011c2f841a1808e17d20c6c0471629060e0238ac082ef011c5454175808e1ec20b5c047169105a62998bb682931aec35b96a3102258fc683816a8197011cb5181690292032c075817527ba118c74c4175808e03ac408871b224905ae92d861082930524220855f1705052635b81492d4649dcb354169ad4605a439385ac82d316dcb5188110d6e1aec0b5963f02d105ae02396a310221adc0cb8721029203ac0b592650fa200c414f8f0282d7011cb5181970e4203ac40886a500b612ac306803120420b0c475885082d34f649af87bc82931c8491e41358c02181c0b59302815f02bc3b3412394b201745728e7718822b444c88ab882033eec945918311a503b66e088d7115203b467b880d00ba05641d7828505021ee43e787271b0a1f42076c8d719ee203469188ab1152278446684d52675036e4c68ae280b72fcc02d83c5008e016c06d8b2b101a3ea438d87cd06da03b40808e990e761e7c3d08021070632c4187920d07460c5426a8d7d1aba17aa080c05b101a1c6c3e6805d23c614045ea40db808e203402d8fa90e364c7407680db1c9a023c2f9806b1ef1036e406871b0f9a016c67b8b2b1f520db4130805d0ce6036c46983c906ea0dfc02081a11a3612bc252805f02b628fa06dc05b19ee017463a88b301da377c06b80530e3620343e6848f15ca19fc280860123c627b4a658e9880b71c6c40687cd1656017402d879f0e6a2b3474c405b8e3620343e68b2b0212036c3b8880d0e361f34076805b0212014c2478b2b28e2235c63b80d700ba2b944388a47148a273c69681010c02152c571410180ba2b9471e854b2c5618c459c8d9715f503b640680ed11a60f1440680ed11a6580438d87cd1656476439a873b210e1e7c0e1956481db203438d89ff11ae014c3e68b2b00ba2b943d9867f0d863eec360872d1e8e478c076879f1d3103b624788370212214c3b887a110e2291c52789cf141603b41788a3681db120406b80ed190e1814573827b026a1b5c56f85151eb103b63188c751f6e2ae202dc5550f1202ba029c04715dd012602982e7078a0ce40248f2b12820a9c133802f005609f491382e7078a0ce40b492390d72219c38e8ccd008220645ea84fb10a5012617383c500a60ce402481bd054e0df45d440498092014c02d80ed05ce0f1419c875f0406038a076c04700a6012417383c500b648e41c6814b071e0ccc19d833915e201741fa87b10246002c1028069007e0abc9b38bd511e21b94885818280b7012417383c5071a052c1c7805306660cec19c81e515e2017406b805b1b1e07ec1a381f307ea0edc071800b00821fa4284850700d217040768a9b008e439443a8a4d143e4fe40808b4f168e23fc59141018fae1dfc65d8b4481db01740768875148e296445285b102ed016e023804905ce0f141c6814b071e014c199833b06722bc402e8101029205d41fa812300164b349b381ab00b62f5436386e50dd21cd4883818c8307060c076417585ce0f1402983331de21c640d5873482930f14173805d007a00fc0918205104e1c6469b8bd482030b9c1e2838d067201740a48123020200fc41f820482930b9c1fa80e717c1040602382e7078a0ce496693671cae2f52024c2e7078a0e34029833915e201740a48175009205a47dd800d1de206d4091917f0e7a00f42be85c10b7611942234049808e1ea457880530292052c2718101071e0b9c1e283330672017401f803b1f7e0abc150820300164a2c5ea805b097619fc0d581b30ee21e7c42495fd088e16f40248349241a17d41d084dc8093)) (q (ReplayFast.packedGroup 6 0x291462590ef23362bac9d78ae480fb0cec7e28011155e0d0453c8bf915e601bc57181fb00fa2bac1778d0305e62bb402b8a45189646f474888b915ca0ee433f8ef31efe0cdc434886b142214843c7906880fb0cec1a08a7900de113c5fc81fb041a2bb402b8a47148a34b403e8ac705ce3dfc97193d103520104774912b087e300c637407d95c607ec1ae803315e21f9477983371422028c7e3919f23aa2b9420c8657238e4922011c1fb00360cb2008cfc506762abc1a08ae714f20044574802315da018456f8057148a312c696806f18ee01f45fc8af280fb01bc57181fb25422bac03e80a301663f1c92e85a480fb07ec9e8833705ce0ee40b48ac680df02dc4b9928b0615018600d879b05c9008e7e28aaf00222ba40fd834114f208343ca8bd3211a204c89e8ae318ee2bcc17792df00c209045784011955e01bc56f87790e7e0d0453c8fc510e2291c52289cf18960044011807d02c62b8c05b8973251631f40b285c110d20b9c56380eb215a123c0be805d01963e14579417d95ca35d4069860082c7008c573806f15be1de44388a451a5a293450f91b5229a058c572880507b10596557834114f22b9c7e2936d04fa0ee418d416380462abc573806f15be1de44388a451a5a312c5268a1f0682109477791b51b2e2b9442d885f0a9e017414d8af3211e38ea0a3d36d136a09f203ec02300222abc0378adf0ef221c45228c4b148e1cfc1a08a791f8a0cec93b807d0a0a112c91e80eb05ce4b8c191936c81d72b1c856803315e203ac57988d7142503ae7c28e73117101f60118011155e2b9c0378adf0ef221c45228c4b068229e47e2833b01d62bc44f88af31e462bac03e8ac7215a05a47a488b9077201443f48ae30f9a21a47fe407d95ce1de44388a4518963c8c5758a4f141634b41ae8eab028e1b5c36c850f00fa2b94ac88bb719660a2203ec7791d0631e4403807c828f2b9c315959115ca46d480b80d281d7008c0088aaf15ce01bc56f877910e229146258a470682228401980d7158e03ac57988011e4618ac4c48aeb21d25642075c05b0091008e557806f15be1de44388a4d143e291c52c8c590e7e0d0453c8fc5067619fc63b905d016e25cc9458ae10b82106493b813d0046035c5788c8722ae0be41738575066a217c757402380de1cfc33f8aaf18ee0d0453c80b71f8a25cc94585c124ee10640088ae715be1de44388a4d143e27c45798dbd0d0a2bac57280eb0c52187c5db8661058e4054429880f0a0e048491e8faa80232abc573806f15be1de44388a4f1416293450f8d5b148e1cfc1a08a791f8a081c576851b011a02dc4b9928b002219fc82e85c115c2106493b898108b2117c1ff8015122624544f4895b027a1b7c0b28191004631ec3f3413d8c56034c04ec61f15c90046557834114f201bc56f8aed011a02dc573851b0ef221c45278a0b149a356c39f8fc5067634346fc818b0c56027420c927708be00446f780f50b9216ac79780d301831894572409d955e01bc56f8ae715da1de44388a4f141634347e282070682293451a8d5b1bf204f404e8163011a2914625873f14f231f418d80d304fa2b94173805d0181027628d819112b2256c48a8015269a118471b8d210fea238a046cae70ef221c45278a0b148a34b45268a1f15c631dc777914d228634343fa87f302c238da037cfc50f4e3f14557834114f2108c11f81e503ee07cc03780a301660104637843118ee2b8c00d8ae714922bb45b28a4d148a287c6968195232e428a037c23f03ca2abc7e2834114f2108c63b8ae300362b9c19d808d007a08242ef8ae100de2bb45b28a4d143e0654579805d15ca034c4fa406f811a2abc7e2823f03e614ac1a08a7908462b8c00d833b007a08242ef8ae10a8631dc0378a47148a05f462c8d2d215a087c563841905ce121c1fc8dd90aee18ac069806d15ca03d45dd819f028e05445ed406f80360824438806f013905f619d803d0412177c5708543148e291462c8d2d043e106424383f91bb215dc31580d300da0bd457280f512aa067c0a3870d177a2baa046c23f1f8a07dc02081e5155e0d0453c842318ee1cfc19d808d15da1dcc5b28a4d148a287c625836315d605f40ca8af300ba0ccc1738d64832b2bb43b9873f205606520bec3b9262e0f0c060c17d15e502367e28aaf068229e42118ae306760184578808d148e00cc14183c3158d023643880c101190a0e578833b00663294563424187720f0c141423f955e3f141a08a79084631dc571833b0482040c1658337077208fc98b804115e601841e180d715e20a0e3ac8ac6847f0cec7e28aaf068229e416583370482006c141823f084631dc571803d0a5608242ef806f03a621c45708543148e291462c8d2d0b3e106424383f9080e10446ec8577142200c4069806d0f7a2b92165c2410206006c11f80b3008214ac00d81d318de10c4711424180360a0c120842318ee2b8c57682cb23022d9401f87af148a028c69690990b4a2b8420c85df2d390cb63cd82e506c23972191c1870a0a010218dcfc503ee0cec05b897325160c2c57485c11f765a8c0678af321ee2b92185c1fb27a20cdc4348a1108825074a0a85c085e744f45e941958eba3842076c62915c901867e2833b068229e4059806115d207ec106879519aa4f44a188337083221ac57983b902fe061c042cd311b02) (ReplayFast.packedGroup 6 0x1ff461f4149913a11dc1084119a51613d4a838f20820739048b340fb8e661cec3d389ee81ab222c39940cb83ca065a054ccd31345019e3c982df00cd01be3928201219100562648842800f4a7415687c880032abc008806f1f8a0d045748a79000e00540008ae3056e0c0c05b82f515d619fc357845902060e0444d870d15e62b7c1dc87fb0ef23a5c461400180223f140378ae9155e0d0453c8007002a0cec2ca800115be1eb400d89210bca14d424692230a0e10c47ce82eb2b7e0fe406a8af3019602a407d83b72696474207dcae1117e2a8a054c5e5003602a424640cb94f214d42f2801b0f5a123434a80a9ab1e02160cd844d0e0100060088fc500de2ba4557834114f2001c00a822b000101f622588a880031de441b86cf10e229345228d5b143e312c696807d15e6000442d885f19fe0a6c596869f211e3bba000c7791b2e390c879816f00022164596880723fa1d4a000c751053623f40008e3a80fb426c02d854b09c6046200ac41900fa2484a588ae2800f2abc1a08a7900de2ba47e28011000e2b7c00a8419084a01f45714015800e2b7c0378ae915da1dcc557834114f208ac7e280110676005401f808515c6052415b83b9262e2bac6fa8af2810b0cec55780111f8a08ac1a0806f15d2001c56f801505162bb43b980cb10e229345228a1f1a5a02141af8e430cfe05bc7308b7515e50056576877314f20bd4571923710e22bac5238a4d148a356c50f8c4b1a5a02141af8e4301f6010400a869d1846428a00ac16f131e29e40548911002a117c41d8d1f0ea6216438881e511fa50e414c88bb15e503ee051816f131e137c0548911002a117c22e83f91076347c3a988590e22079447e8337053222ec5798823253e57a2054c0a31276248c05487f505360b5c026875310b207941498299066e0dcc45d8ac7078a2bca042c85f0a961d3484d87f115e5001e557834114f23f1403780110676001c04280fb15c60bd617d830281f7179400d84eb00822ba4576877301f60fe417a841315c2378c6a791cc85eb16545748aed0ee6216c42f886308260afa07dc5290f4e1232003c011155e0d0453c85e51f8a106424a8413000d03ae85692a8800f01bc5748fc500222abc1a08a79083201f457184270bca006c576877315c221c42a18a47149a316451a80070e8e1c443d3849509160fe42868573239a5a342678074800f2bb40088aaf068229e42f2833b1f8a006c003806f15d21dcc20c807d15c62b842a180eb057e035c8568ac720360bbc17a83f9239a01b407d8c6f05db074c17642f58bca1252003c06f15d21dcc7e28011155e0d0453c841900fa21c45238c5915c62b842a18427089e0b5c16a82f5000e15d48e689ab09961002075c0111f8a2abc1a08a790bca106407542bf95c62b842a1907481fb1c6c07e4137826e0afa035c72700d504d643181348a171e2435e40c58d160312074c50101d103be7d480ee86b7235c305432b91360d6a193c327065513ee1a48e0886471c7419144ef8bee19e2268c5f70cf513162fb8674801317dc00444c18bee158a005c5f7001512fe2fb8672897717dc2b444b58bee12d2094c5f7025112e63138ae48967188c57244b1acae2b92257d55115c912b6b438ae4895712b457244a78cb62b92251c65f15c9124e3318ae48913186c5724115822a2b9208dc11b15c904860908ae4890f185c57244858c262b92241c65d15c912062538ae488e7198457244718d762b92235c6ab15c911863538ae488b31a94572444d8cb22b92225c65715c9112632a8ae4887b194c572442f89622b92214c6b715c910862518ae4883712cc572440989562b92202cbbb15c9100e2af8ae487ff156457243f79142035c7a643f19142035c45243ed912e404a01ac637006904ee448813a80d7156c035413590ba04d2063d215018d0fae0068a0886bf113c1af43df8e4a47d2074c5e501d10f6623a8f848793235c3dc43b78bbe10121d8c2e717a10e8615886c8870b156c72f409981322c4a1c1cc5d0a7d02f605e81c286ff0f945fa40b1a51602c2064c5d701910dbe3d086b880bb0174699436d898a147a1adc54509250cae195897e813f0da404f4357984212221aac79f10550446508811086a30d2474f434f869227e20b5ccc302d50d2e3928cf4865b225c7f04323a7b2352a176c2ed1399057e38d815e86370b9c57c430b92e63cca17cc5df1a8d0bce3c6848285cb1c7c60842cb902a3e92144c78d15ad0a0e2ad8f2682071eb4081427d8e3e1cda120c771141d08fe2ab896e843f0d4c50241a98cde08620cfc2ed1865065646c852683231c7c539418b8d1a07c20c3cb63030505f61f2935482cb05e4a0441639f8a082a075c407092902167e28aaf068229e40088aed010a0adc0378ae906762b8c0fb8aed0ee6252c5708de30146580419b4085810a1064065c06f15d21dcc50c8aea810b01bc5748aeb0ee628647e28011155e0d0453c807d15c601bc5748aeb0e1a07dc145833b16ca29140428af300ba2b9494f854b0c1d021662584290e1a3c8c8d2869f0b2e5774693407d92e64a2c84b406f955e0d0453c80111f8a0cec011806f15bd008e00d85e509d6008a037c33b1f8a2abc1a08a7917f22bcc0378ae303f601f405992df030e05fc9e883b9078621ac50880cb15da08343ca8cd508320212065c3b900ae))) (q (q (ReplayFast.packedGroup 6 0xfbc22344e383220b9411044df8e321e2470344d58892113401844cf82b21e2484391ab1a81132ea8284b2897f4dac2574495889633e2245c115018110061fc8e3e84e728441398a3c857b155c39d8e8b03ba3b8c45786cd0b21053620889e08267151444d8601049212642008133057902c6a2e840d27b2155c2e4945d244a136c27795cb029a07640584485a36e0d42073c10d01cd11de178809a86b7421c0ec835a88df0b841d28cf902fe46ac0a684c488bb100c745443181da12cc26a8bde84bf2ecc02089f311e6097a214c9eb08e2381a1f0d2d71a3a37142da8ef0879b10645bb43cb880a02721e4c1fb22e90eee0ad84b283f31e3c38c881703f20b143b6885302fa1cca1dbc7a11acd0e263d084b301da124c23983e7096e57cc27b80308377100c1738e8b241206ec8868cdb02b656dc076843724ed0e0645488ab08e62ed21afd0870f120c840db89f30062044c1c443138f420c4a1adc4051bd10cbe31585728627077c636872f0e79068e24981a285d712bcb5b404b80960e9418c83172a7605fa102c08f0afe00340da81d304420baa0cfd09b078a0814436808f0afe067c0da81b7115e0ce41c683a901661302102c7190e3a1c7c637833306720d3410282af1a210ae638c882f03b61e247888e8a84ef1c643c68a7084bf12bc1c6425988063472127c34901a108be3ed846e8413235c4f887b71c3507c61d5800e83a31a1424841cd9bd20eea0ddc4af090a2f9a0d1c473006105fe961910d038105ee01d81c10c8d056e238842900810406100928b04060cbc76d824e81ff0274b1084b8807f0f2c9fd803b007e0b7c84d88252c7e3d1c43687272a6e418419c82a724321f4425a802d09aa04a445783112d6d00267dd82df21363b0400485571f12444c15c95372d6e1d8c2e0817f262e0f1446384ff025200ac891400999e63b0416f909b01fe208c5d388c723520b0405f8333068e44bc1028a75001a1ca40de87d3096a00b40d180090a7103fe6798fbb05be234c5ea931701fe219c95e928b0f9a476412c84a50062572c81040ff91a64c5c5ea82df222621b439395370b8216ec21b84ff034228ac8918351295a3d9a05ec621154a1e14580409b955e02f404d9317079603fc0808aec821b4c5c41383690219040604d9317104e2f4c0ad8aaf04be02f404d8053262e209ca1a83cb078a11d41e68de90e324e5c2a0810115c618844388a4f141629146968a47139e35ac84d8ae71baa1a048d9862d0a1a180420c848f2091056e05e809b00a64c5c413943507960f344548cdd0c5619fc9cb862110e2293c50595af15cd03fe1ad88d70792348c16440b991b23a9204dcaaf05be039ca0580bd213637a435485411f9e12ec0ad88d70172267c1a482c129c20ccc8aa93e718de2b64469939707e62efc3b8867f0a7a0084113829701fe18ac036809b10e2291c5278c59141615d4aed409b839a06cc0c681f10376026c6eb40b9817a2abc16f80e71bd23f3c84d84bb0a8202e428b841107f20fa481089e100be18ac18c833b00a621d45238c590ae635aa05cc0bd155e056c46b82df0d5237a47e7909b0172234c33f91d306660cec56f805310ea293c5058ae715da034c6fc40b9955e02f46f4871905be039c84d8fcf097605ec0ad88d70a821aa4a058829104e01043af833106720cec05180b9177e072418788af0c56014c43a8a45149e34b45058d6b18d2074403c820916022bdc57d86812b5d082654a8a4f141629344848c1b1f620a3413b8aed15ce31dc7b841d19506465c53f417b9f9e0b7c39983e91b0601944578ca90665056e38c8de905be039c4e588cf119a1ccc3af9628817b097c55782df02b605ec6468ea5119e2334a0580e7104e4d0c6f4871917620b04b148ef1003a07943af8765011e1cd40e881c92d3a02f20bdd4ed262e0f344138cdf19ba14142d18dc71bd2288c38c9397011e3fcc0bd8021044e0c94197820882b7097c0248aaf02b6231c38c810106260d241e688c707964c5c16f909b1bd2288c7a29397097624f4197822f00be0fcc21f8bbf209215540f086cd037e14945af4313918e1c641e683cb262e4e5c0bd84f9244e288c3c4958d1d0d0bae1748065066905ee6f482df0ede1d9c0f281fb064a15543ad91a3039202f2080c3cb262e110c7c981010edd056e55782df01ce1c640ad40e786d220fc469932701ce01020adcaaf04be426c175820304020d7c40988df11a6421c16f87890ece34dc9708041066606040bd8313061e21b404783ef097e11140ad93f71aa10d7e175820306be1ad40df435f85d608046f481e52816234c413875f0eca4b34399873505820fa40e4801d017201a40c481bf0df61bf424580bdaab602f454642eb95e22fb4aad425f955e0b7c390881d0f9e0bac97e83cb228e097c3708bce85d72074390805b05d608e470d83c501de329c0df42398e4220743e786db00b60b7c84d8e15037e21b404f83f306be4c5c11c84b50bfa58a21afc721103a1f3c36d82df0a024ff425294d926724084529802b26e50bae390881d0f9e1b6c02d82df05d6515435a80dd00822f5427f94d9267247643b78281064a0c5a175c81d11b2533213cc42b135e26cc47b81eb1205095684d90090352171498b827911a63eecb32825507c212d2156c51b1a1a17e436f429391ae284c4f8416f8e1a) (ReplayFast.packedGroup 6 0x2dc1f28041142202240fe90f105523e8c122947703ae071a02cc0551f9a199c2e185570b1247ac186914f264a3e8c0958415095628443808d1b0cfe0bec356805901be111c53b805301d22bcc000847512b903a63b88d670179037e38c8203059e088419a83310b6e16b202cc3c11b5d0156333830d00aa175c19e805910ce023c209859302e6037c17c8e69006215fc29781b5171e43c4074942081bf01542eb86670826164c02c808f061a35bc94d4061869a018202ccfa300ab014c186805510ce21ac1ff808f2702016406f8af3020e29ac65a80ff069a07cc0e983350662071c05990fb05520102083c1070b0a1a541ab87e91d1e1f348958dc681bf01642ed80552702023c333830d040a3f1405e80ff148a312c06f8ac504363c4411b88af1d5616042698bb4843715fc3988580840b023c0e9857e81ff02f4a5340df87fe1a5444b85db011e003443584532336479c788875b07721fa4a2d8ef1066218649f7850501be1c0202cc05507fe0164435830d04090156333805501fe176c14190bb11921624508808901261cc43958415045a32fc0e3825121e20f3c0cc93da81ff015407f805995e60c3402c8a451896199c08383570b0a22bc38d87e90f9a1f3c8958281216a47542fd8e8f116e129207fc21b0e36199c02a8ff101fe106c88b421b80aa0c3410d80011af221d210dc667061a1c6488b840d1cd216442fb914f0bea22b202ac66700aa176c4ed40558bde199c18685c700aa22bc1d38bb50752105465f821b0b2101562f88a6b143a32d402a95ba8be308dcb0985848bdf1c647454585a3ce2b8a07fc0ff013a1ba42c6421b905e199c37d86f90dd2086a252c5f1068217ba10dc8af07522ed48a78585043620b4b4884a5008217f61e181888bdf17bc8cd8897197a2c7a2fdcac51e2e2ad22e3c6670b8e22ba2fcc89f04d517de1ff8155029617742c845f587fe12cc2ee94368b8f199c5da85c7137917ce95783d8846b08d45ad45f194fe466c54745ef96b6466c59145ed896a1f522f5d4d91e6d17868f388b90d0a2c722eec4b9139212ca2ecc5d315cd1756a108ef08ba71a141ec44d7a0da3a0c57344ab89ae0e0a1abcaeb15c646f4576409f89560d5a01fcc7923362c72004c2df013e00fc00440af8db6207405742e983e60ba22e8c20105d1171e1ff85c7229e12e425984d3286d171e1ff858d0b221ba4269809c8b7b225c34282b48b671ccc39d8771039244522d8c687170916be0188ee31ade16322d6ceeb2bad16ae217809c8b533c1c2dc45a788121f4a2d2c5a31f5212ba2d1c41b18ad16864a580248b3f1024a5f459b8e323912233cf29082d098613084668ac7173c2b14597ab3e02722c7c1d303ea1362114c5cf05f64a2c1148c908b0f59ac7558041080a11ac04e4583885e391c755840e8ae300dc350456d8ff2437a105c721103e082a2b3c5670f9915a63e6931d0acf1024018456385f61a8a2b0c3ff288e359c2904115822a12ca2afcd670809157638c8d528ab700c408d84b2881f1354202838d885e0d5e230809c848b32fc0498c168453173c49f41378d221a3c45a88b710865a341478ef5026d0896204809c841710bc3e64187823612e20b5c7770ee6082a040c43d07fe442a012d071004a224c2ae8fa3159202040088052810300944498d6d115e0e3c3d384130e7a07242ae8ac900da014c1828aae804b30841c6801b121e15741ac802502d6442c6b68af3229e41c4434871d2c8202040298af32c26035c43a8a451896531c33f94b516e612cc3eb91e71641020606b833b048a0204522833318960ee487a416b8f4e2dac0c3840f18420e341ac8025048a104c43a8a9b02d5061e19d890f0e3a15740c386452c8221a41c687a706ae0cd41128c52830f0d640128c21071a006c20985d7048a2a6c0b5808110e905ae5798a45189608a4650408190e2061c040816a804b426c610838d00362abc2ad855f004a152c9f8455f98424b12012c0530ac230841c68aaf0036156c84d8049004a157c2b14025969e009456a45639476319a2b0cc21071a2abc00d855b048a3e7c557408186822d94544401b8f4e308400d80808abf0b4ca14455ba136035c0e18b2716a62d2c5468b590a960d049b882d300922b6a2acc7c116b50e368199226859f2f4c7758ed28567109c47a427d85ce0e3409084af008209f40fe82cf0565153e38c8b770f1e2132292c8f5045d09a60e0826925ba1cea14bc71904023fcc0068a1129b23a2c25d844b018222bc1be8bb5038e149414b454da002467a1f4ce8b07d2360c20b8cf9204d0f2e22583ca8a93172c295453f8a8a027229ecef1136d14ee315906b089514e6a708d7f066514ce0ef83472abd14ae3d38d67251616f41238f1d2a6d14a66b081490b862e7c8f5812b0b724c94223852d0e01149e35681490b862e7c2c4812b1a023a2453b45238f420b144284521895e12ca28fc8cf2c7a168a28ccc6d0a6a430a271c86b25160974b4b81fd226e02dc271451591be47e464c93171c61143e35885a70e0114360be8e3e8a0f44f48dd92fd008214b49c3885289ff1e2438c91bb0aaa25c40be885284e31e2438c913d0aaa4bf46b8827089f31e2438c913d2376155497e8d712a6210fc9f644f7a88e3c920d7c1a5035e4a2c79a875489d70d2497644d1805e00ac26843ef8b7e)) (q (ReplayFast.packedGroup 6 0x29345228a1f18961f6487788b921c60ee40b8818f028a2abc3ed87c905be0d0c53c81a9125a09640b78ae88353151434c9011033f18e47a8418f82e20ee42ca82071da62ba4386909529e224b447e854505b228ea02cc05315da0164073c77f15bd01660578aed0fda11d44388a4d148a287c62588b906ae19fc563955301ce03cc02c8b7722560f2a073c719002e2b845718de9080a0034100819101ce0aac1344139880a38d2073c00d0402371c30c841921f630d46f140af815e014a067c4590896100c04e40af95d62bcc05780e715da04e40578adf002e015c5228c4b1ba619fc0c7800100ae29146258dd30d3243bc0b88a4d143e1fb41ae80cf1a4e2ba414c94f0831f112c20188af013a12cc5da837b06fa559409084210902347402080550e3e0b940b0c1750e6504e65768adf021a02ec02b410d802e2b82073c0bd0b16518c94585ee819f0b9c44a87191d164b5ca318201019e1dbc3f488bb27360ee433f853d01b70cc405b8220819f110c2da85d4817702ec52340af80a62bcc0578017019e02f42c580db01ce1dfc57f8af7000230f48de40e796462c4c0008695079a2f1206dc0cf0b1602f43b8855f0bdd033e4388a4d143e036c067955281b721c45228c4b06ad033e1778aeb15c6005c4388a4518962bb46558dd321de05c41ae85ef080a00341f58201052e1864418828b1a4d02be0298017019e21c40578a47163202ee62c80ba819f02f4511858a815f21c424a8a451896291c62c8017015e02ee67c8ee10a76078423f40af96222c4c8de8b0880ab1014290401780a601541868011002e426c5578ae7015e104c610820515d22bb45bc8773148e293466389cf143e02ec7f8871b1b9a422c83880fb091e2a543e787e9174e2094463912d225e074c0b98ae318ee2b1c2a584f3215a043205dc30d00aa004400b80af040a2bb45578c2115d22de45268a1f148a1dcc84d8aeb11361c344c0841901762b1c30782d30a82036c74490f90b8a307463e95370ce20e1205dc30d00aa004400b80af040a2bb46108ae916f229345758773004a287c4c0841906c60794173929f044231f40cf40af80aa2b9c18680172136004456f8875148a34b40578ae9236a4e0457181fd01762bac38d8d1b14221034a2382bd02e902ee02a8ae715be005c057909b061a2abc0088875148a34b457491b515c607f4576851b0ef2293c5058a4d143e28d45238cc70e1a02ec563860f0aa615443f58363055a2f243ec968d051a033c117903f11f1033e1698393027102ee0578ae9061a005c557805500222b9c56f8875149a287c3bc816f2136291469691b515c64e045278a0b146a291c663938d15da146c3f5836313022f243ec968d08320a34067862b17961b7c33f86870b722e142e48ba1031e29e2057c30d002e2b7c0578055002e06a4576830d155e004484d8aeb03722b1c0738ae710ea291c16990571136146c3bf8a4f141629146968a4d146a273c6638ae318ee036c8cb91b32286413c6868715083205845bb8a9520861fbc96580ba83531c640d441b98372155c2f741b9802e0c3402a801115ce21d45228d2d15c617bc0dc808e840b36fc6e08ee3050e0842057c0e70e3620743e786db015e44ac3c792c713de0eac508875a83fb155c46b8dbf1b824a04771866f050e0a1429b83ab10aa111c40d8fbb00823afc8cc41a991ae11443c489c482e70b9c9c4412ba5364a1413940cfa71a22bc1c78bb50e1210542c8851100da05d42d9871d0e3e0f14b3b40598f1e377200bc30d00aa00445578af3019e2b1c169801700b22b7c0b98413112624ca02cc055061a2abc57980cf158e005c8568ae7002221d45228c4b1a5a016434288b90fd22f4c574902b0bb246d43d09381127101660678ac700aa2b9c579830d155e004443a8a4518963d245268a1f148e28946638017040e0b4c856848300b21e8410288af15d20e3c3bc8c07252a0bf44938b85039230ec4e08d150e6a2bac38587fb000a36d202cc48300b1033e02a8ae715e60c34557882f03b607f457480cf15be393444e821110d21c6c53c81a915d62e747c68ae2819f015441781db03fa2ba45738af3061a00443bc80cf148a312c09585bd18f24edc3f483b915d63ea4684871b176a1054194412b80aa07f45748ae7019e29146258a4d143e1de4579830d155e004424183ff025622bc1778aeb2a8a2ed494a8db51e4636f414c8171082a249c20f8212835308fc0d4903313de2692109c93305aa339a102c789288e421c22887191842120c1ff88af12ca0a1c2fb814b0b5e34d440584b3260e42d43b641fd9842015415c41d38aae444c2e282550b9a492c5d3410d8c121804821862f0209039e2ab80e706d2043450888d3088239920dcc00d14221c9484d91b3232e10640518fbf0402223a0b9c3ff112e323c047886b00224e040b98875220a29146258d2d117a3f241dc81f3235d05ce1ff8897011e06942a08011270221d45238a45139e312c6968cad20e622f445c911d1e823f245c2892702e623dc4d8804f085a1d1c4f2417380060f6c7e5412b890620bc0ed88af01fe2ed208ece8b0e4a3a2c08e872307820f0ca9b9404820f1c9c55b40ff881212e406fc5a50242203a044c11b0bba16442c480930371016611980558cce324c109866700aa155c7e685c323d6162402c8b7b1316) (ReplayFast.packedGroup 6 0x29341dc867f143e26045578419028a16fc2dc8a93016e21ac02340af8106006400180430b96113c36782df02f62bb405d834315e6584c0578ae88177267c1a884112bfd02be3b984750b2a3e6c65e82b5148e29345228aeb02e219fc5128a1f18961c3467f8db51302079414c8419120624b42dc89b3251610ac0c88499250d020e00180190086005c3d3817f01061c6c0678d150a9203ccb3a8433086e3b7c25a4083831e2bcc000844f15d22bb43b9961308ea16543678cbd16f20ad45758171149a291433f870d143e312c181819719fe08445b4400b8b961e3421d85e68007006402180030e3607bc08381fd2c06002c96d8e8b09ea20ca005c0e7015e172c00588af1e423b84336928b0105002e38d8bb5075210444a984c129a9000e0ff800300163f12001c1ff0032010c2e581d505ce05ec0018af305ce225c05d8ae916f21dcc65e8a4d0772287c0ce81e501b60ce20cecdb515d502eeb0982e7169e2a945a3877b1f3629345228a1f189608d474881e507720674023400383fe006402185cb03aa0b9c0bd844f002e000c58c8b5b169a02ec5bc4003874a0bc41ae80172c26225c0018ae90ee632f415a83b90cfe1f24653953b1b1a0b8c71a86ef0b75000e44b96130b2a2d3c5898aa5168e15143bd8f9b056a291c526867f0d321a6c51d8a1f035e1ffc6de803912060b744d98003085507fe00c80430b960754173817b089e005c7ff81ff042300041088b1916b62d545a68559158a2a3c2a2870d11361dccb428d9526e2311c31a82d505ae0f4c7f742118b2a584c44b8aed15c22bac5748aaf14f215143868b790ee632f4b429371149a0ad45b88171188e0b5c50f83d304f107fe173936d07820bd20eac40308b23a2c12385ba82f71e3421d8dc525ad03ce4578fe30e690066029804302f600640ea8001002e03cc38d833b02fe0d0c4cf866b0a5e1044aff84dd1df612a46378337074257a20eac053000201cc00b817f06860c8c4cf8411178e2bcc57184752c262bb45708aeb158e2ba454a88710a861c348768e11149a41d4623869f143e0b6c2139051032d05fe3d386d080e70cec3c6871900e63f141a1958d133e00b4a43417b8032010c0bd871b01ce041c0b18fc50456060a0bdc05300320004005c2e706760e947ff8319062e0d0c048817f03b205ec59b800b09290066029801915e503ce10881fe81cf1c6c3d38eff09850066021801903aa039c079821110ea29146258e8f0d2a2b8a108c71b0f1a145c68a8411080e59d495684b481e7075400c8043089645ac0d2838f13c221d45238cc7155e2b1c0798eb70f4e28c20ffc44b034a45ac38d878d0a2e34544b284072cea05445088bcf080a121c6e2846502fa1c020eac0190e36010c057810703fa1fa443a8a451896161207dcc4d16450066021801701f6039c570906d15d62bb45718ac70a8621d45238a4d148a293c5128a1f189634b46028945237a447487790e30772434c49189c112220064574870d0ee64dc427983671b4d006600c80f30e321e3416f813903b207160ff83de81f7010c1778aeb15da2b8c43a8a45189646f407d81d50ced03ee0ea844b298e43d433f83b919f245ac1d38bb50a5e104426e84810842015413e81c501f506962978411034907f638d931d0f9e3b8491680fa83df1c6c08380430f1a145c68a8411080e2ed42618bb313de140a0ead16b2182145a0e9c171196d06e620184590b71067617380b717b2508419c41278e421e6c0fd812721910066227820700c2502c816801914f206745574015802a06e20d4c5431176447465b41a5881213720cec07b2281010e0218052820f0b841d28cf917ba140a077c59b12a5016694588af1dc219b40ea8a4a80872bcc02c801715c22b7c576877f00ae291462581d30772010c073967f158e03bc45c8107019e19440ce8175056e29e41088001155e06a41698391026106765768057148a312c87183bd0d32249c61d877f0ca20ee452689090e7e3b4c54a8145155e0b7c3e492d714f20d0c0d281a9002607bc10e4107948a312c07380ef117219fc56383bd15da438c00b967f07722b7c57191e7089645ac0838ae902ea081c5ba4107958e1c6c3c780f3027240841d68ef108124bbc06040ef958e1c6c00b87e920561f343e78bd32aca05148458aaf23b206dc16f819d228d010e02c8adf03a60ee438d8aed00ae291462580af0086479c0838ae28087005c57080af0a8a225c1ae81d315da2b7c02b8a451a5a312c52389cf0ff203bc571911d0085074e38d801715da2b7c02b8a451896084c07388bb117a1fa4815867f0f9a1f3cab2908b04fe06dc77081d3115e466c0fe8ae284272bb456f8057148a312c0578897233622ec0778ae284230b7c1a381df1a7d033e20180cf083654a2083c2e71d1613d494584e300823ea461882112c0503be38d88dc808702bc38d83b90f661fa43f887f70ada3ea43e680ef263a2704ab28ca71dc2422c39988af03c62ed43c784bd020e2c7c02183ec8423208440f853900822ebc11080bf1b3d0816235804083fb4b5c2cd830903c5074e38d85a30ace101425684b28373147442140e7913209aa057c71b0b06112c8b5858708122ed202ccaeb15e601640578aed01ce014a0c7c7190f1e2f4c76982b10791039e0738adf0b2a1fb423a86cf002e2b845638057148e)))) (q (q (q (ReplayFast.packedGroup 6 0x10444f092d880fb0b7c68d871b1c3a2e4c1f9826500ca1f3c463833880bb0e9402e83b080b339d40ef8bbf00bd015e00482df103a08e436d8bd5074a140473d86c68097016403e800300ae0a4c025805905be1aa484d8a4718b204342a28ae70c5a15d42b9806d07f257fc9458e350e3a091cb5b83f5182604a2045c34703be022c94e955e80af016402b807d85be000c43a887106761dc48db807d02860d0a03ec17f0b16235c4e58e2a80af293c5058a451a5a291c4e78c59021a005c00188b31bbe012c23a86a9213601f43168575158e31dc5718057213101f600186a915cd012e16f80030d52005c1d283c500ba25045f18153009629d40e08f4f054e356469c833880b311dc00140578db209244c28d12800b065405c8827262d000e02980af0006004403e800500b2005c43a8a4718b2039c58c8b430a8a18b42b983f90e361ccc845879f0f4227bcaa4902300ae4a8c422836b0635039e00b80af0006004443a807d000a01643d9883701ce2b84055c62d015502be0298af300fa001402c87b3106e000c00b8ae115ce034c055887110ea1dc438d815f0e661df467c84db09d502ae3428545112e291c5228a4f059a31644e78c4b25ee282c03985730c0241cc06c83d5170d01f602c80050006005c05780ab00fa4414079407d81de03c4057871b0f42359cb3f8d150e6610149fb967503ba101c1b7842f092612b4457807d14ca044436340f3800a01640578ac681e3100c68d40ef815e1c6c50885a3083620443e9967506f2503468a40e990160f1a055c71b26ca057c3cf8e9d081255948108b93015502be06f80af08e6102407f8eab080902be41682e7176a480c1c3838b080a0f0c12d8041006210bc249818680fb01f425980ab892600c2041c38f2219016602c805280e718fc822405995e6020c02c80050006005c570854501ce1a1431680ab10e221d40088aeb00e6174c5748a6b1ff61dec4ea8ea10daa2a52039c07314462b7c3c28a94815715145238a4518b2312c2b984010bb1020e5798059000a20dc05780ab01ce2bac31686850a8a225c0748a6b14d229bc4ea8cb5139e282c2b9808310e103a69db8ae881cf000c57340ab80b202bc2a282e7000a000c00b90870f121c6471f85ef015611bc1fc8b3b002221d45238a4518b2312c2b985770c562fa445783a70752521c07383b907c22c7425d804707d1039e1a28e91007e19fc3f480f0815f016444b80050006005c5868685015633245878e8311721dec3bc8a6b15322bd465a8355002221d2055c0590d0a225c17380050006005c84387890e3238fc237801110ea29146258c7911720ee43f492fd09fd016657580590e1a0434574885f0e16001400190871c7e02ac0e483f9002221d45238c59198e15cc31588af071e2544557405995e600140018059015e039c0088875148a312c07483d90cfe55a420180050f4203bc4348a110e66102c1f3836f09260272077c403000a0e243d080af01d23a24436871d048e56dc15184ad09620a9442982c71d9200c423988ae81d3100c74482e71d161c7412384af01d201540ad83c1289103a61c088a70375039e00280af0806000c00b82df1c6a0c8c12380e701d219fc0ad83d914d632d443a833b068607dc19a40e9880638d412383231d1217042dd81a10f3e05fc23281cd0e7a0c3c0f081a3115d039e1d281bb19f102be201825909be284423880bf191501660868003015e01640088875148a312c06dcae715c6350c5744059821a02bc001805918ee2b8c57483d90a86487c5358adf196a05fc87e8870819f0c8c636405985be043400180171ffe33e4315849308e613ac018804b0686078443a916f14ea291c522806d077231646258dc900b102be0028003210e1c64055801110ea29140578a290c1d02ee3f48e6e815f38fc38c87891d1610141008321036e37143b484f91dd205ca055c1d90271020e30086d707aa125c22b836c800b0014029407d88e60892002c0050006076c579801726ca22ac66288a9002205643b8807d0fd22b9c55785bd07022b1c1d79583050e310a03ec8a91156056438d87cf0f9a0a04605803080af1f3c3e689ef2aca422a002c05300ae2d9c0018af300ae584c0ed8a47149a29145128a1f18962b9c1778aeb15da2ba4021954500fa531c94b87730e1a26041b1840305320e0433f869108321c5c56380392b6e27044b38e350156001203ec8970575015e001807d0e322bb40418a6b196a015c438887515be1dc43c080110efa087c54a4083958e000c579906d15ce11d402188b9031e1a1488282df04b101f600181db15e622a438c8c73070222ac5da84db01de145c07484d680872bcc83682ef18ee22e2001c0530006020c472804300f9020e001938511ca01f400b8ae10a8a020c5748aeb0e1a54843078a45158e2abc169800110ee13f43bc8a9515be330416382c50a6a238477088351162142489d8ec8810723943c487190de238fa03fc5450c723d8a02cd1a5163d011e8dd81fb0fd20ce4051832c8087548447293850e3622ac45480471dbe010c770404791ca22a413788aa80870a1c95187d300fe12d200cc12108d612ca001c0530032010c0018083008e1c6c4dd800b017638d49458059029a57fa023c0430032002c04180030b9602bcb048af31f8a11d4b09963b15d21dcc7cd8cbd056a) (ReplayFast.packedGroup 6 0x3da434581ff0fd2200c2aa816d1e61063e3188a4f141629146258cb50d0a07bc14782b90422202415d8490828334d44f790868157037c201882d028202aa092c6370a8a3654894407b80f6014a041c9a9225101ee5798ae70106063c570807b025d02ae173882d00fa010410583c3070d01ee43a8aaf148e296432083f1071e09ec5228c4b149e282c10882b918b228941ae8c7b1b9e2ba40628ae300f62bacaa2870d0ff64edc092407b949e282c5238c59106e1ecc0558f5901be100c26484cd24061b5c2bd867f00da01ec0768a7908362ecc6aa418f831e21d45238a59155e06bc097864124d506be0d08033159504968b481251a4e151c1d9829504d5063e55c818f072a2b42041c08300a504961fb8c9681072bcc0419105158e049443a8a4515ce312c06a807f837e01fc0478c8f04dd04965738083220a2b1c43a8557037e2914625807f024a06440e093b7010d04960438a451896291c52c86850c6207bc57593190572200a043c2e70aae3a2c904871d048e09cc175407f83da1fa40f781db0cfe1a141dc80df00fe021a08bc63111cd036e2ab8e00810706fc04180db158a06bc55c8ab51ed21fa40f6931881b72bcc097808310ea29146258a47037e00cc06d8c4b01aa0b9c17240db846617cc3f481ec81ab036c5754083955e04bc57981bf024a0e545638ae70106105420682e70aae1e846b389952a6e0b1c0189637022d020e3d080d505ce0e5443a8a451896359ca23873d039207740418c790d0a18c414782b6824b1e8420985c521f2166454d8c5300624214118812485cb1e847688d1a84a7046c25185dc810712bc04184a3094e00c2041c2530ac201b40ad8083060903562e480d483a7469479181d31b690b76423870085b30ffc21e81b98032037c1c690b0820b170c2ab843d08b206e46b0809d020a49da073c69b02d1035e06b80e6804f035c0134003800613420d4c0d7035102c600180b0859f035c7a542bf81ae0afa166c00309dd039600180e4858b035ca4e404980060122071c00301c5037600180dc857b000c2ce42bb81ae338215cc0d705990ade06b8904856b035c65542b181ae1932156c0d707ad0aae06b8c4e8553035c67f42a781ae4472151c00326b90a7e06b8c86853b035c602429b81ae3a3a14bc0d727d10a4e06b8c88851f035c839428d800622fa141c0d71c210a060018f7a84ff000c5eb427d81ae379a13cc00326b509be06b90e884d7035c6d3426981ae355a132c0d7298d095600194b484a3000c80642498006571211cc0032c2d08de06b82b4846b035ca884233800636ea117c00322d908b606b90e68457035c94b421d81ae4de210dc0d7051d085606b91a68427035c876421181ae42aa105c0031ef908260018d8883ff035c67141fd81ae32f20f7c0d71171076e06b88ba8397000c10a41c381ae18020e0c00316a506fe00181ca836f000c0e141af80062b0a0d1c003037d06860018b16832b000c5ac419180062d2a0c7c003168105fe0018b6082f7000c582417380062c9a0b1c0030cf9057e06b837082b3000c1da415380062aa20a6c00315b5050e1ff843d013905060ad842f01d904e606b9274826f082c9ac412f80062bc2094c7cf0d7e214414f82c8823f29142a586951a0a4bda086c80b0e4214d43c98d3c80e7035c2a28072806f2f24665401581ae00dc1478014820f035c34f949d02da3bba053c0d7073a32240a0812e814b035c4388a4718b2150c9318a451a5a39e42128a4d143e331c64283412d0a02941fd88f5014e245c1cd829a820b100c22c85cb0a6a1c044ce84b281e303c443840ff81ae21d45228d2d189644744ee40fb88b2100c6b040f38416168c2228a111b8e10145e740f1a252291a077c459080616ea011c34d004503ae65c8793217e44f441e40d78006035a073c68b178a21d420c8a451c061d9a069c40321b1032e44b85e08173001c897929c815f146c09b407d8806056c03e407f883603b203ec5ab09660484020407598c2058a013c2d30d2a3164663898f139e3fac7ba807f20f60cac38a892f1742041424b87c321a60dca00bcb230d2a2c4c07d9361178a009c14e84f102da2022004c5451eb5001626984b48007014c00280031b8236fc0ac805b0012426c00b886f052613141048ede80bb1de457a4005800a00240018aaf0002426c00b805d0d9e21d45238a4d148a31646638a1f15c2034c5748aed0a8a4f2c32190af0ae60fe405c8aeb0e36422c39981c900fa0bf41c780af158e227c075839120aa1c44266807480fb1c6c0018009155e426c00b82d110c20b4c68d8ac7078a098408f807d09761b7205cc7731476260416a83d30a4902be17383c5023e3c8436e405d800a00240018aaf0002426c00b8ae115ce2ba4576854511b2480445587730bf22b1c1c7887705a6291c4f28a3b18b2331c4a88aeb0392017203ed28b09ea3ea402087e9019646a202ed08b19260fe4197400580061c64002807d1b810016002873f0012000c000909b10ea291c5228a4f18b234b4505810d0a8a15945738aed00ba2b8a03ec4cf1b7d0016002800280e741548c689e480bb18b428985730d0246cc6eb874100e63ad202bc6830b61012e35986b5262e4fea004c0530006426c00b86a905be012c02d871b26ca346c00484bb1f16015c02c8efb00ba057c0ba807d0e62)) (q (ReplayFast.packedGroup 6 0xc3c4807b00c60414358803b005602844f58221176602d61e191ca814300ac03d800300c604141e18ed2805701ec001807f00c6041401d87890d6202d407680eb13d6088401580bf1be100ae07582210afa02fc1008a11066656ac050802d0056105c0f1873c81db060c0768ac681d72bcc38c8875148a312c67287e920ce076a05ac5350b9610ec51693fe80771ac401d87890e3203ac2e78199016a08a4a318735004206d407b83c72512055c16e8702820b1e242ae8719227a01045c589310f12143442940638aae170c8f587890aba27cc96b87890aba27cc89e85c3127e155c38c875700c6305c5cf85bb0dc6116a035cd9d07e100f61ca8875007a2b2a001c05300fe000c0358af301272ba4571809315bd01ae03f807b155e04bc0a4883703fd00f60ce8a4680072abc574811b000601ac082807f00f604bc41b803d02b607e4439403d807600f43d082e7017e0f0c199833903e6088c64e8d010e79046e035811b00f5000e03d806b020a01fc0ee8003044200ec05f83c31fb9000e2e581490f3e14d4358803b033202d47b687010b7e000c15e81250c8e11a44f78e990e721c7c13341dd8b960b9c8f580bf0786079c945412594b643fc07b406b95e62abc57481f503ba041403f807b025e056c41b820b10e6291c035812515c101ae1ae806b02ff29e456f8a9502fe3792035c5c30aae203c1068fa9182e32fc0359636841720dc061820b15c22b7c3bc80f0841b1c6c407931c8417173c2ab824505ce31f482e80b70106346c15282fb0dc61b9498641f583ba01fc03d812f106e07d40ffc87503f3291c0ce8ae083eb170c04186650cd20dbc12384ec83bb2abc03d807f03ba04bc0fa86370a8a37cc53c41f582922b820eec07b0b961e7c08282e7016e2f6402083c109c60ce482d82af05421bb20ead037002607a41488752833b31643da9164831f00f435891eb017e0fba08dc5570b8647aa086c7a106de1c6c7bb40ed831a06dc83c8176813f21cc1498a4d148a0e6450f8c4b180e2432049c779121649ba041c5570a4e14a203fc05301061e2438c807b00fe0674049809f08d60484086818f003203b421e959e821b0484235803d033a14d46108875148e316452c811b0c56112426a827f07e20e3c12b840501da075400e810d051212da0eac789058e07747548ebb0e79046e090846b0f121c6400c80c1080a0fcc9fb8bdf0b1e043204fc093033a1e2489e809f031e046c21e84d5042208c4020418f8f12082a08dc09f227a084c3c487190a5a11840ff84b308a2046c22d8030813f44f43c487190a6a063c106809e831f0b2c10e409f8a6a44f43c48719013e007414493f70282116c018811b030e07e4259409f984207549bb8461013e07d402a4093833a1e2438c8093031e11ac09082490416567c07642498332048423585350bca0bcc3808bb3179a13520c7c093227a063c108821284630b0c42886f510a508764f98404842744f438c87891c0908460ce87890e3214b4230820b03fe083622d84d4841715bc20241ff8e32165a0c7c5350bca0bcc0c741f988c212da0c7c7190596063a0eac1f9008106a61ff85ee833b1e2438c84590806354c214818f02420064218844d101615a20c7c7890e3202a412f409388a20ffc21e85db0b1a421c6f580931a1d020e041805282db0b9c38d80df0b063114a108041014b25aca6a84d5080a0062041caf3155e04141ae8083014a05b4574812f15c22b8c57585430c9221d438687fb0426291c5268a45043a296450f8c4b1a5a0b5416b82690fbe06a448b82b30ea905b657480a5020a0d740b6887502ff29345228a1f1896045656f811515d505b603d85cb03aa0412052cae900f604140b68083025e160c06f8ae1033a21d45238a4d148a287c0bf818f152a1dec56f8ae314f210942a1829d052e02920bfc58301be1e840bf419d8b062b8406f879f10ea05fe0bf818f905a01042358199016617f20bfca4718b22b8c53c9681192905b606f871b08b2100c25980ed089a135420d856904b62ecc9e4880e822b1de438682a903a5041603f80528107014c579807b00fe0b640a48083020a21d41ae8ae9022a056e3bd8779152d04565228c4b149a287c4e982b115d502ae5268a1f0339020e43a8a4518960b643d0843d07fe00642b083b7288e19fc23084af03de01042fa87e90a4501fe43a8aaf025e07fc523407b80a62b9c03d883700fe02ac097873f0105035e8948ab281572bcc03d8c2108a201fc0df87890d0a21d45228c4b03de1fa4427855480ff2bcc03d811500fe1e2438c815b0342035c88280ab0299056e03d811510ea291c04480ab023b2b84062c0c515c502ae20187890e3202ac26f8471031d045603d807f07fe1c64745956880ff2bcc03d807f025e21d45238719011204545578875148e02241068875148a34b46258a4714b21e2438c8ce505ce2ddc0b6913d1dd20fc40909144822b100c8fd815b0239022652c926b155e19040d7407f80f61c6422883ff06de01fc0bf8ac5041a21d4523859b0066094c56e407f825e01ec228871906de128c1ff8c21022a21d45228c4b041601fc044420b90ea291c55781ff80662b1a08ac4510e320dbc25183ff0f12354c8fd815b022a01020c7c12119f6003421840d781ae05ca041c875148e063c62c8b1901062b120b6d4e90492) (ReplayFast.packedGroup 6 0x228c00dc00315da0a4c3eb862b0c822bac00d8ae6806f21cc5228c4b002201540d48af3006e454c9c0808f0d2a09ba01bc0032ab500460298011155e000484d8003025e2ba4576877316f21f845238a5900661f8c1678ac7123600dc571805515c20a348b38bf105ee01ea02ac2e700920f1484d8f89015e023c7d48f2129aa208c140814b096a01fa01bc01100062abc097800115da2ba45bc8a4700662b1c02483c514b2426c76080db03462b843579167007a4ff4730838f14f204642b1401180a60044579401b8e361164056807d00aa4c740eb8fac802304bc000801b155e00dc43a8aaf011a00443678ae903fa1dcc523803314b231645718ae101ca0aac08b403780360044046805f01ae2ba40018a4714b21f8c5228c4b149a287c4848a35028a1b3c54a8ae1006e09a407b810501f5017e43a808d003600445748a4518961b3c3f881ef0cfe0c0c01bc1fd0ee6291c52c87e3148a312c5268a1f146a00cc5708a7904d203dc01e80ec803704bc557800300be051400d800100221b3c5748aed006e0394040405f8036000400185a10b1621cc5238033006f000c2c58873148a312c5268a1f00222ba45768ae3158e024c56f8115056a0ffc21e8107017e006200dc0010022000c0e585570b8647ac01b80630142162c0a78cbf005e0e0c00d40378aae00442e191eb0002000c0e585a10b16053c4398cbf148a00bc6258383028e006e75c867f00bd0046029806900362bcc0448075025e081c0088875148e05a41ae8ae9155e023401b8ae680eb2bcc097801110ea291c0b4835d15d22abc008808d15ce21d45238a590fc60fdc03a4089825e006c5798089220a000c00880a10b1604745638237010e036c3428a5e814343e411f815702550226557801110ea2914625820715e60e5408e8f8315ce004443a8a4714b20fdc04687e301422ba200dc01b00d30224001806915e502265798ae3002221d45228c4b15ce000c8158eb08037006c0088af300c604bc05b814d0022000c2c58873148e02241738ae70006162c4398a451896293450f811d15d216f47c1823708060ee433f83391a4a17020a6c003152a30240088ae7023a16f411b867f01a50476001902a80c7417433f806320ba31f428285c9016e51dc680814c80c71724001841311162dac3b8805fa05608da00dc0c300062bcc0b5805f089e006c0348011000621d45228c4b02e6004443a811d0022018c586408d80062bb202fc00315e6162c046805e82e72ae486e8eb1156902360b9801110ea29146258ae302ee0234574417795f62bf43f88eb082e7000c2c58b4716e62c040288b2282d700440018af30846162c4398a47148a312c0a3816905ce4db41dc902b03b505a60978089955e00cc0448ad0828f000c82e8c7d0cfe141414d82e7028d058621f8c6e829b000c0b0414188921c6c20485830b0d04e622481a4815b100c22c84d5015a156a073c3bd01cd00d6156849d0d2600d2092c3ff087a3a246f541238362048c3f4867f046d048e21d878d1b8a255c29e411b8d2a0a0a072cb79148e296416787730fc21f8c5228c4b149a287c4848a35139e331c3eb87f103fa2dc40f781711742245c48f891b13362e144a483b312c607ac14c80e520c6065c0e788610e1e0bf4180849d114608b208bca4518961f8c5268a1f146a398c076c7f103de05c44cd80ed077e0a64b4f8014820b266c072403d8a8a00f207bc7e30fc209a45d040ed82e2266c4fd8571077d03963b987f103fa08dc34d83bf027207a400a8a0108aa1d4a06bca2f16f22a8200cc019071a010205fc35d05162eac69387e903b502ee34f83bd02d102be700804880eb02840fe403780ea1fc47b48036815b100c112403780ea000c0b58f9b0fe207f45238a4d148a08dc52c8a35143e312c348868f0fc60fdc3f080371a4d028643a8a45189608ac5268a1f146a1dcc3f882830fc23da434880af1742349c4d78299199501fe7238030806f00a410d8299136600da03dc637215e01ca034c25501c9018e0018875148e29641348a451896293451a8fd7163a2cf40c58e130fc6005407f405f84aa05cc0c8817b00a3041c028400380a60004001404783e608f2013c80f10a5000e02980270a2a000a01dc631161900ae3cf85c5047e104c87c8157091a14c416640278006016c0248875148e048c09740238026045a001c03b0056000c03f802305ce009c02f804704422bcc029904d26c229141dc8d2d0a99011e17387890e3233945bb8ee9008e2bca02fc009036605cc55a8a7f161200f631b8df2804f008c001803b00561e2403f80c3004e2bcc0298837209a291c5228c4b1a5a00f40b991e701763d0201ec1ff01ad009e38c8ce516ee0d347748f7e804700ec03f883700462abc097803d0141008e015803b15e6000c03f802300be2abc3c48719106e050439983f900a6002405f8875029a05cc0d081c102a6009c523405f8f121c64031402380fe00ac01d807b0006008c07685e50a6a0bcc50887890e324fdc43684bb00be0194034873304e2066405680f908d21dac3b383250fd2062433f81ef15e503b65358a69196a296407680f7209a06da07bc63729f503b60d78ab281d7044c1af89828143028456340bf807a2acc55a8637180102860c1817720f20632031cce5102a153a01dc0030f12308438c84f68057))) (q (q (ReplayFast.packedGroup 6 0x32401180290292012c00d909b15d221dc5238c59148a34b45268a1f00122b8431b857515d62a545718a790ffe308c34b80328097000446f804b0a3d00a600d909b15d221cc5758ae715c61f74386813a8047006c28a80c90036016c84d8873148e29345278a59143e25145058ae90052015c5638a7915ce44e45758a9500462b7a02bc001067e022a014c873149a287c52389cf14b2316402d88372136113c3cf80610052036c57086370a8a15d47ab916715ce15cc13d8aeb152a133448c87ff00ae04ca06dc08b0001033e067800081b3178c39a40c980360004061883721360c8c04f80a7015b03c457040a780020d2416f8b6d1f1e02540ec82a3242e023c052c591081a31ba04fcc6d00010236127800081130004191851880ff00043cf82df06460d249fb958d236e2d7c1c7827922ce310462f8b0c80d71214000403380f22492014c0f114f9008e0b787ff0045006e0978af30052006c0198ad3168e0ff443a40338052006c5638aed07fa2de2014caf315d2006c019802900d501d65ec8cd280d700045638aeb051a027c3bd807f152900a6000833f006620dc00d8aeb152a1fec3bd85bd005205245734033800220dc00d87b31a2e00cc5638ae1152a0a342a2877b052621cc1cb8399148e291465a8f59189618ec06c80e7180e042c1b28073124d00ce0008d170e3620dc72682410053000400d8873148a312c06c8a4d143e356c4848cb5158e024c54a8adf01ce301c344803914f225ec009801503aa09d457384190e96170c6e1823680372bcc574801b2ab6006c38d80370052013c4398a47148a29646258ae100662b1a027c0010ee21dec3b9826c806700cc5768ae303fa1f843f182b5202100a600080370036072c1ff8f8710e62914625829b0cfe00a4040843d157e050c25989e7009b2674382402996e61fc4119401b95e62ba4026877915be01343bd87710052006c54a8001004e077c1a3834f23be39d48d1873d071e54ec035862b0bb90136000808d0052006c41b8873148e29345228c5914b2263c6ad8c4b1a5a022468b802700ea030c5638c0715c62b7c57082150176109473c84c7055638ec01c8923122e013c0268975072e0afc050c21702bd02264398a451896293450f8a4714b2316401486cf003602245758db5234a2b8414c82ab1219009e00085350f3e1c6c09c8e99019a1cd4203803103b24d7c202840f022201043968026811b00a43678595006e02243bc877b15be00042e580ef048e327c54a408990e629345228a1f18960f64575870d1b6a4694154892880532bcc0df8ae90052000443a8a45189608cc3f487fb15d61c6c68b87cf0f9a04a4a38879f021100a6574801b080600dc01487710ef21dec54a8adf0002077c8ef8e75043e1cf411781552a76058c2ee407f9caa01aa014c03715d2006c5638ae715d62b84320809e8037000441b83ff00361b3c040843d2c9e00a443a8a4d148a24246ad8a1f00fe2d345838a8f16521de4212833f1556004c24d845f03aa139c272914880ff000400d83ff087a593c0408029106e0cfc02f8ae900eb21d45228c4b149a356c3678ac7180e2b8c54a8a7915be085405d8425206d006e5798ae900020cfc0df801b10ea291462582330fd21fec0f68aea803700dc00d877100c2056a00dc8730036291c5268a4514b2289450f8c4b07b22bac3fd870d1b7a36d48d282a915ce2b7c0b88299083e240c01c8923138e25d413581ad0fbe325c89c824c806f100c01b402f80021054017871b00ea298c064407d882201ee125800080eb00048f2873b00d3077c0ba4063971a2a92030c00116d631ac11f405f82b62bf43c28aa080ab00042018323006900560018014807b1f8c5d080ec806f1c6c01ace350001006e0008413047e006c71440338c960e641f840298b86155c2ca843d125611648f584ca8037129c10c40158c620742008c00101722db2001c2f10003014c557812f000200440018aed00361dfc56f8c2115c21e0454a80150e322f4c5bb8c2900c210645718a790a86435c09880a31cee3ba4816401b802a000400180a715da21cc5238a590fc6006c57087e11202253c01489c700662b1c5228c4b139e31640088719006e0a3401e91670a8a1f5c53c838f15d601545718dc9180200d4116405580224724173856515e6140c84e826315ce4a2c50340378002000c4398a4700662b1c1738a5915da006c57080f7148a34b4625801121362bcc01b8ae326ae150c1538ae70ada3e0c3eb83b915d604dc09080a4806f00044398a4700662b1c17382590021006e0008873148e00cc01b8ac6802b000c576801100021c64168886305a62b1c00a87810efe2a5456f8bd303f62ddc6148ee90672106457180a321ad00561698ac705ae0b54431800315da00044398a4718b229644e787e3006e2b843f082691236240447d894f002a0a348b3813505ee0f542bc4015800600044398a4714b221841698ac7006e2b841348aed0fc61f8401489c705ae0b5448d88fb01ee29146968c4b149a28d4431909b15e6006c5719357056a0a9c07f856d002a1f5c1fd841d093e0f8a00dc2d705aa000c0008873148e29641698ac7006e2b841348aed0fc61f8448d88fb07a2218c168801b05ee31a400082d105a62b1c01b8ae105ae0b540018873148e29641348aed0fc61f8448d88fb07a2) (ReplayFast.packedGroup 6 0x1dc402f91b72b1a4fdc0188091033601dc0098c6e807300245748871148a312c10a8d2d149a287c6ad8a47131e296462c833b0686431c06186cf106e2b1c5708a95180e02ec0788543055600e448e8b8512ea253c0428adf084a39e493183dd1c76059c5d0820f05b60e5c0508750810b00043cf85350bca4fdc013958d07b200c433f8084819b000416f80b9000e1f2405b85cf2b620c5c17d83cf02f2316c2dd85bf012208bc0c7846d0412143a056c001011a0b7c004833b00e2033c5748af3015a1dc43bc8adf0a6a027c8ef8d1703be39d411792412abe0554018900f03ee0b1c42990fb106902b60008009067621c45268a1f1a2e077c57590a92abd0236097808d15e606fc00880cd2206002419d8343218e030c41b8871148a312c57482330fd21fec57580ad0f9a1f3c0948409085e0384a3840cd8012029c1a140a5814a03d2008c00100120d0c16f833b002202e41a880070f92003487d8edb019a008c24283170ee2034e1c7829e819b02dc20180d32361023600081bf00e2027c8ef8e75064614cc117815503ee0564163810c80e30cfc000403b90e2291469680f1161e2c249378af4806b118410240138f3e3c72004c12f002601bc5798013001200d406c803b01ca2bb201dc0352ab6004c004803b006a072c046800105be01c401b80f3080a3f1c1a5800d2bfe11ac9698466811b004c004803501b229146258af3006e03cc3f48232806b004c71f83f90026033401d8719006a150404640e98e3200d206dc1bf1b16376a01dc0010012036c0098a23017a00ec5768af310e603961fe8ac681b70004009908703b22faa01dc03b2ab60ffc0388012807700041ff80130e3200243c48069007611440188097094616442068bc100024f6425696b717be030469b8f19030a4e7206cc0010e3221cc3b88c710179035e5558785160d0336022801280f3047c584404586b6000201dc78900d234d485a80e8804718dc01d400b80021f2494e820119a652b4ad540098026008c004955b0002426c3c68719103a03347b093210ece42d421c84350bd90026011955b0026308403c800b00120a3428b83f900890236146804480e7288c000400b80261e3438c843b0ed63084011807304ee002c5768a9502022bcc3c0812280f3004c000878d0e3201c46a4840480e700041a3812680e32314000406f8006026a00bc01716b501a600087192b19011643a8a4718b23682011c001004614d400987930bd201146108069003a21d45238c590e32142cac693f7051228e41658031096e01bc004828d1b4a38fa037c4d508d6122a034c00100260b7c01185350f261c642f28349147201bc030c199016603e417994ac808b00040fd834700cd008e0018013013600040df80130f26008c0228875148e291462c8c4b0e32288c71f958d07f23f9ca54846305fe08ca022c1bf00261e4c21d8dc525161c645bb86f30b51008e6108013802604ba00dcabf0001004e00080230036426c459801300c2162c4398a4718b201146ef8069011901160008045004601842c588730036426c57687e1148e296404686370a8a459c634955b14f22ba41c7806d00f201c413d8d8d123601cc1688d1a80d318dc2b9955b07f21c6c39d80690e65022e000830b02ea1212030c0230026006c84d88b3008a2bb40308ddf10ea291c62c8a59139e023431b8c690ae6459c3f0955b14f22ba403c807107f209ec480891b1c3a253c039848f279e0d9409a40618002006c00980610d5e172c78d808b0002006c011909b01ca035c5238a59011a18dc2a291672ab60e3c68d92611b1902360098ae0808b004c00d8875148e316452c800121360b7c1a48ae122ce0e3c58d40138002008c046858b10e6293c4a28a451a5a0184367801b157e03943f080ed01b6004c011808d0b160a4caad838f01b1004e3f1856b213618f45d0891b12b224dc0018a7915be2a5457180130d2e064c02240db81b60002076c00105be155c27040db83be39d406d81f081cb008c57640db80020d1c1744061825e000400d909b15ce21d45238a5918820e3c8ef80230036426c573806101b6556c0d191031d820392073cc9f00010396318887514f2293c5058a451a5a2b8c570898517e1036e00080230036426c318808d0b1621cc5278a0b2ab61c6c57695af18ee4aac9ec944700d20eaa06cc0010e360b7c8ef8a5302ea3522046c0010046104caad82df14c6346a030c12f0046006c03080d90b1621cc5238a59139e029c04640d98046018400d80c915d23e6c5238a59139e023600088b305be0d24191808d1bbe2b9c000909b0c623104aad8c77071e070c18383168193000420980950bbe298c32240898c6e1514927407f81e22c4a030c0010046006c84d835300ae162c4398a4718b2077c4a685e30e760fe49268ae080af087c000402983be1e8406c4023825e000401187710052017c7e18c7123be1c7411784171c5500a601480230ee2006c881804b80020b7c0ef835918e239d48ef8347248208bc0aa900f00624c5c1638f088053006c01180290067237c044804b00bd00a6011801b213621d45238a5900021dc4191807f18e2017a011c01b00b6008c014804b0192008c019801b00b600a4367883721362ba443b8a451a5a293450f8d5b15d62a545718adf14f21ffc2128c230d2e40da019c01b00b6)) (q (ReplayFast.packedGroup 6 0x24064811102ea03ca000c09500aa008c0588009000e0284019808f1ffa01ac0008af3077205d4054812d071e584c5b740b1812a002400380a100160434025805702060e3c08580d90b160a7c128873b0fae559420594e91d5603e204ac009000e023404a80c901623fb48988175094604540794009800e002405cc05b0091000605c800080b301640004127abfe0002092c3130001048e7158000824338a4000411fa3be000208ec1cd000104662758000816302c400040fd81fa000208bcd1700010456397800082230c8c000410d98a20002085c5e3000104261718000820f0d5400041059e8a0002001c0031661040e9768000820331ac00040ff9f1e000207dcfc3000103e6a56800081ef476c00040f5a3460002079d1e5000103be73a800081db0b0400040e584fa0002070d6190001037e001839e81b73a4c00040d9a51e0002069d541000103469808000819f4a7400040cd80064dea062d20d000102ee92080008167484400040ada36e0002055cc710001025e04b8000812b025400040a9862e0002053c3110001029618e800081470c6400040a185c2000204dc3a3000101ee187800080eb0784000404f83b20002025c1df000100ee1a3800080670d24000400b86a60002004c12f15e6012c00380cf0012017c01980cf0096002402f87190ee201a406d4009800e0024005803380021e2438c8e1f0066141a005c00100121c643c4958d0096033c06d40098002002c004804b000e0b84067883701860d241918abf00760d4405c929d1ffa02d418b94bb037a0ee41c792a3009e29a452c916715c1013e07895ce801700240258001000e033c41b80c30646002c01d8f8f071e2e8c315829e801700041a4800705c202c405c802300150026000804b000e033c02787190f1256348438e3f01b6076409284d5080a559400485dd030e12fa027c04b009e01860008871148a312c5268a1f000e13ac0a08051800e0d7408a8ae8809f015402580c315c631dc56f805115d1012e003800106464fdc275404780020d24170929d1ffa02dc05a80748013002420281b880670f0c1604011818a2b9a004c00101be098c90187290b4e4832003c00100120cec003801106860b7c09781df1cea477c0aa8159050a011c02c8d1b15d600ccaac80011cea477c0aa9213045e1e84715804b082d00ce0f880008023000c000800700220c8c0198aed009e026c030404f800200240198aed009e0cec003909b025e2b8431b82df053e01ec1c787d703c207645af8b37157a2baa019c0030022001c01980a10136017a050c007106e013c84d812f01232b8406180f080670004004804f15c20c8c16f812f000e426c19d879f27ee46dcac68b5f071e02448b38a5d1a5e028c01980a08147000416f82cb262e1e1a050c0010012004419d8007011e2b8c16f909b15d2485c3bd80a3232e2a7a048c00100120cec3cf832327ee0b7cac68b5f071e013c003909b025e040c570408f81a20002027c0030022001c04d80a680230004003909b00120cec0ef894d043e178c008804f034206540bd8e750a8a1dfc513407b8002001c84d863700120cec14f8871071e291c18f8c591b51013e000801100120cec0ef85e3043e2534061800721360b7c8ef8a23071e08bc2c5873b053e01fc20b87d70c6e2efc78540298002477c511838f0b160a7a008c00100520022007c04f00c22d1a005c0d3062d001e004833b0016003c1a18af3025e01ec5768ae100222b1c04880bd000e023c571400780020b7c0034091958e0044004800f068601ec570800b15da04bc579827715c6023c3c08a94811f150c4388a47148a29646258d2d053a0a9c0d34011800200240078343064601ec570800b15da04bc5798ae900c2004457188710506291c522869f0d3a296462581a7158d0046004800f025e0d0c19d80cd002101ee0008009001e0d0c19d809516da3e3c14382a302b2054406493010042023c052400f8002002c004833b01222bcc00781df1cea477c511822f02aa2ba40ac9213050a01ec00f858b082e08ec4388e9303ca02aa03dc001001202448ef8e7502aa0564142800f0676077c16f924115e6002c0e58c9f0f4e01ec38d900f1ac6090c1fc847d08d235cc1dc816503ee11e429581db1db629ac38389d50471003e000800901220cec0ef8e7506b2477c1d58097003e003c7358158812300045118001001602340ef8e75043e477c191806d0b1608bc39d83f92aca105c5df8091061621c45238a4518b2312c5c88ae1053615ec8e6867f0c5614fa048c00b15e621c45238a4518b2312c570829b0af619fc09e408d929a0002042c773280501de77f80bc80cf11242308421018101860279402807319fc16240138aae2e52005c0010026002419d82df00160d0c38c80390f1201a48db80610042019c3c380a9064e066427d8077006252b42058e3e80cf00043c491b705be205487d855502c20cca030c0010f1246dc38c85350bca018451c40398026002419d800b0e3206fc3c4806901b6000416f833b0f12387c03483430e324fdc03382cb14722d7c1018787016605e418a82c9109603e2005c00105be1e540fd940b0e324b3a003cffd000e4a7487d8edb04024a2c05b8c8b001500a619d80288027002419d808d015a0d0c57980cd15c6006c097800100120d0c19d90c70072) (q (ReplayFast.packedGroup 6 0x368678002800b001400180210b16001c03e80c5023d00160019103001a001400780150c6e15140018771015a000400f8117000e028405580ef00760d84385953b01ca2ea453483b9273d0056001805d161d003e0838006801b001400187710002001c05580ef10ce1c74a9d800e800b000c002800d0b160094010400d8006001c09291028017025c006400580061dc438d80fb0042393402f40038006001c0248003000e00141e2881d00b62eac06e4005800e000c024800b0006426c00380af000a12ec05783c500b61c6c050826100b23bec0718339174e03f4032400b8006001c0248003000e1c6c02d8015002e02841e2800a802f031404d802e802b000c02d80070e36068c05083c512be386c4fb8ba703025352005cf2113ed00263c480a109be0f0c1f04003825e0004001800b0012000c0008af315d20d0c00a80170396556c08f838f01de000438d800501b6039c0d580c700460a7a00bc33b000e02840008343009602ec04f8117201e2bac1dc9244802b00041a180ef000e047c04d92132a760cec02580f509d2003e08b801c80130024001400b80e60d0a004c33b0002001c1a1804b01de02cc0808cee8007000c007800b0012002c007883700362b82005c00f000621cc0058cb52ab6308438c8001000e02843c4812508a201a40628031012e02940e48015151e2aac5838c1b03ca0f1c3b5913d1dd2044c1c340158f1201a42288c211e22001c0928719000e02840628031012e02940e4800114f22a5456f801518362b9c0f2934b01ee1dac8ee837f0b21002600b87d70011005e00d8b12801321cc5238a590002001c1ae8b4f150e2c443f08008801f002c001800f008a072c00380a104b21c6400080e9080a013c100847b038e09748ba878d0356005c26a80350dfe1c0c4f3899d0181005e005800310e629146258045000e028412c8042801f06a40034009a2ce003c0664003801600143d9873f002200240018013002d000e4398a4714b23164003835d0fc22b84571800322cd004e03987190f12202c2858e9902fa1d9a004c0090015004600380e9080a0804070400d820203ca005caf30022002c4398a4718b2003452c800706ba2ba4009863722ce459488d827b027e133406f401390e6291c62c8a451896293450f8a3514b2001c1ae902b15c62bb47c18f690556192401e400b801a004caa3800d0022004c9f58f6f10e62914625800104ca584c33f91e707fe00ac21e8081096602744f3800a80272bcc5708011001a21cc5228c4b000e2ba45718aed205607f493c82b5046e05c41ff8c77017e10f400c4011801a0014aad400d801a00a45798873000e0d745228c4b149a287c5748aeb15c608540e9400d95e6004c0148873106e2914006801b004e0042014c013000a15ac41b800700360284201845d24121c7412384af2d6e007408e80a7037644341dd401d820e048c6c185dc80272b845798007024a004c014802b02920072015c873148a312c06a401d8002001c1ae817f15d1004e0148ae10002001c0388557010e00740a485c300250076000801d00562bcc4398a451896293450f8050802703dc04180130cca01d40699215024100a657080050e3621cc5228e4d001b045c000800715e62ba454a8a7915c62b7c049842502da31dc6574005800e1c6c01b8e8b251613d40068127000a3aaa00dc873148e296462c800706ba18dc2a2916701e2446c7ab84cd0199003e2a2819e8017072c0264009800e02840048721000227dc13182010ba217ac26c807b063500263908557297a27da000c12f00021dc40058009000e1c640398077023100060058009000e01bc38c802d0002551c00781188003006c000400fa3923f1c7a98040800300a43f08001001e001c1ae828d15c62b8414f86951072000a014c00100360242000c0070016000405080330e3200b40748119080a013c0688201297602a4878837700cd002e00580090051002e00d800b001e001c0198111007200fc024929f015e12ec77d403f95e602440078ae302362ba201cc0070232000400480a12136050422481cb2a8e01842f284110a5e049c26e86ff080a120424480f9021d006e00d80008017003c00480070142002c046804b00ae040c08580d90e7601b41fc840b2aca21c407c8a47149a3aac62c8a1f013257ac2bb40298b16015c010400f800e02840078be5019d00860428062801f001c0048001008e022a000c00900422a548ad800f0072008c0038001005a00240d18021005201ac5798033014221c414f8a47148a293c1c78c591896282c051803f019601b41dc87e9116e4594a7093972bb500e600087190066001c05080e9080a013c10080a9038e0dd4198402d878603b2014c0330012001c05080cf1ffa02dc05a8201266a0ee41e28ea72516170457980bd007100860398000801f0414000c055000200240d180c3000e01ac57981110052003c4388a45149e312c5058ae7004201fc065883b25490086004800100aa00cc003811900520084088808f178e357a010c02d08161044010822702ea35f405680f8811f00040048007034601ac5798235077200a408c81270086101408880331df6167c19b84a118dd01ae1e2895f1c3603b49a1402980aa002400380ef022204640258057005209443eb873b29d2102c17680f880ab023400380ff0136) (ReplayFast.packedGroup 3 0x53025e001400187710002003438c800b068621d45238c590112426c004800d000a00440038003017a1dc405080e9080a013c0e2400b8012002c0068b35000500260018771000a01a441b800b0002003439f8007002601141a1804910ea291c62c800f01ae002400a8e3f09f20fe40ae911b00f10056005828c801f001400580070026000c3b880690e324fdc51c82cb018a00c41e180ea8017001c05080050006003461080bd08a203143b8800b02122fda006c073000b001c0028003001a02e4010400d800a001c025800d009100160018007000a06443b9877b0ef206540a9810702f5))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h91 h96 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z939 91),Z3757,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R Z1716 u2 2) u50 50),Z2297⟩,⟨⟨(R Z443 u2 2),Z3098,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1842,Z2383⟩,⟨⟨Z580,Z3327,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4109,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1999 71),Z2483⟩,⟨⟨(R u71 Z727 71),Z3564,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2150,Z2665⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2845,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3791,Z978,Z978⟩,Z1751,Z2324⟩,⟨⟨(R Z473 u66 66),Z3158,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1879,Z2404⟩,⟨⟨Z622,Z3380,Z622,Z622⟩,⟨(R u91 Z1350 91),Z4127,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R Z2035 u8 8),(R u121 Z2525 121)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3620,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1512,(R (R Z2193 u44 44) u59 59),(R u114 Z2686 114)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u54 Z2875 54),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1002,Z3840,Z1002,Z1002⟩,Z1786,Z2341⟩,⟨⟨(R Z522 u67 67),(R (R Z3236 u59 59) u64 64),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1190,Z4060,Z1190,Z1190⟩,(R u6 Z1912 6),Z2425⟩,⟨⟨(R u6 Z651 6),Z3433,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,Z4145,Z1391,Z1391⟩,Z2064,Z2595⟩,⟨⟨(R u65 Z834 65),Z3663,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1571 91),(R Z2222 u123 123),Z2713⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2927 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z3878,Z1045,Z1045⟩,(R Z1825 u44 44),Z2363⟩,⟨⟨Z560,Z3301,Z560,Z560⟩,⟨(R u121 Z1249 121),(R (R Z4091 u32 32) u96 96),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),Z2462⟩,⟨⟨(R u7 Z691 7),Z3491,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1430,Z4167,Z1430,Z1430⟩,(R u121 Z2104 121),Z2630⟩,⟨⟨(R u114 Z889 114),Z3719,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u1 Z1659 1),Z2265,(R u54 Z2767 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3761,Z952,Z952⟩,Z1724,Z2302⟩,⟨⟨Z451,(R (R Z3102 u122 122) u123 123),Z451,Z451⟩,⟨(R Z1105 u118 118),Z4028,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1849,Z2387⟩,⟨⟨Z596,Z3335,Z596,Z596⟩,⟨Z1300,Z4113,Z1300,Z1300⟩,(R u71 Z2004 71),Z2487⟩,⟨⟨Z735,Z3570,Z735,Z735⟩,(R Z1478 u125 125),(R Z2164 u122 122),(R u114 Z2674 114)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2850,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z984,Z3811,Z984,Z984⟩,Z1763,(R Z2328 u125 125)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R (R Z3205 u118 118) u122 122) u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2411⟩,⟨⟨(R Z630 u69 69),Z3386,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1356 91),Z4131,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2042,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2200,Z2690⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2902,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1015,Z3860,Z1015,Z1015⟩,(R Z1796 u67 67),Z2346⟩,⟨⟨Z530,Z3247,Z530,Z530⟩,⟨(R (R Z1210 u72 72) u96 96),Z4078,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u54 (R u6 Z1921 6) 54),Z2431⟩,⟨⟨(R u70 Z664 70),Z3441,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1404 91),Z4155,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u57 Z2074 57),Z2607⟩,⟨⟨Z845,Z3684,Z845,Z845⟩,Z1576,Z2253,Z2742⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u121 Z2943 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1054 u69 69),Z3882,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1829,Z2368⟩,⟨⟨Z564,(R Z3312 u96 96),Z564,Z564⟩,⟨(R u121 (R u91 Z1257 91) 121),(R (R Z4096 u32 32) u96 96),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1971 7),Z2467⟩,⟨⟨(R u7 Z700 7),Z3509,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2112,(R Z2642 u123 123)⟩,⟨⟨Z905,Z3733,Z905,Z905⟩,(R u65 Z1675 65),Z2269,Z2806⟩⟩⟩,⟨⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨Z962,Z3767,Z962,Z962⟩,(R u114 Z1731 114),Z2307⟩,⟨⟨Z459,(R u57 Z3111 57),Z459,Z459⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,Z2392⟩,⟨⟨Z607,Z3351,Z607,Z607⟩,⟨Z1307,Z4118,Z1307,Z1307⟩,Z2017,(R u57 Z2503 57)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3593,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1486,(R Z2168 u122 122),Z2678⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2856,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z989,Z3824,Z989,Z989⟩,Z1773,Z2332⟩,⟨⟨Z504,(R (R Z3210 u118 118) u122 122),Z504,Z504⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,Z2415⟩,⟨⟨(R u6 Z635 6),Z3408,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4136,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2049,(R u114 Z2583 114)⟩,⟨⟨(R u1 Z808 1),Z3645,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2207,Z2698⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z2907 u118 118),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z3864,Z1031,Z1031⟩,Z1800,Z2354⟩,⟨⟨(R Z551 u44 44),(R Z3262 u123 123),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1216,Z4082,Z1216,Z1216⟩,(R u70 Z1935 70),Z2437⟩,⟨⟨(R u70 Z673 70),Z3454,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1411 91),Z4159,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u57 Z2081 57),(R Z2618 u59 59)⟩,⟨⟨Z873,Z3707,Z873,Z873⟩,Z1640,Z2257,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z425,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3886,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1834,Z2374⟩,⟨⟨Z569,(R Z3316 u96 96),Z569,Z569⟩,⟨Z1269,(R (R Z4100 u32 32) u96 96),Z1269,Z1269⟩,(R u7 Z1977 7),Z2472⟩,⟨⟨(R u7 Z706 7),Z3519,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1453,Z2135,Z2647⟩,⟨⟨Z925,Z3741,Z925,Z925⟩,(R u65 Z1682 65),Z2273,Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2840,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z973,Z3784,Z973,Z973⟩,Z1746,Z2315⟩,⟨⟨(R Z468 u66 66),(R u57 Z3118 57),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2396⟩,⟨⟨Z613,Z3373,Z613,Z613⟩,⟨(R Z1318 u122 122),Z4122,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2025,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z772,Z3606,Z772,Z772⟩,Z1491,Z2183,Z2682⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u54 Z2860 54),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z995,Z3833,Z995,Z995⟩,Z1778,Z2336⟩,⟨⟨(R u91 Z512 91),(R (R Z3232 u59 59) u64 64),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1176,Z4055,Z1176,Z1176⟩,(R Z1902 u69 69),Z2420⟩,⟨⟨(R u6 Z644 6),Z3417,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4141,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R Z2060 u72 72),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3654,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R Z2217 u123 123),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2923 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3874,Z1037,Z1037⟩,(R Z1820 u44 44),Z2359⟩,⟨⟨Z555,Z3293,Z555,Z555⟩,⟨(R u57 Z1234 57),Z4087,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3470,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4163,Z1421,Z1421⟩,(R u121 Z2096 121),Z2623⟩,⟨⟨(R u114 Z880 114),Z3713,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u1 Z1650 1),Z2261,(R u54 Z2756 54)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3077 u44 44) u59 59) u64 64),Z434,Z434⟩,⟨(R u54 (R u6 Z1076 6) 54),(R (R Z4019 u32 32) u96 96),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1838,Z2379⟩,⟨⟨Z576,Z3320,Z576,Z576⟩,⟨Z1281,Z4104,Z1281,Z1281⟩,(R u71 Z1991 71),Z2478⟩,⟨⟨(R u71 Z720 71),Z3546,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,(R Z2142 u58 58),Z2655⟩,⟨⟨Z931,Z3750,Z931,Z931⟩,Z1693,Z2277,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z942 91),Z3758,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R Z1718 u2 2) u50 50),Z2299⟩,⟨⟨(R Z446 u2 2),(R (R Z3099 u122 122) u123 123),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1095 70),Z4024,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2384⟩,⟨⟨Z586,Z3328,Z586,Z586⟩,⟨(R Z1294 u58 58),Z4110,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2000 71),Z2484⟩,⟨⟨(R u71 Z729 71),Z3566,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2154,Z2666⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2846,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3799,Z979,Z979⟩,Z1752,(R Z2325 u125 125)⟩,⟨⟨Z474,(R u54 Z3178 54),Z474,Z474⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2406⟩,⟨⟨Z625,Z3382,Z625,Z625⟩,⟨(R u91 Z1351 91),Z4128,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2038,(R u121 Z2528 121)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3623,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1513,(R (R Z2194 u44 44) u59 59),(R u114 Z2687 114)⟩⟩,⟨⟨⟨Z368,(R Z2884 u64 64),Z368,Z368⟩,⟨Z1003,Z3854,Z1003,Z1003⟩,Z1789,Z2342⟩,⟨⟨Z527,(R Z3237 u59 59),Z527,Z527⟩,⟨Z1193,Z4061,Z1193,Z1193⟩,(R u54 (R u6 Z1915 6) 54),Z2427⟩,⟨⟨(R u6 Z653 6),Z3434,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4146,Z1395,Z1395⟩,(R u57 Z2067 57),Z2597⟩,⟨⟨(R u65 Z835 65),Z3665,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1572 91),Z2250,Z2719⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z2928 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z3879,Z1048,Z1048⟩,Z1826,Z2365⟩,⟨⟨Z561,Z3302,Z561,Z561⟩,⟨(R u121 Z1251 121),(R (R Z4092 u32 32) u96 96),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),Z2463⟩,⟨⟨(R u7 Z694 7),Z3495,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,(R u121 Z2106 121),Z2633⟩,⟨⟨(R Z892 u66 66),Z3721,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1661,Z2266,(R u54 Z2768 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,Z3762,Z953,Z953⟩,(R u114 Z1725 114),Z2303⟩,⟨⟨Z453,(R Z3104 u122 122),Z453,Z453⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,Z1850,Z2388⟩,⟨⟨Z599,Z3337,Z599,Z599⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,Z2005,Z2488⟩,⟨⟨Z739,Z3583,Z739,Z739⟩,(R Z1479 u125 125),Z2165,(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2853,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3816,Z986,Z986⟩,(R Z1768 u3 3),Z2329⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R (R Z3206 u118 118) u122 122) u125 125),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2412⟩,⟨⟨(R Z631 u69 69),Z3388,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u91 Z1360 91),Z4132,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2043,(R u114 Z2570 114)⟩,⟨⟨(R u1 Z802 1),Z3641,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2201,Z2691⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2903,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1022,Z3861,Z1022,Z1022⟩,(R Z1797 u67 67),Z2348⟩,⟨⟨Z532,(R (R Z3258 u123 123) u125 125),Z532,Z532⟩,⟨(R (R Z1213 u72 72) u96 96),Z4079,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u6 Z1923 6),Z2432⟩,⟨⟨(R u70 Z667 70),Z3443,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),Z4156,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u57 Z2076 57),Z2613⟩,⟨⟨Z847,Z3690,Z847,Z847⟩,(R u91 Z1578 91),Z2254,Z2745⟩⟩,⟨⟨⟨Z417,(R u121 Z2944 121),Z417,Z417⟩,⟨(R Z1055 u69 69),Z3883,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1830,Z2369⟩,⟨⟨Z565,(R Z3313 u96 96),Z565,Z565⟩,⟨(R u121 (R u91 Z1258 91) 121),(R (R Z4097 u32 32) u96 96),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1973 7),Z2468⟩,⟨⟨(R u7 Z701 7),Z3510,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1450,Z2117,(R Z2644 u123 123)⟩,⟨⟨Z911,Z3735,Z911,Z911⟩,(R u65 Z1676 65),Z2270,Z2807⟩⟩⟩,⟨⟨⟨⟨Z161,Z2837,Z161,Z161⟩,⟨Z966,Z3769,Z966,Z966⟩,(R u114 Z1733 114),Z2309⟩,⟨⟨Z460,(R u57 Z3112 57),Z460,Z460⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,Z2393⟩,⟨⟨Z609,Z3352,Z609,Z609⟩,⟨Z1309,Z4119,Z1309,Z1309⟩,Z2019,(R u57 Z2505 57)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3595,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1487,(R Z2169 u122 122),Z2679⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2857,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z3828,Z990,Z990⟩,Z1774,Z2333⟩,⟨⟨(R u91 Z506 91),Z3211,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,Z1895,Z2416⟩,⟨⟨(R u6 Z638 6),Z3410,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4137,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2051,(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3651,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),Z2209,Z2700⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z2908 u118 118),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3866,Z1032,Z1032⟩,Z1802,Z2356⟩,⟨⟨(R Z552 u44 44),(R (R Z3263 u123 123) u125 125),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1223 57),Z4084,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2439⟩,⟨⟨(R u70 Z674 70),Z3456,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1415,Z4160,Z1415,Z1415⟩,(R u57 Z2083 57),(R Z2619 u59 59)⟩,⟨⟨(R u114 Z875 114),Z3708,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u1 Z1644 1),Z2258,(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨Z428,(R (R (R Z3074 u58 58) u59 59) u64 64),Z428,Z428⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4015,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1835,Z2376⟩,⟨⟨Z572,Z3317,Z572,Z572⟩,⟨Z1270,(R (R Z4101 u32 32) u96 96),Z1270,Z1270⟩,(R u7 Z1978 7),Z2473⟩,⟨⟨Z709,Z3521,Z709,Z709⟩,Z1454,(R (R Z2138 u44 44) u58 58),Z2652⟩,⟨⟨(R u91 Z926 91),Z3742,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1684 65),Z2274,Z2812⟩⟩⟩,⟨⟨⟨⟨Z187,Z2841,Z187,Z187⟩,⟨Z975,Z3786,Z975,Z975⟩,Z1747,Z2317⟩,⟨⟨(R Z469 u66 66),(R u57 Z3122 57),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2398⟩,⟨⟨Z616,Z3375,Z616,Z616⟩,⟨(R Z1319 u122 122),Z4123,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2028,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z778,Z3608,Z778,Z778⟩,Z1499,Z2185,Z2683⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u54 Z2862 54),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3835,Z998,Z998⟩,Z1780,Z2337⟩,⟨⟨Z513,(R (R Z3233 u59 59) u64 64),Z513,Z513⟩,⟨(R (R Z1184 u8 8) u32 32),Z4057,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R Z1904 u69 69),Z2421⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4142,Z1375,Z1375⟩,(R Z2061 u72 72),(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u65 Z828 65),Z3656,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,(R Z2219 u123 123),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2924 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,(R Z1821 u44 44),Z2360⟩,⟨⟨Z556,Z3295,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4088,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),(R Z2459 u64 64)⟩,⟨⟨Z682,Z3471,Z682,Z682⟩,⟨(R Z1427 u96 96),Z4164,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u121 Z2098 121),Z2624⟩,⟨⟨Z882,Z3715,Z882,Z882⟩,(R u1 Z1653 1),Z2262,(R u54 Z2757 54)⟩⟩,⟨⟨⟨Z437,Z3095,Z437,Z437⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4020,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1839,Z2380⟩,⟨⟨Z577,Z3321,Z577,Z577⟩,⟨Z1286,Z4105,Z1286,Z1286⟩,(R u71 Z1993 71),Z2480⟩,⟨⟨(R u71 Z721 71),Z3550,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R (R Z2143 u44 44) u58 58),Z2656⟩,⟨⟨(R u91 Z933 91),Z3752,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1695,Z2278,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z947 u67 67),Z3759,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1721,Z2300⟩,⟨⟨Z448,(R (R Z3100 u122 122) u123 123),Z448,Z448⟩,⟨(R u70 Z1097 70),Z4026,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,Z2385⟩,⟨⟨Z590,Z3331,Z590,Z590⟩,⟨(R Z1295 u58 58),Z4111,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2002 71),Z2485⟩,⟨⟨(R u71 Z730 71),Z3568,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2158,Z2667⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2847,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3803,Z980,Z980⟩,Z1754,(R Z2326 u125 125)⟩,⟨⟨Z478,(R (R Z3181 u58 58) u64 64),Z478,Z478⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,Z2409⟩,⟨⟨(R Z627 u69 69),Z3384,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1353 91),Z4129,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2039,(R u121 Z2529 121)⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,Z1514,(R (R Z2195 u44 44) u59 59),(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2890,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3858,Z1004,Z1004⟩,(R Z1794 u67 67),Z2343⟩,⟨⟨Z528,Z3245,Z528,Z528⟩,⟨Z1196,Z4062,Z1196,Z1196⟩,(R u6 Z1918 6),Z2429⟩,⟨⟨Z656,Z3437,Z656,Z656⟩,⟨(R (R Z1400 u27 27) u32 32),Z4153,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u57 Z2070 57),Z2600⟩,⟨⟨(R u65 Z837 65),Z3666,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u91 Z1573 91),Z2251,Z2726⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z3880,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1827,Z2366⟩,⟨⟨Z562,Z3304,Z562,Z562⟩,⟨(R u121 Z1252 121),(R (R Z4093 u32 32) u96 96),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1967 7),Z2464⟩,⟨⟨(R u7 Z695 7),Z3501,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1434,(R u121 Z2107 121),Z2639⟩,⟨⟨Z898,Z3722,Z898,Z898⟩,(R u65 Z1670 65),Z2267,(R u54 (R Z2776 u50 50) 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2834,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,Z3763,Z957,Z957⟩,(R u114 Z1727 114),Z2304⟩,⟨⟨Z454,(R u57 Z3106 57),Z454,Z454⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,Z2389⟩,⟨⟨(R Z601 u5 5),Z3339,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,Z4115,Z1303,Z1303⟩,Z2011,(R u57 Z2499 57)⟩,⟨⟨Z746,Z3589,Z746,Z746⟩,(R Z1480 u125 125),(R Z2166 u122 122),(R u114 Z2676 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2854,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3817,Z987,Z987⟩,(R Z1769 u3 3),Z2330⟩,⟨⟨Z501,(R (R Z3207 u122 122) u125 125),Z501,Z501⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2413⟩,⟨⟨(R Z632 u69 69),Z3390,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u91 Z1362 91),Z4134,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2045,(R u114 Z2571 114)⟩,⟨⟨(R u1 Z804 1),Z3642,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2203,Z2692⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2904,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z3862,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1798 u67 67),Z2351⟩,⟨⟨Z538,(R (R Z3259 u123 123) u125 125),Z538,Z538⟩,⟨(R (R Z1214 u72 72) u96 96),Z4080,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u54 (R u6 Z1924 6) 54),Z2433⟩,⟨⟨(R u70 Z668 70),Z3445,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1409 91),Z4157,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u57 Z2078 57),(R Z2615 u59 59)⟩,⟨⟨Z856,Z3696,Z856,Z856⟩,(R u91 Z1579 91),Z2255,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨Z421,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z421,Z421⟩,⟨(R Z1056 u69 69),Z3884,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1832,Z2371⟩,⟨⟨Z567,(R Z3314 u96 96),Z567,Z567⟩,⟨(R u121 Z1260 121),(R (R Z4098 u32 32) u96 96),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1974 7),Z2469⟩,⟨⟨(R u7 Z703 7),Z3512,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1451,Z2122,(R Z2645 u123 123)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3737,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1679 65),Z2271,Z2808⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2838,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z968,Z3771,Z968,Z968⟩,(R u114 Z1736 114),Z2311⟩,⟨⟨Z463,(R u57 Z3116 57),Z463,Z463⟩,⟨(R u7 Z1124 7),(R (R Z4035 u32 32) u96 96),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1863,Z2394⟩,⟨⟨Z610,Z3353,Z610,Z610⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,Z2022,(R u57 Z2506 57)⟩,⟨⟨Z766,Z3596,Z766,Z766⟩,Z1488,Z2170,Z2680⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2858,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3829,Z992,Z992⟩,Z1775,Z2334⟩,⟨⟨Z507,Z3227,Z507,Z507⟩,⟨Z1163,Z4053,Z1163,Z1163⟩,(R Z1900 u69 69),Z2418⟩,⟨⟨(R u6 Z641 6),Z3413,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4138,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2054,(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1531 u96 96),Z2211,(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z2909 u118 118),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3868,Z1034,Z1034⟩,Z1806,Z2357⟩,⟨⟨(R Z553 u44 44),Z3291,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1225 57),Z4085,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),Z2450⟩,⟨⟨(R u70 Z676 70),Z3463,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4161,Z1416,Z1416⟩,Z2086,(R Z2620 u59 59)⟩,⟨⟨Z876,Z3710,Z876,Z876⟩,(R u1 Z1647 1),Z2259,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z431,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z431,Z431⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2377⟩,⟨⟨Z574,Z3318,Z574,Z574⟩,⟨Z1272,Z4102,Z1272,Z1272⟩,Z1979,Z2475⟩,⟨⟨(R u71 Z714 71),Z3524,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R (R Z2140 u44 44) u58 58),Z2653⟩,⟨⟨Z928,Z3746,Z928,Z928⟩,(R u65 Z1685 65),Z2275,Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2843,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z976,Z3787,Z976,Z976⟩,Z1748,Z2320⟩,⟨⟨(R Z471 u66 66),(R u57 Z3123 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2399⟩,⟨⟨Z618,Z3376,Z618,Z618⟩,⟨(R Z1320 u122 122),Z4124,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2033 u8 8),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3610,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1500,Z2188,(R u114 Z2684 114)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u54 Z2863 54),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3837,Z999,Z999⟩,Z1783,Z2339⟩,⟨⟨(R u91 Z516 91),(R (R Z3234 u59 59) u64 64),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R Z1187 u8 8) u32 32),Z4058,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1905,Z2422⟩,⟨⟨(R u6 Z648 6),Z3425,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4143,Z1389,Z1389⟩,(R Z2062 u72 72),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3658,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R Z2220 u123 123),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u57 Z2925 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z3876,Z1041,Z1041⟩,(R Z1823 u44 44),Z2361⟩,⟨⟨Z557,Z3296,Z557,Z557⟩,⟨(R Z1237 u27 27),Z4089,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1952 u118 118),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z686,Z3472,Z686,Z686⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R u121 Z2100 121),Z2626⟩,⟨⟨(R u114 Z884 114),Z3716,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u1 Z1655 1),Z2263,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z440,Z3096,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1840,Z2381⟩,⟨⟨Z578,Z3322,Z578,Z578⟩,⟨(R Z1291 u58 58),Z4107,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1994 71),Z2481⟩,⟨⟨(R u71 Z723 71),Z3560,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2145,Z2657⟩,⟨⟨(R u91 Z935 91),Z3754,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1698,Z2280,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2824,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z951,Z3760,Z951,Z951⟩,(R u114 Z1722 114),Z2301⟩,⟨⟨Z450,(R (R Z3101 u122 122) u123 123),Z450,Z450⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1848,Z2386⟩,⟨⟨Z592,Z3333,Z592,Z592⟩,⟨Z1297,Z4112,Z1297,Z1297⟩,(R u71 Z2003 71),Z2486⟩,⟨⟨(R u71 Z732 71),Z3569,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2161,(R Z2668 u50 50)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2849,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3806,Z981,Z981⟩,Z1760,(R Z2327 u125 125)⟩,⟨⟨Z481,Z3200,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,Z2410⟩,⟨⟨(R Z628 u69 69),Z3385,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1354 91),Z4130,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2040,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2198,(R u114 Z2689 114)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2893,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z3859,Z1013,Z1013⟩,(R Z1795 u67 67),Z2345⟩,⟨⟨Z529,Z3246,Z529,Z529⟩,⟨Z1202,(R (R Z4077 u32 32) u96 96),Z1202,Z1202⟩,(R u6 Z1920 6),Z2430⟩,⟨⟨(R u70 Z661 70),Z3439,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1403 91),Z4154,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u57 Z2072 57),Z2606⟩,⟨⟨Z840,Z3670,Z840,Z840⟩,Z1575,Z2252,Z2739⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 Z2942 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z3881,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1828,Z2367⟩,⟨⟨Z563,Z3307,Z563,Z563⟩,⟨(R u121 (R u91 Z1255 91) 121),(R (R Z4094 u32 32) u96 96),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1968 7),Z2466⟩,⟨⟨(R u7 Z697 7),Z3505,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1439,(R u121 Z2109 121),(R Z2641 u123 123)⟩,⟨⟨Z902,Z3724,Z902,Z902⟩,(R u65 Z1673 65),Z2268,(R u54 (R Z2778 u50 50) 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2835,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z959,Z3765,Z959,Z959⟩,Z1730,Z2306⟩,⟨⟨Z457,(R u57 Z3110 57),Z457,Z457⟩,⟨(R u7 Z1118 7),Z4031,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2390⟩,⟨⟨(R Z602 u5 5),Z3341,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,Z2016,(R u57 Z2502 57)⟩,⟨⟨Z752,Z3591,Z752,Z752⟩,Z1481,(R Z2167 u122 122),(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2855,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3823,Z988,Z988⟩,(R Z1772 u3 3),Z2331⟩,⟨⟨(R u91 Z503 91),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1155 71),(R (R Z4050 u32 32) u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2414⟩,⟨⟨Z633,Z3403,Z633,Z633⟩,⟨(R u91 Z1365 91),Z4135,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2048,(R u114 Z2577 114)⟩,⟨⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2205,Z2693⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z2906 u118 118),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3863,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2353⟩,⟨⟨(R Z550 u44 44),(R (R Z3260 u123 123) u125 125),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1215 u72 72) u96 96),Z4081,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u54 (R u6 Z1925 6) 54),Z2435⟩,⟨⟨(R u70 Z670 70),Z3446,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1410 91),Z4158,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2080 57),(R Z2616 u59 59)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z3699,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R Z1584 u96 96),Z2256,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨Z424,Z3052,Z424,Z424⟩,⟨Z1057,Z3885,Z1057,Z1057⟩,Z1833,Z2372⟩,⟨⟨Z568,(R Z3315 u96 96),Z568,Z568⟩,⟨(R u121 Z1261 121),(R (R Z4099 u32 32) u96 96),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1976 7),Z2471⟩,⟨⟨(R u7 Z704 7),Z3517,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1452,Z2124,(R Z2646 u123 123)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3739,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1681 65),Z2272,Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2839,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z972,Z3773,Z972,Z972⟩,(R Z1741 u66 66),Z2313⟩,⟨⟨Z466,(R u57 Z3117 57),Z466,Z466⟩,⟨(R u7 Z1126 7),Z4036,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2395⟩,⟨⟨Z612,Z3372,Z612,Z612⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2023,(R Z2511 u50 50)⟩,⟨⟨Z769,Z3602,Z769,Z769⟩,Z1490,Z2181,Z2681⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2859,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z3830,Z993,Z993⟩,Z1777,Z2335⟩,⟨⟨(R u91 Z510 91),Z3231,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,(R Z1901 u69 69),Z2419⟩,⟨⟨(R u6 Z642 6),Z3415,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4139,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R Z2059 u72 72),(R (R u114 Z2590 114) u118 118)⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u96 96),Z2214,(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z391,(R Z2911 u118 118),Z391,Z391⟩,⟨Z1035,Z3873,Z1035,Z1035⟩,Z1811,Z2358⟩,⟨⟨Z554,Z3292,Z554,Z554⟩,⟨(R u57 Z1226 57),Z4086,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3469,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,Z4162,Z1417,Z1417⟩,(R u121 Z2093 121),Z2621⟩,⟨⟨(R u114 Z878 114),Z3712,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u1 Z1649 1),Z2260,(R u54 Z2755 54)⟩⟩,⟨⟨⟨Z433,(R (R (R Z3076 u44 44) u58 58) u59 59),Z433,Z433⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4018,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1837,Z2378⟩,⟨⟨Z575,Z3319,Z575,Z575⟩,⟨Z1275,Z4103,Z1275,Z1275⟩,(R u71 Z1988 71),Z2477⟩,⟨⟨(R u71 Z717 71),Z3545,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R (R Z2141 u44 44) u58 58),Z2654⟩,⟨⟨(R u91 Z929 91),Z3749,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1687,Z2276,Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2844,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z977,Z3789,Z977,Z977⟩,Z1749,(R Z2323 u125 125)⟩,⟨⟨(R Z472 u66 66),(R u57 Z3124 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2401⟩,⟨⟨Z619,Z3378,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4126,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2034 u8 8),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3613,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1502 u32 32),(R (R Z2191 u44 44) u59 59),(R u114 Z2685 114)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u54 Z2871 54),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3839,Z1001,Z1001⟩,Z1784,Z2340⟩,⟨⟨(R u91 Z519 91),(R Z3235 u64 64),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R (R Z1189 u8 8) u32 32),Z4059,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R u6 Z1909 6),Z2424⟩,⟨⟨(R u6 Z650 6),Z3427,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4144,Z1390,Z1390⟩,(R Z2063 u72 72),Z2594⟩,⟨⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1555 u27 27) u32 32),(R Z2221 u123 123),Z2712⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u57 Z2926 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z3877,Z1043,Z1043⟩,(R Z1824 u44 44),Z2362⟩,⟨⟨Z559,Z3298,Z559,Z559⟩,⟨(R u121 (R u91 Z1246 91) 121),(R (R Z4090 u32 32) u96 96),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1958,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3488,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1429,Z4166,Z1429,Z1429⟩,(R u121 Z2102 121),Z2627⟩,⟨⟨(R u114 Z886 114),Z3718,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u1 Z1656 1),Z2264,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3097,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2382⟩,⟨⟨Z579,Z3323,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4108,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1997 71),Z2482⟩,⟨⟨(R u71 Z726 71),Z3563,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2148,Z2664⟩,⟨⟨Z937,Z3756,Z937,Z937⟩,Z1704,Z2283,Z2819⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
