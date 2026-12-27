import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 3288703013) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 954862087519248530) (lf 139650057355316) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363446580124630417428) (lf 16040845519) (lf 140203773485231)) (node (node (lf 14832607389) (lf 1884262) (lf 14832607389) (lf 14832607389)) (lf 104466155389082) (lf 119311441764553) (lf 1157564758855778496)) (node (lf 125905424130211) (lf 35738356260897) (lf 69825364418639) (lf 3522869))) (node (node (node (lf 147339658756124) (lf 3441021) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 1663051) (lf 1925227)) (node (node (lf 18143619768341) (lf 123158187999296) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 48933972369429) (lf 139654621610198)) (node (lf 10671579287) (lf 68723570810909) (lf 9150593986187843240136) (lf 3383707)) (node (lf 6912598055) (lf 7121298999747529801888) (lf 53332690051105) (lf 3440961))) (node (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 7315529805) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 139651399532616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 52232641470487) (lf 141304224653501)) (node (lf 123705863954589) (lf 139101174472861) (lf 68725987057749) (lf 3227925)) (node (lf 89462576903014139050622984) (lf 111063963566275) (lf 9445746397716005191888) (lf 3490133))) (node (node (node (lf 46732801187861) (lf 1376296) (lf 46732801187861) (lf 46732801187861)) (lf 105564995944616) (lf 5436465223) (lf 1135037413930598572)) (node (node (lf 6241361947) (lf 138552827412566) (lf 6241361947) (lf 6241361947)) (lf 1116994424494424216) (lf 53332287348809) (lf 17249067231)) (node (lf 3422871587) (lf 8523341883) (lf 16980353229) (lf 3227941)) (node (lf 129204361732267) (lf 125908377247941) (lf 1876069) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 1035945575865450695) (lf 15503777959)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524836) (lf 114912858317001) (lf 1144045712696787118)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 123709622509721) (lf 3195139)) (node (lf 99517413531813) (lf 11806208975238779568160) (lf 15101321431) (lf 3506487))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (lf 3154468903) (lf 13758980291) (lf 13355938164705535475786)) (node (node (lf 84628054252196339615170568) (lf 1572928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8120639541) (lf 12544200349672429731860) (lf 17249018073)) (node (lf 14966579351) (lf 106115557187757) (lf 9150593986187843141784) (lf 3195149)) (node (lf 127005338443943) (lf 9445602264933327044768) (lf 12986944728738600517664) (lf 3195205))) (node (node (node (lf 5570256915) (lf 136349643374616) (lf 5570256915) (lf 5570256915)) (lf 8781505959783715651750) (lf 14027432139) (lf 68726792429645)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 12617996333166656798742) (lf 140754468831420)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 68725718556749) (lf 3424537)) (node (lf 101716168319113) (lf 55531042054213) (lf 9445746397715736690848) (lf 3490135))) (node (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 6375989323) (lf 1957999)) (node (node (lf 4093878293) (lf 128657893703776) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 48934106505241) (lf 141304359002361)) (node (lf 11476967587) (lf 8523341855) (lf 123709890928797) (lf 3457321)) (node (lf 102816082649251) (lf 1026937276964864197) (lf 7315693605) (lf 3424613)))) (node (node (node (node (lf 145140366901257) (lf 3473785) (lf 145140366901257) (lf 145140366901257)) (lf 15906218155) (lf 40136939708425) (lf 6913040425)) (node (node (lf 10256777031044749778962) (lf 128655343566906) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 846777897163456660) (lf 123159329751244) (lf 679987)) (node (node (lf 4228112411) (lf 2064508) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 123709622493337) (lf 3285391)) (node (lf 810742502202319010) (lf 141300197744817) (lf 14967038159) (lf 3440955))) (node (node (node (lf 148439304618014) (lf 3539327) (lf 148439304618014) (lf 148439304618014)) (lf 7449468967) (lf 15772246211) (lf 13355938164155175485482)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (lf 3825541145) (lf 121510330671253) (lf 2072701)) (node (lf 53328528793625) (lf 103916399665309) (lf 14966939803) (lf 3326221)) (node (lf 126455515512999) (lf 5033730115) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 84672462880915) (lf 105564391079976) (lf 84672462880915) (lf 84672462880915)) (lf 1369129474381430828) (lf 14027432133) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 14967038103) (lf 2089087)) (node (lf 864779649745649816) (lf 1564735) (lf 12839492372788570325020) (lf 3244315)) (node (lf 828755251310133384) (lf 117111478853827) (lf 6778806339) (lf 3162463))) (node (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 14027448523) (lf 69826438324271)) (node (node (lf 10537361557) (lf 139653010145376) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 53332287332377) (lf 141304358772929)) (node (lf 29139809902627) (lf 140200686117039) (lf 139103053717661) (lf 3260715)) (node (lf 837765199746654370) (lf 47834057990211) (lf 15839568068) (lf 3178861)))) (node (node (node (node (lf 13423018121) (lf 3219847) (lf 13423018121) (lf 13423018121)) (lf 12684992677) (lf 936859236700815496) (lf 8121000009)) (node (node (lf 117657945956498) (lf 139650460008506) (lf 117657945956498) (lf 117657945956498)) (lf 1396149973103820822) (lf 5704933395) (lf 2040023)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 136904298930377) (lf 3449251)) (node (lf 1368103) (lf 106115557105825) (lf 17114587295) (lf 3309885))) (node (node (node (lf 13825851550) (lf 105563317338136) (lf 13825851550) (lf 13825851550)) (lf 12819243183) (lf 6241755211) (lf 130857723322570)) (node (node (lf 6789122479188201341064) (lf 126457259802696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 120960574849172) (lf 208915598639164)) (node (lf 53330676293657) (lf 106115557138605) (lf 14765605018) (lf 3260687)) (node (lf 2751782949) (lf 6644359235) (lf 141302345490593) (lf 3342673))) (node (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 15906480325) (lf 139104127639725)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 53332287348821) (lf 210015244501054)) (node (lf 2617548835) (lf 4362592287) (lf 15101304989) (lf 3244321)) (node (lf 58827831894059) (lf 125908377182403) (lf 6913024035) (lf 3375457))) (node (node (node (lf 117110136348821) (lf 128654940913716) (lf 117110136348821) (lf 117110136348821)) (lf 31339638464533) (lf 14966972619) (lf 140203773485287)) (node (node (lf 12684894365) (lf 136354743648356) (lf 12684894365) (lf 12684894365)) (lf 104466222637226) (lf 53332287234073) (lf 141303956119745)) (node (lf 55528894341157) (lf 1144019871287591070) (lf 69825498701911) (lf 3375413)) (node (lf 3288703019) (lf 113812943986883) (lf 129757741613220) (lf 3309935))))) (node (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (lf 7315267629) (lf 127008023060679) (lf 56631493189671)) (node (node (lf 954862087519273109) (lf 105565599039546) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 1144045712696983758)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 136903762043093) (lf 1157563659344150720)) (node (lf 99517413499043) (lf 35738356228129) (lf 69825364418591) (lf 3359031))) (node (node (node (lf 1417373) (lf 3506557) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 1486230763086635074) (lf 61030211084331)) (node (node (lf 48929945346069) (lf 125357211287616) (lf 48929945346069) (lf 48929945346069)) (lf 4362543157) (lf 51132995624981) (lf 2039929)) (node (lf 12819095707) (lf 95507501207548606221221916) (lf 8265118743802991411352) (lf 3178761)) (node (lf 10847144907794660253730) (lf 9445602264933595545776) (lf 53332690018337) (lf 3522881))) (node (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 6241755205) (lf 68726792478821)) (node (node (lf 7969822190145161560200) (lf 117661971955796) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023593) (lf 12617996333166656897094) (lf 141304224522429)) (node (lf 106113677910169) (lf 139100905971885) (lf 53332555767837) (lf 3277077)) (node (lf 97318121824421) (lf 1613893) (lf 8302034753247350751392) (lf 3359063))) (node (node (node (lf 10182836931263069331474) (lf 136350717116456) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 434227) (lf 6376005711) (lf 1067481769849749676)) (node (node (lf 2214830101) (lf 139652339056726) (lf 2214830101) (lf 2214830101)) (lf 1116998273120665752) (lf 66526963769431) (lf 17249067199)) (node (lf 6644097059) (lf 69823216705583) (lf 16980353181) (lf 3309861)) (node (lf 102815948431523) (lf 954875284611965122) (lf 6778806309) (lf 3260771)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 1035945575865442498) (lf 130857387475110)) (node (node (lf 5838675991) (lf 123157785346106) (lf 5838675991) (lf 5838675991)) (lf 103366442524820) (lf 123709085573321) (lf 1144045712428351662)) (node (node (lf 4228128799) (lf 138554169589866) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 119311441666201) (lf 3219847)) (node (lf 125905692598437) (lf 11806208975238511067168) (lf 15101321423) (lf 3522871))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 4228243499) (lf 15772262603) (lf 13355938164705535475754)) (node (node (lf 84628054252200188107210760) (lf 136352327729216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4362543145) (lf 12544182333624451366932) (lf 17249018041)) (node (lf 14966841503) (lf 106115557187741) (lf 14967087307) (lf 3244301)) (node (lf 127005338427555) (lf 9445602263833815416992) (lf 12986944728738332016672) (lf 3342661))) (node (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 13758980293) (lf 68726792429613)) (node (node (lf 10671595675) (lf 128657088397396) (lf 10671595675) (lf 10671595675)) (lf 106115288703129) (lf 12617996332616565440534) (lf 140754468700348)) (node (lf 123705863938201) (lf 9298023808194401697948) (lf 68725718556701) (lf 3490073)) (node (lf 6789194545579406164104) (lf 55531042086981) (lf 9445746396616225063072) (lf 3178845))) (node (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (lf 483379) (lf 6375989319) (lf 69826438324327)) (node (node (lf 6241361941) (lf 1835104) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 66526426882073) (lf 141304359002337)) (node (lf 11476983971) (lf 106115691405487) (lf 139103322218701) (lf 3162411)) (node (lf 129204361715875) (lf 1630279) (lf 6778560549) (lf 3424615)))) (node (node (node (node (lf 145140367032329) (lf 3506553) (lf 145140367032329) (lf 145140367032329)) (lf 11879686309) (lf 110514274869385) (lf 8121016393)) (node (node (lf 87421443301523) (lf 1523770) (lf 87421443301523) (lf 87421443301523)) (lf 4228276247) (lf 123159329751240) (lf 203416228479026)) (node (node (lf 6375596059) (lf 2080894) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 136903762026697) (lf 3326211)) (node (lf 1026915284316102818) (lf 106115557171377) (lf 17114587351) (lf 3522875))) (node (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 119307280507029) (lf 117661166649416) (lf 119307280507029) (lf 119307280507029)) (lf 8120639529) (lf 120960776315076) (lf 68726792364093)) (node (lf 53330676293663) (lf 139100906021045) (lf 14899970250) (lf 3162383)) (node (lf 126455515504802) (lf 5570601027) (lf 123710025179297) (lf 3342667))) (node (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 14832771277) (lf 130307900350669)) (node (node (lf 12550660251) (lf 139652204838996) (lf 12550660251) (lf 12550660251)) (lf 136901614280857) (lf 14430036119) (lf 69826438225983)) (node (lf 1008894837821505688) (lf 4362592315) (lf 15101305045) (lf 3277083)) (node (lf 828759099802173576) (lf 125907571876035) (lf 6778806307) (lf 3277151))) (node (node (node (lf 99516339658901) (lf 123157382692916) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 14966989007) (lf 69826438291535)) (node (node (lf 12684861595) (lf 126459138850916) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 66526426865737) (lf 141304224751841)) (node (lf 55528894275619) (lf 140200686117023) (lf 9298167940976408625308) (lf 3309867)) (node (lf 1053937981860438178) (lf 56630687883331) (lf 15839568036) (lf 3309933)))) (node (node (node (node (lf 13423149193) (lf 3375485) (lf 13423149193) (lf 13423149193)) (lf 15906218149) (lf 972888033719779464) (lf 8120999977)) (node (node (lf 117658348617879) (lf 109964048269376) (lf 117658348617879) (lf 117658348617879)) (lf 1396146674166186006) (lf 5839151171) (lf 2089191)) (node (lf 10805829783) (lf 68723839311917) (lf 123709622395033) (lf 3482023)) (node (lf 2751782947) (lf 141300197728433) (lf 9371954918370892693662) (lf 3350935))) (node (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 7315497035) (lf 130857723322538)) (node (node (lf 7969714099905612644488) (lf 1638472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 990910679573102740) (lf 1711436585126035516)) (node (lf 10625612834976808796184) (lf 106115557138589) (lf 14899822746) (lf 3293455)) (node (lf 2751782921) (lf 13356277955) (lf 141302345474265) (lf 3375445))) (node (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 97318457409704) (lf 15906611405) (lf 139104127590605)) (node (node (lf 2214830107) (lf 128657222615126) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 48934106603593) (lf 1720444884026638398)) (node (lf 2885984291) (lf 8523358271) (lf 14832804045) (lf 3277089)) (node (lf 10994520702001000833058) (lf 117111747322053) (lf 7181459523) (lf 3408225))) (node (node (node (lf 810733705035423890) (lf 1474612) (lf 810733705035423890) (lf 810733705035423890)) (lf 33538661720085) (lf 16040714443) (lf 131407411994831)) (node (node (lf 14832378013) (lf 138553766936676) (lf 14832378013) (lf 14832378013)) (lf 104466222637210) (lf 66526963769369) (lf 1157564759124410592)) (node (lf 10773348923201055662114) (lf 1144019321196232862) (lf 53332690001951) (lf 3391797)) (node (lf 3020251173) (lf 118210990497987) (lf 1892455) (lf 3482023))))) (node (node (node (node (node (lf 141841429446674) (lf 3539315) (lf 141841429446674) (lf 141841429446674)) (lf 4094009381) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 53331750395977) (lf 1144045712696983726)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 119311441764505) (lf 3162371)) (node (lf 125905692565667) (lf 35738222010401) (lf 12913153249393488019486) (lf 3408183))) (node (node (node (lf 1679517) (lf 3539325) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 31338296188951) (lf 126456722931776) (lf 31338296188951) (lf 31338296188951)) (lf 3825639465) (lf 51133264076821) (lf 8120901689)) (node (lf 14966579355) (lf 95509714830349899919622172) (lf 9150593986187843240088) (lf 3227913)) (node (lf 96218610196643) (lf 9445602264933595545760) (lf 53332555800609) (lf 3547567))) (node (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 7315497029) (lf 68726792478797)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 12617996333166656897046) (lf 139104127525053)) (node (lf 123705863954585) (lf 139100905971869) (lf 68725987057741) (lf 3162391)) (node (lf 92919941079177) (lf 46734412128323) (lf 9445746397716005191840) (lf 3408215))) (node (node (node (lf 10182981046451145187346) (lf 138549740404776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959857203) (lf 7449747535) (lf 1135037413930401964)) (node (node (lf 4093911069) (lf 125359358771296) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 53332287348761) (lf 17114718399)) (node (lf 6644129827) (lf 69823216705567) (lf 123709890928845) (lf 3162407)) (node (lf 129204227498147) (lf 1026932878649893058) (lf 59930162520133) (lf 3309923)))) (node (node (node (node (lf 13020446866) (lf 3424633) (lf 13020446866) (lf 13020446866)) (lf 11611234469) (lf 1646665) (lf 8121016421)) (node (node (lf 5838659603) (lf 125356808634426) (lf 5838659603) (lf 5838659603)) (lf 101167217803412) (lf 123709085556937) (lf 811091)) (node (node (lf 6375612447) (lf 139653681234026) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 123709622493385) (lf 3227907)) (node (lf 125906229469349) (lf 106115691389089) (lf 17114603743) (lf 3359035))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 7449468971) (lf 13893198019) (lf 13355938164705535279146)) (node (node (lf 84628054252200188107194376) (lf 138551351017536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4362543129) (lf 12544200349672429617172) (lf 16711884985)) (node (lf 8191210140627843104918) (lf 139101174472891) (lf 14967087259) (lf 3260685)) (node (lf 95668787273890) (lf 1597507) (lf 12986944727638820388896) (lf 3162439))) (node (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 14832738507) (lf 13429720636300764741676)) (node (node (lf 10537361555) (lf 1736788) (lf 10537361555) (lf 10537361555)) (lf 136902151184565) (lf 122610110881991) (lf 139104060407996)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 12839366271999003951132) (lf 3162395)) (node (lf 828759099802173604) (lf 11953940561512800755778) (lf 6913040483) (lf 3277149))) (node (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 417827) (lf 7449731143) (lf 61030076833839)) (node (node (lf 6241624093) (lf 136354475212896) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 53332287332425) (lf 141304359002305)) (node (lf 93469629776035) (lf 106115691405471) (lf 139103322218653) (lf 3195179)) (node (lf 129205167055019) (lf 47833655337027) (lf 13134568224772871192612) (lf 3457383)))) (node (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 114912455614601) (lf 8121016361)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 3422871575) (lf 5839167571) (lf 2089209)) (node (node (lf 4228112407) (lf 138555109113976) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 119311307448473) (lf 3350935)) (node (lf 1026919682362613922) (lf 106115557171361) (lf 14967038111) (lf 3178813))) (node (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 1679437) (lf 131407546245291)) (node (node (lf 119307817394327) (lf 123158724870216) (lf 119307817394327) (lf 119307817394327)) (lf 8120639513) (lf 120960776315028) (lf 208915598770268)) (node (lf 53328528777241) (lf 139100906021037) (lf 122060556288154) (lf 3211535)) (node (lf 1384489) (lf 6644342851) (lf 141302345490641) (lf 3178833))) (node (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 15906513101) (lf 130307900350637)) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (lf 106115288604825) (lf 999917878962077846) (lf 210015244632158)) (node (lf 1008911880453079196) (lf 69823350956091) (lf 15101305037) (lf 3178785)) (node (lf 828759099802157192) (lf 117111747289283) (lf 7181492323) (lf 3318163))) (node (node (node (lf 117108525703317) (lf 125356405981236) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 16040730831) (lf 69826438291503)) (node (node (lf 14832345243) (lf 128658162139236) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 66526426865689) (lf 141304224751809)) (node (lf 29140078370853) (lf 140200551866543) (lf 1826911) (lf 3178801)) (node (lf 1053944579064430763) (lf 56630687948871) (lf 15369535652) (lf 3342701)))) (node (node (node (node (lf 368669) (lf 3391869) (lf 368669) (lf 368669)) (lf 15906349229) (lf 972891882211819656) (lf 6778593321)) (node (node (lf 117658348609682) (lf 116561118134336) (lf 117658348609682) (lf 117658348609682)) (lf 1396149973103722518) (lf 5839151123) (lf 2089175)) (node (lf 12819112095) (lf 68723839311901) (lf 136904298930329) (lf 3514795)) (node (lf 6912548903) (lf 141300197728417) (lf 1843297) (lf 3375425))) (node (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 5436448837) (lf 129758144315562)) (node (node (lf 7969822190145161576596) (lf 136352864600136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638497305) (lf 1761367) (lf 1711436585126035516)) (node (lf 10625756950164884652056) (lf 139101174472885) (lf 1810525) (lf 3326223)) (node (lf 3288670245) (lf 13624713411) (lf 141302345474257) (lf 3391829))) (node (node (node (lf 46731190542357) (lf 126455112319016) (lf 46731190542357) (lf 46731190542357)) (lf 105564995961004) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 1946378261) (lf 1753174) (lf 1946378261) (lf 1946378261)) (lf 864792845361676440) (lf 66526426882133) (lf 1720444884026638398)) (node (lf 6644080675) (lf 69823350956079) (lf 16980353237) (lf 3293473)) (node (lf 10994736874783114616866) (lf 125907840344261) (lf 7181459491) (lf 3440993))) (node (node (node (lf 954848893111279762) (lf 136351522422836) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363464596172608782372) (lf 14966972615) (lf 131407411994799)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 66526426767385) (lf 1157564759124410560)) (node (lf 95119098552483) (lf 1581121) (lf 69825498701903) (lf 3424565)) (node (lf 4094009387) (lf 127007083520195) (lf 7449927751) (lf 3359091))))) (node (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 963883583378350274) (lf 16040911015)) (node (node (lf 2080579607) (lf 116560715481146) (lf 2080579607) (lf 2080579607)) (lf 103915996881045) (lf 1513254010252525640) (lf 1076488969238724782)) (node (node (lf 2214846491) (lf 1917034) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 123709622509769) (lf 3187075)) (node (lf 125906229436579) (lf 11806208975238779568176) (lf 12913288357932668928030) (lf 3424567))) (node (node (node (lf 1679533) (lf 3359103) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 13893214411) (lf 61030076801067)) (node (node (lf 84628054252200188107210772) (lf 128655746220096) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639449) (lf 12544200349672429731908) (lf 206716306915384)) (node (lf 12819095703) (lf 106115557187765) (lf 9150562459341049888920) (lf 3178765)) (node (lf 127004935774371) (lf 9445602264933595480224) (lf 12986944728738600517712) (lf 3178821))) (node (node (node (lf 5570224147) (lf 1245208) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 7315628109) (lf 68726792478765)) (node (node (lf 1270031589472165906) (lf 125358553464916) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524279021593) (lf 12617969311018801217558) (lf 140754468831452)) (node (lf 123708011454623) (lf 7084401006900703232156) (lf 68725987057693) (lf 3227927)) (node (lf 97318121808009) (lf 55531042021443) (lf 9445746397716005126304) (lf 3424599))) (node (node (node (lf 86321931657363) (lf 139649252048936) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 5302214727) (lf 1135037413527748780)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 94902964506261946789871642) (lf 66526426882121) (lf 1153061708313116862)) (node (lf 11208532131) (lf 8523341871) (lf 139103322218709) (lf 3227943)) (node (lf 129205167038635) (lf 1026937276964839618) (lf 59930162520101) (lf 3391845)))) (node (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 44535120453701) (lf 6913040457)) (node (node (lf 5838725143) (lf 126456320278586) (lf 5838725143) (lf 5838725143)) (lf 103366241058964) (lf 114912791199944) (lf 811059)) (node (node (lf 2080595991) (lf 2031736) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 136904298930389) (lf 3260675)) (node (lf 125906229502117) (lf 141300197744825) (lf 15101321375) (lf 3391803))) (node (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (lf 4228243495) (lf 15772278987) (lf 13355929156955920744490)) (node (node (lf 88520954929301) (lf 139650862661696) (lf 88520954929301) (lf 88520954929301)) (lf 8120705081) (lf 119311307415701) (lf 140754200232120)) (node (lf 1318945) (lf 103916399665325) (lf 14832722075) (lf 3293453)) (node (lf 126455112851618) (lf 4765294659) (lf 141302345490653) (lf 3342663))) (node (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 1369121227842879528) (lf 15906480331) (lf 13429788191944442740780)) (node (node (lf 12550643867) (lf 136353669906516) (lf 12550643867) (lf 12550643867)) (lf 101716973658265) (lf 14967054551) (lf 1153060608667254972)) (node (lf 123708011454617) (lf 9298023808193998979228) (lf 12839492374438441746460) (lf 3195163)) (node (lf 792726454291169416) (lf 112713432342723) (lf 7181475939) (lf 3342685))) (node (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 417811) (lf 7449862223) (lf 69826438324303)) (node (node (lf 10805813403) (lf 138553498501216) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 66526963769429) (lf 141304358969569)) (node (lf 1351717) (lf 140200686117051) (lf 139103053717709) (lf 3244331)) (node (lf 129205167022243) (lf 56630687899719) (lf 130307497435301) (lf 3391851)))) (node (node (node (node (lf 11275534473) (lf 3187075) (lf 11275534473) (lf 11275534473)) (lf 15906250925) (lf 972891882211819716) (lf 6912811049)) (node (node (lf 118208171548823) (lf 138550948364346) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103820838) (lf 5704933443) (lf 2040039)) (node (node (lf 6375596055) (lf 139654620758136) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 136903762026649) (lf 3416479)) (node (lf 1026919682631049378) (lf 141300197728441) (lf 17114587343) (lf 3277117))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 5167996997) (lf 130307900137643)) (node (node (lf 101715631349909) (lf 125357748158536) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542185) (lf 118761551593620) (lf 208915598770236)) (node (lf 53330676293661) (lf 139100906021021) (lf 14899970202) (lf 3244303)) (node (lf 26940786663461) (lf 5033746499) (lf 123710025113761) (lf 3211601))) (node (node (node (lf 46730922074131) (lf 117659019165736) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 14832738501) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 1777753) (lf 210015244632126)) (node (lf 1335331) (lf 4362592303) (lf 16980386013) (lf 3211553)) (node (lf 1400875) (lf 125907840311491) (lf 6913024067) (lf 3342687))) (node (node (node (lf 117110136316053) (lf 126455917625396) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 13893198023) (lf 13503516619794991923246)) (node (node (lf 10805813397) (lf 1867876) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 66526963769417) (lf 141304224555201)) (node (lf 55528894308389) (lf 140200551866527) (lf 53332690001999) (lf 3260721)) (node (lf 1417261) (lf 12027736546106405347394) (lf 129757741613220) (lf 3285391)))) (node (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 972891882211803272) (lf 8120770601)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 1396149972701069334) (lf 1744981) (lf 1892567)) (node (lf 14966595743) (lf 68723570810925) (lf 136903761928345) (lf 3547567)) (node (lf 6912532515) (lf 141300197630113) (lf 53332690051161) (lf 3408193))) (node (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 6241787981) (lf 130857655943338)) (node (node (lf 7969822186296669536392) (lf 138551887888456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 52232775720983) (lf 141304224653533)) (node (lf 10625756967207516225564) (lf 139101174472877) (lf 53332555767885) (lf 3178773)) (node (lf 3825541157) (lf 13624729795) (lf 141302345375905) (lf 3424597))) (node (node (node (lf 46732801155093) (lf 128654135607336) (lf 46732801155093) (lf 46732801155093)) (lf 105564995961000) (lf 1695823) (lf 1135037413930598604)) (node (node (lf 4093878299) (lf 136353804124246) (lf 4093878299) (lf 4093878299)) (lf 1116998273120764056) (lf 48934106603545) (lf 17249067247)) (node (lf 2886000675) (lf 69823350956063) (lf 14832803997) (lf 3178789)) (node (lf 102816082665643) (lf 125908377215173) (lf 106993846205060452603936802) (lf 3490145))) (node (node (node (lf 954862087250813074) (lf 138550545711156) (lf 954862087250813074) (lf 954862087250813074)) (lf 11363464596172608782356) (lf 16040714439) (lf 140203773485263)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 103366643761306) (lf 123709622509781) (lf 1157564759124213952)) (node (lf 99517145063587) (lf 35738356260921) (lf 69825498701855) (lf 3506485)) (node (lf 7315234859) (lf 118211393167559) (lf 7449927719) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf742f8466186020be4079896e8cbf197c01386608f5b205c3d64aaf84d60d841754aad804a008c3314aab8aba1b2c554c5370a660874079898d00512a9e41087dd0a8e1ae407285a8954b0da4551c5830db12a8612081f2953f15c42b780288ad715ac2b68028953b15dc2d5846109852a6e0128027068d2a6626c8a5a952f224418488a6952b0aac1358a9386a60a5a3ffc7ff0d252a460c085f2945b28b447988b70c2e216a547c215068d2a3628184b4951717342e788fe951303cc29c4733902e1cca543c3bd08651ef634987bd09852a16132827c95070d6c36d47bf901e1efa3f4c80f0fd11d26407874895030d6c1318a35054629fe410878705311e2e3d2878a94fb06340e54a1d85aa0e824d7ca1d094d1f063e089af04fd29ee1aa86d6901b022c1568a5d06b6203414c4a79860a099413f47fb85321fec14b47378e6e00c24f9c9f30b511f7e3f087de94ef05bc2fa492785420e844934a758c8217ca539c30f0d7129c6345863894df01dc0614a6d94221ae2535c6b514221b52534c9c30fb5299e131827c87030e042d447d989f61f62532c05f0501298e1ad8a0d052e29864168787901e1e1a3f5c80f0fd527be27a82c50d4d20363e487e10f111ef63e2881f0ffd1c5e3de87170fb616a21e4c49507de0f242618977094d1f6616281390d4e16a44f7880c8f870c0c35c4721811604e426287c30e421f642d44a5f940e202252ec08b0989296652c827e94b712542534a59940e1de252bc495095104c609885aa8f47155c365471f8e3e1e8a52ac5790da91aee24a8541095227dc35d41b984d606e414b4a5384d60a62528c49b0e0d293e0458a4d86a60a62525c4970932257a4cec6430d6d104614b899d0f0d02a6263841101511c2640c870892d325a40184a4984c60a624e7c05f139d291e15d8265060a09f2522c5750a6d1c9e3938020948715d42e34a4186320aec51bca370d71250e4a1880c947f125451ec05f0951259616086a68e0f1c1c4b24a3b87de130a51cc8130e3a12a251bc8210e331c6440686a6946b0c6435c47f980be09fa33bc0310cee1cec3ea87f88f63205c3d8434b877a112c1f343498696008c1a449b3868226ca519c45707cd187630e88f6946328bc32d865d12ea00a41a086ca945f1b1c364833f12e9187645d861d10c128b651688b90c3a2172516c60f0c22214a4bac56312e928ae16a814f018128a619e828a944f0aec3534a2584ae074a511c1a503a1288632085f0943f0d844fa4a1d935a202a50dc219005128661ad86d6942f26b42564a158e421f0c2614a138d6a28464d4881a941f15e4506c35b0db1282e2bc89f51413267c26147c7901e1f1a503c8290f8526e610c828c8fa71574366446584c626e2231c46308c91f4640b87d08e7b0c9c144471580621c5439e47118e721c443e98584940b0c3c1754a038f7a207c3ed4a0186661b324ffc0d5060127f619e86ca93f719cc36a49f987be17c24a0c9410ef927de4a087be93eb15e436c49f393521f624f8c243007127be38c87dc93db1dec3cf49eb8afa16ac232c4650da91dee40f877a8fcf207c3f3474b8fc21d2a4cec99d0dad27a6335860493cf15944f2c3db09651e0e3c188290f39278e38c880c8e9b205c3a649e1901a203c3d049df82560de24eec6d908de1b5a3a7c8190e9d276e413877893b3130c23686d4904f1c8441386d893af0ccc17d49d5850e17da4e9c18d0be527461f08028939f1254255476986121ae238dc71b0ed12736349877910521ff24e5c591085e14ea4e4c3d50965271e32e8028938b202c4e1c81f103927064ad8778937f26dc13e49bd886214ea4ddc5530a6d1e0638f878093730a044dbc77b0e2e26d640586a693670cfc014471d8e3a1f024d8c7c1135f1f843bf49ad903e1ef24d5c2c9031a07324d4c829104d269e0c68288934b209c39088090d4d1d9e403876693470ba43c6c7210f191c2e018870b0e69268632886c88e171c2c3a780c6933f1f1c4cec80f1059262e4c5877a93371d4c3b8c7f70ee12666132830f04f92636226898c932f17d42f9845907c526560f7863e9327173c32186289323113c1088028931f113c29c498d889e1b1a4c5c81f10151fee047808d13111fb63fd87ec9313067c0d08947928e001217bc2f70a75261e02984a8930b0bec4c1c12b0a6d260606a853692ff022c14c497792ee1f0a4bec45b0c7125ee1f788b492f31c5c3bd827e92ef1c843dd495d800a05e44ae49758ac200a24b9c375060125c619b895692df18ec31f821d12db113c014496b848605b24b4c73512cf0084385872892cb1c140024963886218f24b0c06112bf00144aec0210e0a205c393495b90521e0a4acc21105f1255e32c86570051255621789538b2e14ca4a8c32705f5253e1b086d6929b0c6435b494b87f2252621683c0928f00c438488190e69251639a803092871ad44a0c719104124fe353893d855e22a249dc071096d24e61ef88b4926f05fc146493580ee12da499c91d0d4d24c615786a6925f0f7c496c18d0be9249e492892705660abc0c688509257135c48e84b307be24a649488d509ee22ca494c4e309ce22d2493c2a10512249615482af10d5248e487892191ee1834480491f91ae138c472491d923a247c46184e31189247e27784dd11a9247646788df09b223b248dc0f10051) (q (ReplayFast.packedGroup 6 0x2cf6418871f10561e3c416877d04ca0d5418282eb05d209fc1c3803f018e088c59e4aab972a2aac48c891510ca2d842bc8b93972623825d5c27f01ba0baa21dc62b087618c25b0c865122a0afc5b08ba6975300fc0634ba78d4e185427189030d3e23825c9c6150d3e240a555c2e51556219c46989170aba1b2c3638aa9043a186c47e8a310ca22e4c1a34aab9556233258fcad711852aae4308aab057e243a555c8610aba1b1c58f8ba70aea2aaa5d3c8610db20d54454890f174b186c5d1ca3111ed2c7e2ae86cb060609944168b690efa2e7c4558a85146205dc47c4341868226cc4c684590a722c7c25c4b9f8efa278c13f86a700a6135c25a4b95972a24645cf857917431a644704b9f973621925cec69712052da6418871f10561e3c416877d04ca0d541828b6897371a5c5b68902972b2e544664b99845a1c2a5cbc5790d32230a554c6cb15521b1a5aacb4d0ac2158c5aa4b9585ca2a262ae86cb0d8e08745558a890ca2196c0148b9381e603f429c84b9172311e45434b8f97160baa544c55d0d961b1c10e8aab151203f4014898d0a722c7e0268b1e951308742ae84b50972144c22c83e500520ef45444a3994721a9a5c6c6150d3e239a5c5c79310612e262a1853f12cd2e1e15f8b7784ca2dda56bc61515ad292e0b88175149527064e087f6970b0f0c2fa4a3d89e228f25c1c50509652e0624285a696ff05bc2f94b7d948e06f41c34b7b857e1a9a5bcc5f50be2086c0c84b77861605d413e4b5389b21254416882f0f7e1f1c5a9873a942b28544044a77878629da5bacb75118a136c45a4b7589b213844584b7393ea2c2c5b8c71f10612db658d8361054a06745b64b6f8f0e2cda5b6ca61166d2dae16c86ae96d309fc1758b0b0712036c01f8107018e01943a0875096cf0d8414c4b658baa19ac3d2882b0da92d8e3538b6190122d7e4d48b1a923f0afc48f4b5d84d62d125adc7410e552d661a988ae96af2d342b8856f16ab255c4d986c896a71f7c2618b4b0b4d00161e680050f552d2e1dc84610952129c02c840f087a2d2a5a8c2650f492d3e3868750969b1b1c365834112ad2d2e1e687a70f5a1c1c2ec83f696931d1c39b4b4796362d163d2882a968704ec389875a88cf119c1fb80050f5d2d0629f8b3f8796129a59ec74f128927ae2d489eb0a7e25a259dcb3b05860aec4274b3b90a20afc4354b3985660aa442747f7860a1fda59bc26b052d11ce239847d08392cd60f78660923f1a9c48f861b10b2138c42b4b3380f20cec1454b3181161322597c2b5056620ca596c4b1077a14e2595c85909ee214a594c241048a05b2593c03708f218fc3f081f0964b11f423c83c0964704a404d4b2188e6124a58ecb1b16392c7e09280d6963b28344414643920e190c47b4b1b86c21b62586c4810d16203e019859a89f313e440784f709fa2102407c8b509f620ea27cc8ed109213e445e4805901e2012414c2ab055a20ca40fc8e509f6210a407c80f11aa13ac4204819896e03fc259481784b6085c105863a901f138c27d883e900f0ef41ea88028fff001c3ff480591da237c2728848900718e43f086668fab05a43ea480182ee26623ffc0710ffb0a34145821903251fde13282b702ee09f23f2c43107811f8631c82110c7d1f5610681908d77136435d43c989b60f223cdc235161900863cd8020800b1e6c00240318faa00c23aec7d50eb9177e3fb85de8e5b1fdc39647138fee1c4a387c7f70e1d1dde3fb87768e1b201c3864761900e1d823a3c8070e8d1d0640387408e4b201c392476d90321db23b5c8170ed51d9640b87648e8b205c3a2473b901e1cea3d2c81f0ffd1e3e40f878e8e7320a439c47938f4a1e4a3e4c7e10f911a4e40286928fc7200c349473b90021a4a39cc7fd0d25177e3f185de8e631f942ef40318e7600c2396c7390061008639880208e571cac01047138e5a0082002c71300091c3e38780048e1b1c340024b198c2a21840c6861311760f7c2fa4933926623b2495c6a3125527a62ea89e8962f0b6c5644abf85b62afa513c4e3144d2b161068ac495971bd45654b15859a1cf24d3c2c9134d2a1e2258a86962705fc0c481f2962317342eb85d90e0b00140bd8705102e1d7a587c4eb14b92c36105825c961704e415c8388961300540604b07885e18f2293c5c70b82053c2934b05885e18e2581c42f09052c06153897e903b20743534aff86ce1b5a57ec01501852bee4d28a5495f318dc29c4af784fa1df6407877c95c3062c2f947ef903e1fba39ac0ef07491ca6571866f00621cd440c872915c2191c322802095eb033c17d4af387ba17e2578c6530c72112c2f8481d903a202a577c0f505f52bb609282fa95d7255c3644ae983ce0be2399c73300612b9e10881f295cb081c13e4ae38a8e0c8435c4ae18d6e1ad4190831f0a8a008256fc23304620a5a56ec36915b715fc36c405b80b60c8413f4ad981d609fa388c71100612b5e34f88c88e5f00843ea872e95ab03fc2e14ad393861f12384c70900092b460f682f8959f0c0c17c4acd8d2229723d4c8190f512b2e19686c89593147c3574ac78cd21b4c26483eb0c152b160b481969587005405c4ac182d60be255fc0150a3e030255ec19903992aee4cf8a5c903b207c40e86b6957312342e14ab78cd61b5255ac1ef05f12ace08c80ef02a5269e19389a69563) (ReplayFast.packedGroup 6 0x20ac3be89c30f1e2d845bb8a7305d615245d1874d0e4d2eb6132830f0e5a1ccc3a98bad14e61adc2a4854b0e4e268e5bb81ff13461de25d6c2651042206c3be878d17460baa5c6c85904ca0c3c47682bf1266202c40489c30f1e26a435b82e90dae190431181d70cd218ec474493391da216424f8b8d12651dc6132830f0a8229cc40d878d13520bac17486d70db227d4116857f176a2f3c5d68821061e0a94116877d04ca2a145bb827f174605c425087530e761dc45e8c62703b92f3e2a08a73103626a436c857d0afe1b5c18782650f1a0ba411682eb10421df43df8ba10e5a25143a980c700c20a0c254815b15752f2e0308282976b15f42bf854114e620844f18bb510c62efe59c8bcc976b150453988210efa0c3c4a2874f054a2e8e1328b6104fe01640634ba18932016425449d98b022762504c581141227ea5cdc2bf04ca0c3c405880913861dec3c78a730d6e2e1c5428b6104fe111c0b8805909461c9c395870d0e721d343b585db018e07741764aab8afa2f3a017c02f10f50d062ae86c70d960d0455443c58d961b2432e897480bb13bc39989451712017455d8a3880bb017402b8727078a1c224f6c5d30ba21c222c2c5790eed00be01788ea849b0adc182835504ca1de43bf877b0f1a26a438e879f05d60ba436b86d907120e1c089822d08de036c1268733128a1c543aa87270e9e1f5c09e80c70b0a017c26f849d14ae110c25542519692045c14c402f955600bc432891904a227b44254abb892e126438449ed93da245427883610d3223842bc8495157627d25acc733128a1cdc386872717120f124f6c05f057a13c4132896510161dec140836104f527ae0b581f084a3219415282508fef27d45d0425190ca094448a871b8d3223842bc8b9a84a313bc353880b0ef6094445683550e1f09ec523425186fa027c12881c189de1a9c405877b16ee2d8440987df101226a40b8827b17960d941b186d3038100be0178aaa890b19442f9402f805e219c3878917090a0adc38d88ae8e630c144f644858e62219c387891704ca1c6c45783050d32238c26c849513d62d845bb8a8504fe05bc0b88059090a2d643fb88fc96b317cc328890d0baa1a5c4824485860a099439d87390f221e843dd82eb026612124f5c4d9060a09943bc877f0ef6256c3c6871d0f3e0a6414b82eb02660e241c3808d0336036c1268485890a031a3bac49511c51cc6433870f122e1c6c5ac47238f82295a38dc86714622ed447e470f84ca0afc27786a7101620544d6877b0f1e186c38f8b6116ee23f451888af060a291c13f817100b212143878133018e0baa387c61b11fa28c45ac44858ea21d4c38687130a7e0f12017c861054a2e8c017837d10c21cc4487825186c200420e0c4ef17a204ec4f5401184ca13bc353880b0ef60a0402f805916ee2d8440987df101226a4408871b0f1e1b5c36c857f0afa2efc3878733128a1c8c3aa87750e4e1d3c5c4813b018e16b4177848502be004412881c0977f089c116823103820bbc063861f0ea21c940084a4b845a25a2398c37d04ca05dc0b8817517b613bc353880b1012204c4d6877b13521f7c5b08bcb04f61b4c1b2836313d62f4409d805f0e1e118c4fd866f0b4e14fc525872f0f4a12ac1da87308e1f13bc353880b135a2efa13dc4ef0d4e20244d486d90afa15fc36b880b0ef62d843c789ad02e20994387878f135a05d40b8817704ca14fc5c48a4b0e5e25143d286710cea08b439883b505d209ec255470f97b21c3c24b84a717ab0ed43d2470f8e1e1c343a98737018e2f525edca3111f12f5611682ee97a71ccc4a2872717120f2c2564bcb89de1a9c405877b16c220244d489ad0daa1b5c2bf857d06c62efe3998737128a1c9c5c483c517b21c32017cba3005e2f2c5e985750afe15f45ea88ab09de253c369861b177e1a9c405877b16c21e3c13286c90d8e0c0c29e82eb05d22e645ecc49900b228e21e2c497078a129a5ebc9e30f212f565d1802f17a615fc2be857906aa2f2c36b8265060a27b41328bd50ef2256c3c68299169201141754bd584ca2d8413f805916922f543c24b4985322b7c5a4809097ab1e3c1758b9905d12f4e5e58bb897a31d543ab873317122f3e23185a6979720b44f18bcb11562f3627786a6979720b43be88310e3e0d541828387037a2a125e4c7510ea61c343b88bb397620772017c26510c621442778355060a00bc35386d70db2202c2bf857d0ef61e3c5b0827f05d60ba402c8b98974721841528bb317462ed44304b5f96be1de25d9cbbd17652f1e1758bc5818a14da5d9c86117662f144168bb8978b1df4542830511512f0e4d48b1c976705dc5d18bb317832ef45dc4bbf91ee19744ba8aa8977b15e45dd499b818e266c0ee4bbb8d3223725dcc2e516392ece0bb8ba310621c7c4168bb311512ede0878298976b184434b8900837320b43c381b897671df43c38355060a0e1c54281b7166d2ec624b85db0e752ebe2bc8bad8d32215a4f6c05f161627b413f4b9592ae05e60f2863a805f20c438f882b0f1e20b43be830506aa2a140998179005d2cf61aa802f0db11dde24a84c482670c14099838882f30c2c132817903f6216c1748a3106aa2142017c82d0efa2d84418871f10561e3c1328355060a2cf41c382eb04fe00bc127c03f018e1d4c3bb824e96c30994186806104fd))) (q (q (ReplayFast.packedGroup 6 0x42414c4ad7905a278c56b8bbf10a92b5e5bd84ef15ad2ff648485cf11f12fee1aa8ba7860a2c2a5bec30516f9247e008882d13c6247c4328915057e2e9a48fc011123e243a5c9c2b716d1247e48f886097131a7c491491f905a278c2ae8b7b09ae13dc30d84b311760f7c47b401180222e4c477885911da2c6c605884110b223bc48f84bd0a0a2e2248fc8ef10b22fec2ae82bf09ae24ac5fe891e97f715d44778841057e09941728b7b10161dec5fd85151811302e2ba809f11da157429b8bff0972186c47283df1813187c45a4c07824a14e25c9cb931635301609d8c038e5a1d6a600c5ab087e16a25ffc0f1009a01ea5c9cb93121d1e7e132830516160bac3c7879e9733187c45d4b938af200445cc8bff172621925ffc4d70af215d413282e517122ce442b8bfb0d3e1de442e895b06c2253c2ff8296971315d415f836104ca0b945fd877912b62e225fec57504ca0b94405877b17f7157425984b50a6e14cc02980f1009a035c1de844b04fe00d4181843317f3255c366470f84ca1c3a5ccc861057e2dec404895b0af20d845c4c8dd166e1a7c58fc19d1201004600888ea80bb099413f82eb05d201640898b98802301740088b1a95b31944366470f861a2b62008c53d04ca15d4008886310aa14dc062859f0afa15fc1b086d70e1e1e444f18b390d4d1c3e17782eb03fa08b45c4894484f7111c4b3405d963609942bf857d0af20044431885509de2ce43538361129e2f644058809135a1dec4ad8b49166e2b7c02f8a3d128a0a040ac8aba80230044466890f0afa15fc02e836304f500462bc8011163e233a008c90f06c20afc2778b7b10161dec387801097ef19442fb473184ca1cc213dc05f09e20af4132896510161dec13d828080bb017c27882bd04ca25945c2880b135a1dec140817100b907060eb863a80230afc0e08010970b0afc5c24bf186221adc0ff82e897df0d941b1894496cf09ac5b3402f805e21ea5eec51517c52e7e184874982720e22385c69f10ed189e07d80c2821f043c02280c6805f244c313802f0e9221641b082a501bb09941878b2d1042206c3be878d135209fc17586d70db2277406e803f17ba044c3854b2d84ca0c3c53986b7088e268c49c80e101d60bac13f877d0f2124e62a687cf8e261f322efc8c504ca0c3c30d88e50bbe20843be89e304fe1a9c02984d70c3e24e425b45df918a0c3c30d88e504ca29cc35b853d173e1e4402480eb04fe1e0440a86a709ae187c5f188b48093111c132830f0a9a1f2c3e787cd0e9a00845bb81ff0c8e1de417680c70002000c02486150bbe1ce23a4c62704ca00bc18783610e9221545fb8bf10db220b4415877d13861e3c5398ae30d6e0bac174853d0a8a03140eb81ff0e561d043b08bf910c62cb41538832965b145c25a84b30d2e1a64596805300d614dc29c800d17de0a0a5fcc2c103fe2fec032828302b62fe25fdc001007e0a0c5fcc5e902f52fc62bc885716722fc25fbc265061e2eac5fb86d9105a20ac3be89c30f1e2a1413f8a7305d60ba40fd815b007e1514395872f0e261d843b9875302f6031c4ce802b03b92fde5d58265061e15fc2be8bf71042206c3be878d135209fc17582e90dae00fc5cc4bf78af2215c2be857f17560c3c53986b70a8a167c52586a717e31a644314a4b84ca202c404877b0f1e26a454282e90dae081c5254749854a1d225f7c47902de166c0b6803303611d265d58bb6801f2eac132830f14e61adc29e854513462fbc36c882d105620bc3a4877d0f1e1f7c13f82eb00a600fc25a84d712ce1cac5c387b70e8200b40878107001e01925f7cbef175709941878baa976f09941878bb71042206c3be878d135209fc17586d9007e15fc06387510e822fc40324bf589f625925dbc265061e29cc2a28bef0db220b4415877d0f0e1e3c1758bb7170d003e2d580ab001e121a5cbc2a504ca0c3c5cb8bab95c6208440d877d0f1a2eaa5cbc265061e2e5c36c882d10561df43c389c30f1e0a6453982eb021e15145c34bf395c6250402d4bf18afa15fc132830f17de208440d877d0f1a26a413f82eb05d21b5c02a8b9897df15f42bf8265061e29cc35b85451346259c39789450fe62fbc36b882d10561df43c78b8705d52fbe132830f0ce208b4174864d0f221df440049a384ca268a5f6c8cf057e2fb43538ad795ae24725f6c265061e202c40489c30ef61e3c4d48a7315c60bac36c85450afe2e1a5c0c54517012fae01e849d09892d0e4b38b43128906fe0df82828a07140c28b883e968715f455584630a8a2d0c2d54be98c4a07725f3c3df0bf12f9625a88ce97c70f7c2594be1950a2ddc5efc17112bd2f6e24e804509892f3e1ec84b2970f09945bb827f0e2600fc3a980c6970b26dc5c347718afa118c09d85aa8c4f00bc31388f110ce0a942a08a731042278c3be87bf061e2f345428801122e05bc47e869911c62e1454c462784ca00bc18783610ee22e34313802b0d32235424a858317b61b62313c8590c4e0a94132830f17ba2f3c36b4bdd84ca0c3c11682e90f221e4c3be8825150a200435b816f14ea2392313c62710b12f6e416882b0e76270c3c78a730d6e0ba42a4854b0c4a05940ff872f0ee60772313c2a517590076132882110361df439d878d05d60ba40b2862703ba00740ba80c700b20a0a5d6c265061e2eb44ee8bcf905a) (ReplayFast.packedGroup 6 0xbec1078300845308a40af81da95cf0bec17f823f15cd29fe1ad826314fe25325bbc68f04f92d8608f815096bf063432a865305120a34596c0fd005125760b9895c93470c7c32586b68fe7174c13387a48f1b09fc4d884a88e1f0b2c39e4623853208bc14d426980aa09a413f44a5896a12dc08089d0857f0f6c56b425189fa13a446f424d80922182116c4f500be25944c5827e83f713743bb41b982b607ec0ee417187ee131a0aec15d02f5044e5bf828280bb137424a84c514be1a9a024c24d14d2012402e836102e214742878847119a0af4089417184a20a94089c30f04ca06e4410881b0efa1e344d4899904fe2ddc17482eb0dae27740b88059022608b439b80310e1a1dcc5d941b9861e099453986b70a92152c4d1872f12ce1fcc0dc864d10021de43c689a905d20bac36b89dd022608b44a241b984ca06e43be8bb104fe01645f041b98f2220b40dc4251854a233418782650b3a2cb4410877d1795017618782650b3a0d8436c882d1056270c3c78a730d6e2fc417582a501c2111c39787f30e561df418782651002266413f864d02e200fc3868bb1127101261268a6916be0c3c132859d121e0afc30d805d09ae2dec5c2880b1012270c3bd878f135229cc35b870f088e1cbc3f9864d009206e617486230dad012640589c314e60c3c35b877b057e1c3c3c7861b06ca0d8c5cd804880bb243c15f830f04ca16741b0805d0ef21e043c689a9104a0ba417586d7045a044c5d68b2c80bb243c1b082bf061e099413f80531782233415f830f04ca09f40dc830f17d20afc132827f00b21cc436b89dd00ba29cc410878704a1017615f8b6104ca0c3c13f84a516f62f5c02e4be9857e2d842c084dd16f6202c404878f1352017436b4b5f96be09323c9c79310492d7e4878b5f057e26641b081b916352f2e13f8053178109361268860974b1c743f14b6d829e17123fcc2b90ff12d3624a8854849b2d345348b6d174a2444132859d11520c145e5851d0a1e211c466824d0e612f2e379857505ca155c2e286c70d9603e45e4c21d068d2e965d2891097572eac4a24bc18aa612d25d5c9ed0e712e9637c856b120e09941728361174a23dc2e786970d32240446e866b17562d1436b4ba58df228c25b6cb6d16992df62ee870c96db1a5c5b68900969b2df4430456b969a15b42b54ba380a612aa5becb7d1745271e32d89c69727159c25a4b7d94d22df45c98ba48ad72d34575833f867e15aa5d2c90f174a24425dec5d50f492ed601087b8973b233426e8b9c975f186c47b4bab892a0d044664b9397262e8e5cc890e972729a45c98b7c972b159c5f14b7d91520d545d188470a36243c454861b11ee0d5430a8b7d12022dec5ce84dd172a23325d1c90f0c2a24045be8b7b09d62e7634f88dc96fb243c15f880b102a1dec38f8b7c972f14345cac55317c52df64878b7d11512e4e37b89108627151c18986b8971b081c35b4a6994d221ea5c3c19d166d2dbe1de844b07c92da65ff84b8967b0d543a44b2b830a17ca1f6c3ed04952b5e28084b294d3003c4894a4b807a02424a0c505096924ce2ae84b4923f15745f1413d980604f2007c00f11d500be0b28be8803b1df413f401181c224e2007c861005e00440078361061e247c2bf857d172e1504539881b13521b5c132881b0f1a0ba411682eb10421df4018872d128a1dcc3a9801d09322aec06381711795247e36c882b138629cc3fbc54111991cc615e87f88a07250413f424b8936130a007c011177a003a0dfca7314d2169a099c27f14e6014c29e84b4801f0044017830f001e2c6c416882b0efa270c539853d04ca211c28b84b500a606fc13f400f8022127c017830f04ca0af45f98b1b105a20ac3be89c30f1e266413f8b7714e6003c35b817100a6015429e854506ca0d8c5468b870e4e0bb43b58be90f4a237424d8be0805f0044017824b10ca140c42a8baf02651c6e15c873082671bd442882a304ca0c141aa86d910561e3c17488310e3e20b43be8a85026607ec59e45038022092c5d7824b005e004443286f510a20d5436c849f05462da2125c011005e140c125871a856f1254261424b8dea2f04416882b10621e3c38f877d04ca23344548355060a0adc099838704fe2a1417582e916ee092c01f817117922e8a3cfc3550db1140e008826506c2140c3fb882d0f0e0a9414b819d1739140e1b08011093e00bc37a8503123e1b5a281c02f00221bd424f82e50cd21e7c281891f972622a2281c55d0db227d42ba85030a6614dc25a84b308960ef45ff807500d6246c06b8035001a2e54543479f805e004437a88a90aba127c5c9879f0db2031452245e98a262f8a2efc4770865037660385328023004406e8863054a23b418782650bbe0d84467854114e6206c3c689a905d60ba436b8a4b0db1177e476891f10c5037600885e910b20afc06e88c512662e341b283631735037624f82bf01ba0d942ef4a4b845a2ed22f4c2a900220c3c5db8a4b105a20ac3be89e31386266435386b702de17a43208ad710aa2cac5f3885a9497004456b836113ea1b5c36c89dd10ae15fc52586a70b3e1a7c539885d104217fc5b74a4b97560c3c40589c314e61adc2a28a4a95af00445db8ad706c22fb25dbc541179a27145394ad78022247e1b08bab093e0d845db401191d6004448f8ad7121d302634f891c977f)) (q (ReplayFast.packedGroup 6 0x33c17f4d218cd621e268fc015193d1d960958d128ebf1d943af4bb5811e1c72292c0150a490f2e0938050879315042bc83c909b21254416882b105e1efc3e389c30fbe296c52b84c30d6a1ae463283cb01d20fd43258bb49a3b0b6c57e4d1b9056253a14fc36104d60a7a68cca7b142232b268bc1a703a13456218842b019e0354014896b0019344e2c580389a2321a4687ccad1a1b28443cf4d0b84d621a2526c2a31499342660c86b49a0f14ec29980f501ad341601185729a07013c06b4d0190d620d44348cff855a0d4c5cf4cfd8c1e22ea67dc4530ae533e6238844909211f261a5853b0a6603d422b85728f13125426c87bd0d260fd41f9878b0ff5029e13184950116017c26f82a712fe1e143c489ad0e961f24254853d014d25e64bc897e99ef102c1f3c41b083a11441f34cf5802a0752654c01503a53056233883e96971a345a54049836a012253fc37d18290936368824c801f09d4007477f855a32a2342c2630efd1a0e34180370d091fd634787f480931b44024424d84ea0932007c6d1001d0f5e21283d694b30a8c53f477f854e2962233c2b90efd0ede1db8466964f120459344ff89fe2e4a679c695122500be0ff802e93d708f44f54c6b82d231aa678c32d0d9533be1ef84b899db0d8459b4ceb80a60a2a674c5411531299e1518a6699cf014c2564ce58faa0be2264c4c9133e27d203dc00700f51c662778718928713bc2a089430d4d338e187850299c3017c153827e99bf15f44fd4cdd80ee336e167828c99b314f435a4cd7861e1ada66ac18d05920a22669c1690325334628a84b4999f07bc31d4ccd800e0202665c2cf0a2a01dc57e4cc984c60a6a580c2631601331e004807a998b29b436b4cc38a821ad22d6c447088216b22c2c4d90b0933060d981ca997f039c1c44cbd84c609fa403c3d9100d32ee00380d6822b1b6408a84c499730c7465bc54b0d7132d6156805f0632098c4bc8ca8811302242c184c493b3281c4d489d89967061c1474cb18cea1b5a657c82d10561efc4e18ca1094d28861e18a20995b0c2435b4cab80fa0a3a654c35b12fd02b621885328027004c0564ca784060e1a652c0d505fd2ed65da84868f6f1edc2434ca381aa14e2650c3c314421ad264fc0c10186012c04e4c9d890e16aa64dc077096932660d381ce992f10745d9841e87af194c1eb863908fe0f0264ac33305f1324e0f7863c99170a3414480fd191532461448c8f865e0cc40144c8d851a0a242f985f501fa1164645c21d00512d7e5af85f292d718cc10d896b0cc1322617f85310c79321e17d83010202083c0144c858656033c08145238a46005c20c4c83848e0dec01a86889903116c080802898ff255c1a286ca8b4712e42f7828e8b43168c35c859f8b42167c3e645a3904220944f1871f0d4e168c1c44c7b8dae2774086822712891fd6628826d0e19193601087f50c99305e60b8536940713640308c7b1406295a61bc263186d31f613182a3052d31ee09b85430b5131e607e807a970f23645c3888884970ebc1254c7788b20f9263ac51500f531ce28a80ba98e3085412e4c6f858a04e43e64c6d8e321e82635c20d03e131a607d815294fb0b2453e4c6781fe0a2a632c5790b4d1af618c86bc92bb0f2c1e3895c9487131c23584c4814f131452180a68ad71bdc2b5426782e6099c1404c638116029a610c67d184131862c089fa98bf1bdc3d14c5d8cd61b5a62dc6690c75316628c86ae8cf319e44914c5786be25a262ac54114b5314e299822f890218e2086c10b021a1b62112c22f044905860b0815904f90896112838698a309bc24c87a492bf00f44af4c4f8d5a0a32521c12f14853136416808b0f0e0a72625c333051d312626f8a5c84030c5413e8201070d311e2a08a72988b141425b4c4389e61a9a620c24706f125ce0f68972987f0c641ad8263054620b4418877d0f0e1c7c13e8297036e2f7e18c838693c3098c1518359011e0a620bac17517bd1f3635389e10711153e38987cd0a9d30f608d809c983f307c36c4c3b938a24c23bfc31900be150413f877d104228d2054c49509be017c3e0827f0ef21dfc503874b0151140e28186b694bf19bc39947e386d20a6408b86d8810f0da404382988e3b1a9c52f84c68bd71f8c349871d0f0212ac2f58280987313743534c378b9a1ef25dbc2a9176d0ec61d88422986b023c26243238e261e5c1914c338e722022618c32705f12b6e1b28ada845b0b041164c2f89ba295a21fc43d087e296a616cc2b0712039c0718a56985703b40748a56985319a436d4c278dee1b2a612c30f1039308e1b38adf0dad30860f6863a983f27743884c1d86b60a5a2f2c9c30d6a26b43d285e5094d306e2e885d30e0d296624a84df00be296452e480d89be203251fc0c3017e046c0aa471789b204e438b8a3e98331ce440d497789b2125452e89771479305e23c8538982b15e458e4c1389fe12d2608c6550ca600a2607c08d0e1930361698c0b80ee0a2a603c3f307ea251a601c343068a00a25f9c6c90d8e17cc0808a1a97db0cd419b8a9f005211643634be99512157436586c7066a0cdc22c802897c3157c25a4bd7819e14e25e5c8210d6d1f0624a84df00be1f042554bb38776102a5d8c9050c22219a5d6c4df147d2e6e10882fe92f325e43c24b85915e0d4c44c4b7f85f60c04107834e96f7) (ReplayFast.packedGroup 6 0x14ca738c42f0b1614ca70dce1b11be233c26f88489c37386c46184eb1079077617682eb04560772737c039019a39440144e6d8632220a39ac0f30e6939ae0368dfc9cd323542a088c29ccf0d4c454404b80960032732c3531139398e17187fc9cc315044734e5f8c72090431e4e5d9636224a72dcb1b111d39660d2816c9caf21ec154827e9cab2384468887f139e212a639c9a9143d055663980bf05aa0552729c0330d15394634081e10c75393e0c482889c9b095c1d14d138b1e344a725c35b1105392644c891911020c3c1764e479aca18ea092c533024a14e2685c2631a1539166cc8933024b049406b483b907e139c41d4e4391da212427888ce987b0d8444b47ff81861ffc61e80be9c8322341aa88a29c7f225c1aa88ac9c7b22441aa88a69467154c5194d019a0221ca71dc9010cd6241a71cc2cd051538de2c584829c6b08fc11c821e9c670aa443a4e3183ce18f2717c8db0af223a2707c3790256383a716c8e110fe2c044254e2b9b9a079c31d8e298c7a10bc3454df79bee238a713c52b0c72120434548678dea28c2398c86711021cc44264e258ab200a2711c89314e621ea710c0ff02020a3a708c0351c21387e444808b106d17261c6838f0b91387644388d3049a21ba70dc4f509ba20fa70cc6ed1461385e0f28b0700713856187830910d5384e3af828a9c2300dc1bd4e0f806a048c543853a9c1b09ac6194e0b991e0a3a704c861115230fc43d4deb930237ac2994e07807211e46514e059c06244a3fbc7f70d71380e43d824d1125361e1328d869c03139c26e88b0877b112c1de83e29bff225448b824d10f92e1e5c388569bfb1d7c1474dfb912a21f413282ea9bf3225c48c824d10fd37de444824d10e137d646084db11c537ce03680509be336f44448b0f106d37be132830505d537b62ea8b4518b937ae1de800c9a43348443b4de9921621fc4708903109619ac5808a610db9379e15488809bcb0b3c1454de389da23526f0c925054622aa6efc3ef14bd035e02680d69bbb190c35b4ddb91fa230430789049bb30094013834c97632ec447e44cd899a101a6ebc643122137561218dd383d205b26e8c8c71192184442a4dcf9b621b626e6c247047e18ea6cecd9d11a5372e09581230a693726534889281af03c406b4929925222f446f84e111d9371e1328a049b8b06c40b64dc3817e030407b80808e37224c454887b11d61c6c4234dc1919a125446e4d439a8621626dfc9b30d9936f64448495110d369e6d388c69b770b2c6054d6785a2359a6dcc2d1051136de47d89030c2221926dac91911c215e44774da99b52235a6d9c8e70af223626d8c91311ba15e44754a8b92020fbc45d48f5951623d42ea88f29b5f237c2bc88ec9b5b218447b861b121d36ae36686c7065a1c026d4c57911c9369e2a088e49b4b0a2414782cf00f9368e6d18da5107a13944624da589b2137c4204da391aa230c278883e9b43033c07e82fe841308244b44d23991e348a6cfc24306f1013e090804f0139367627784dd11e216244714d9b831a0b241484d99982e2a1c29c49b7897212cc02984d7136e09fa6cbc55d078a1b1c32889c701e603f460b8539150e12e26cac3cf083211241e04d9380521d7c1c04d1782fe345a6c8c0150a36030a6c7c505193536362828c4500ee12d422b8a9f1806362e0c48290988b01dc6224d89869610626c3c30f19ae1e4e3c982ea9b0b16c42d784b28397095c0e54d83891e172a6c0c7610e5535fe2188d389afb03e40a84d7b8ed20bac5e2c53d178935e622d80289aef03fc03e4d7583a60744109825c9a5b00a41f084b284b7084c12d4c7b8a2234f425a4bdf87fe1352577c58f1a59297e24a87bc92bf08dc12d40fb88b61bd44af83a701f62564014495f88b6085c5778028870b0b5c1d183a504b203ec01443838ce2297a1c0c07305150dfe27185790a820e0c35c837f1872202440989a90fbe0e044fa437f8af20dfc1c289f313e90e0e2a085791042206c41189e313521f7c61c89f5070616a23afc33b067200a2300c5370a66033c112c42b005106de18c8225070e09f410081b703461d7c0bd427b86b618042eb895e84070c643d08821105a2f7c1c4894d146a080c63d80e704f535ce3c3873b0bae1fea574c33515d135c615a82af10712d862e58b610b8135be36486c70ade300a4afc3190546098c36b882d105620c43be878713861c7c14b8299146a2534100827f02c203ac223895e9adb0cf414486c913fa086c22d86629ad706042fa4d698dea2d5a6b3c17f051135960f580389ac7271c3664d6186560ca40144d5f8d9a357619b83350051356e36586c7066e271a6acc6d713ba19da653c209194d355e155826d033630726aac06b19a1354e1048322986712546198c389313125c24c89889aa3157c2ad80289a9f03e46054d4d8432065a6a5c5970b3200e26a4ca9f0cc9351e0c689d30bea11646454d4592260d6c4544d43833a239a6a0c9570c75340e07a8d0295db04ac5764d3f896a12e428683e49a7b15942b480289a77156c29c4d398c7a18e412081f09a6f08fc0f84d358ac2158c6018aea98ff31fc3634d338dea2d52698c3df17c617c42fa881908b634be10d80289a5b10ac0148559019614da695c181165134a62e285c70a0e123a681c1211a05349e07b81509a4b04ac09185369a47)))) (q (q (ReplayFast.packedGroup 6 0x3daa7dacfb51f213f16152887c9a0714cc681853a9f87062c10f495d80c225723c9c26b061232b41a987929f8325d435f818f0bed275625c8c5b138e27543664fbf92023ef64548a9510c123fe47f88a7152a217a7ddcad90a6e3ee610c80f300513ede2ab86eb15513c9679284b293370e1c1c48223020e266a5aac6ed16a9388e43a85cd10ed2f162e68c32940b09944e1878f1c462f14502447f88fe11ec1e0800c9f6b00d401986869e27304431985591e253ece71285369f6319fc5824faf9c4a2bbc2994f13819614d2682c0ad1a0a39be21880ad1e2635fa723ce471cde00327d6c42f0fc13eae2178802869b25bc107834c9f53047409380c09ecf023c7b34e138592384a7cecdc11f3925f6215897c9f4f09641d04fa5912632b44544fa391a223845d6887e9f430ddc226800c9e8723247308f429f3f109c29941c18612270c3c78cad05d219040e04f9d84d61e924dbc263136d3e6e7cd88b69d4b3a944854f9b91e6231c76088d69477223c44488851b7a28ea7ccc13918c53e5e16a83a89f2b0dd459a800c9f27385435b4ebd88623af262dc02318b53e461b985990dcd3e3e4708e99113e1da44444095812a00327c6c07519a13e2e4b1800c92bb01644ae434199e20d027c4c55d0d961b1c1998c0308b2113c7c3c12509713e164ab856312e21b2a7c1c4b51efe12ca7c0c2af06b21fea7bfcbff1b313df627d84f511893dee38086c69ef333e424884750c713dde43984fb10693dd643482c1106d3dce0f38ca49ee308f40b581b29edf03540064f6d8a2a12ca7b5c5610d8d2a0e2bc8a829c5301d45e042538cb21e6c1298e291a811e461aa830504ca1e4257cc0cf15f2348a69acd3518fd3da60c48028839706940e54f67855229227b2c1ef02d93d8e2aa848d0b813d8628a8c9a9ebf064c0b48f3c9ebb08fc17d4f5b83be0be27accd6106d60e9a7abc00700f9285e50b880a9eab03146f74f539ac232fa7a8c5450c921ad27a7c32f1c9d3d3635a8cd71cfd3d2e4d187269aff002c6bf4f4982fa079410f4f4785aa053c1d54f4588621f8266dc06919b53d0e447876911493d0671286009e7f10ac64943cb889a0f2c01c4f3d9a4610ac31e4f3b98ce00a2691cd2300513ce660186ca9e6f324c55a842b1ac1315e1ae8c56826300844b387b9128a121c0984f359aa21802799cc5b00513cc66478cbe9e5f300c3664f2d8e663cae2d58f298f6a121a65fc2fb05f2033c65f464b8c960c6c35b4cbf83ce00a218ec8150e3e202c4e1831d197e1ae2793c9750c0132de1908cb69dd714347754cd3841a334a62bccb918ad30ae2a58c2b0d71046608c80ef02a13c9625c851517fd3c8e1fd800c858b0b0c16288329e4301c425c4f1f9e3e063c4ba8ad89e3f0864328818718063c762158d389e3725d43664f199d0e23b278bc94f11253c562c785369e2714ec07a8c10926b135c48e893510093c4603982909e1f0acc4304ef18c821e4262dc0791de11e463c8882d05d21b5c0eb8c5a9e1b0c3c13282e89d07154c7414f0b886a00a2784ce3b0dad3c1e19489589e0b20ac4e189111e0722a44a6887a9d873b0c48b4f019aa214da4a9c0cf069d10b621689529db308647158ed915b138be19a8974904f26a44138db318ba38ba77fc30104923bf606980389df728040c789749df3323c17d4ef788620f0431c847f1d413bd664981ef02da10bc31d82450d153bce50986d69de3354425c45738a6e14cc06784290051113606a898116f60bec29d8d511c4a0404226857298eb12e463a84b29297252c0064eef86522b047574eed8b820e742e14d938596364a568cdcd15a138962aa8e249dd7154c2594ee9896612e403b85289dcf063c705442d885a0032765c42d007134160138d04916b3b2c27788b49dcb0bec17f823f03e53b8e10c834e9dc300e4069853a9dbf0d845c24edd991e3a4a76dc21504913b1e705820d1d8d3b66718852f16f53b5e6b082fc945f1bd45174ed59d563a22769c58f00713a9675288e89da3233446e8685108d3b3e19382cd1d9b0be411a83a29d9722c427b88c49d9315046864e3d9c7a1b52763cc8f05f139de1948e769d8b351436c4e7783be39da761c35b115522d627988b49d83125451d4ebf855e0acc4284ebd81ba314c72f803892ef21ec47588dd119a3aac4bb88469d77095c0d282489d7338ec36a4eb784c608b275ac5330a6e112c06780289d670d6c4534eb1995606ac01c4eaf83c605b2756c35b11493aae74b88cc9d5307bc1804ea7864e36ea752c5411195374e069858f0a6932ae6e980388e1f0c9c3878caa9d47324c0064ea18c72397c345480f806e203a74fc1251d3b36645438de3806a035a538ce5f18a629c25bacb751166378c4614e9b9cc2232274cce6911c13a5e4888e958a8223aa730ce6112053a4e147828905a601f2748ca9510a9343668687689d1f1da45088a7a952b067454a4e8d8d7238544348a3511053a2e70a8e6d10d13a26449876911513a1e2c485329d0b022c5b3483b9076094427588b29d07144464d4e3d8db238f43358e7c87270a341c9828e9a4f349c2e24e81849a21ea73fc897111615044434e7d911e0d5445241218252048273dcdaf122d048609085348eeb1dd44694e7980ea12d2629c42f18a539de12a821e845f10bc1174e75911615e44444e73961a) (q (ReplayFast.packedGroup 6 0x27dc3af85550a660ef422785f093ef0a24145818f00fa3eca3c0c49d14a11c8e0c38c8c8cd7099424a8a73195e20846e78c610f7e1cec5f78ba10bae1764384430d9d362114185ca7313ee2eb2054c4670dde342c62e859d0f8202a444b88d111c221fc42584df054e022c34a8919187a2d9c4bc878506160c344d68bad0a9f3954221854e8153237434a866b112621ec3e088cd1a160c3c682830f0f821be43c0884d0786137c02f82a7011617c439180a9182214f4460814d0a321712335c8930d2a1f04685866b092a244c502887710f20d846f64a059c760d84502894e9a0b34144234d1985ae3162335c66b11a534161b0897980be0a9c4bc466b9a1623244378fcd119619ac41e830f16020a9c3c287870ef61e3c5de882d04d22664786849b0dba056c0ec85810b06251a62ec91111ba1bbc34a8913119a31564758bc789b212542a08579195e397253fc51f1a391e0646988810f022132526ca4f152a212c43282d31a8d119e2338910939f14745e14467912622a437784670d2a273c4c38913120209ac1b08a4d0cd207043c28fbc949b0c245e349cf9b82203648089131c7629ec68c882d0c8209ac4e988fe850b017c26f87bf0efa273c53b828488cf1a5423386ef1a162034526888f1b7a220c44c886906b63052526c8a9149a315446e4a4d9c2a342c4648877120a29fc73e824d0546211452682030a3a0b6c042877d14ce09fc0b780530be602f40a58c1098ab21ec46684951a16244c1aa8c14978f29ec747882b0a7a2f1a60ac2a304061e1c39d827b18f920366858695182a223c6de8883113221a4448835b0546203260ac69510f624044898d45120e3174502ca0510552e1e68588c31112227c43888e31c2a0d4c7f782a3040620fc3c3851d170e2f0e16d86ae94ff0d5460a49979fee0ab441a480d9d02080a233c467112e240c46888ef11c222b426c84950d2a24646da8e3f0f3e282c41688bf0f0e09ac4068a951096219437f8b1688cf119c34a8dd888cf224c23388ea930f0b446a344678dde119c34a899718aa261a51dc9d310ad265e34a846714762dd437789871d2234144cb816f11d638542a08bc31d1a208440d877d11ba26a453f8a67110128ee5ba888b1cfe222444c8e8d0af220843e38a3a9dab0ef42f84c5596ea237445485410ed220843df878718aa0f0c2fa818d1f793a4668588dd1daa1254410873b0baa241a47fc7870e76175447f4b6b830e265a412c3bd1cbe31ac31e44678dde1a542338b6b104a222c73f8899111215e426c8dbd195e2c72412c69508ce209428f82d31a031bfc35748258d2a1bbc2338b6b173e368c41288d5114223c424a830906c209ac5278fb90f0a1e1c2ea89c311d23bc465648258a822f0c3b488250e3e33fa5e1c541113e22bc24a8caf143d2dae44388c511862274469835513ea20b43c38b6b05a6351c7484b6b96d6221a233c695178629a437f8b1716e22e7c6858bfb0a823a342338821104a1a343df871f147a34025e1c88b1cfe222444c8e8d0af22f0c40d4e818baa1cea4c3c8c511863fac29e898697f7385445088731ff223c25cfc841107220fc42685411fd12dc646288c3113a234c437883d06aa2fec5b889f496d7399444e883d055a2314461889d107a2e7c3c18a4e8ddf244434c86ee949b09ac1518a4c9003184443046ef91ee224c37789008f831be428e8b6a8f0309ac18782a70f811bbe67e85cd1fe61bbc37c85190d5e0a8416682d71a161a546e08e810d261e0440088608ddf1bbc47b49c18f0e09ac557873b05d2043c01781a1053d1bbe449890119fa24043778ff30a3227047fa8015196a28ce2de8a32996b14cc29b834b009e146400a8abf0b7e107a4e0c6ef1fe6146435782db05a62702377c6ef1201305618482651fdd293e13582ad149d1bbe46e86ef0b9a233460a82d11fa5305634a8cb48ddf3fcc28c88cd0d5e1bbc65a8c150a6e14ec2de8ffb8696105c1df8477081532d648988a9108e32d443d4a33883e10741dd8a329ff30d547f74ff785460a9c41c401197e200441754ff58b9a3f4a7f9c69512021a6448888931f9f3f3c4894ff18e76080a526c2030f0e29327f7c2b900be3f9e00e82029f7309ac3d287850efd376674d8fe696a32d444154bc78f1e2f1a60ac07d05160a346ec8fb8930f14dc062854111a62274732826b141e0c245c7407d809a03c403e47178d22261c14544678e2e2464457884d1102099423347179fda099460a87169fdb21c443f8fe910d51c5e4708db5115a1c5c4254c159d1a208439d8495182a227a7f5c8d111a6230c44e8fe98af234327f3c88f120624146d98d0d1149319e19d8c6690db21dc43a860f10d93f967ed890093832184449890111ee21ec45489c11f791c6e38d88cc9fc70f147b58c029fc329a44474a5f9516297a5d2cba5094d3f7e37a82cd1ad93f76472861110b13a064348e8111013f6e67e88f69983090c0d941e1958a07843cd8cc09ca700d47294fa39f46212a7ecc45b0ccd3f5e2a9850f09653f5621585550a653f4e4308f9d11521e1454a4fcf91ee1b4446e88cd11d636c47e747ff80ee0b4c28b87fe9fa3059c0064a0b87de282a7e7c3c916352d365a688569f9b0d844434d219a422202335c8cb0cd6234a7cfc5551f3d3f2e1098219074d3f2626e88cc9f8f15745544f6b8cb6) (ReplayFast.packedGroup 6 0x1bcc32886c6802315d40088e8d12220c3c3e08ed0872b0b5c35741bf8d0a2132008c68f0b1a162c2ba82750022155c37987a30d8e0c0c10e8a9b068e03e40df88c9120a22945dc824d105a1df43fc88450a3a2c5c6c141bf8baa0a14328890680231a3c2c6858b0b1e16742ba8011037e00e448288a51206088473e8d0d1a1e1b642a4854b1056270c3c78bf11e1a0d263978773005d06fe2ba859d0b1a00442c585cd0baa06fc4898bb9069220b43e3839511c20ee671f88be872b2ee441589c304ea3e4c32085f1077a3a8448343499c82235c45b86d9133e38fa0dfc5cd0aea16742c6801104ea0d24347868d0b1e14644898bb9049a20b4415877d138606fc2dc85af050a0e5445683050ff2212c16d8d1e872b09d41878f930c8217c42f983dd07a605bc0c58181050600a40068053019a040a142c5cd11ed06fe3be851904ea1abc58b82a11bda06fc1428b8711c10a166ef830f050a305441c41bf91f60c3c0df427b84f63072185c901112631740b285750616155c37986c70d960ee443389b308aa3f6c28c85cb072a1aba1dcc6f30aae1b1c365821d060609d41a380f901fa23341dc840f11b90ee66e082650d261e2c1dc8fbc85bb0b7435743b994fe3b42185cc5d02ca24442c7858b0b1a15d418583b91199103e20784db11750ee637c87c107720b5c35785b30a32006401c8257075227c40e9440f84ca297a1dcc30f04ca09d41268775139a1cc2186c017192d0c2e132859d00223bc4471889f11c234341aa83050a92152c3cf882d10561df439d89c30f1e126424b84a317e20ba4141872b02b61c320dfc8a30ff2210a008c265113a234c46883051a1a0d54687879f088e20ac4e1878f0021059662e85750f7a1a34347830b11ce232446c888f09b206fc74688a5060a1a544828e7d0f3e280c416882b0f8e1e3c2c284c305d60ba41dc8bdb021e05945a741bf8616236446488e709b2223c346857504ea398448186951fc20c340df8a731dbe208445c87bf0f8e33a420784c286171c6c746889311ba1a542e6827514d223342ba830b1dbe2b4c48888eb178e244a185c30b0cd623c462a88ee8cd70c2c4888da3122615043354ad396ea23ec6d38f9b061e2b4c35c430b91f6369c18588428e37224c34a880f0baa17342ba8b0d0e3625ec46b88db11c2282e3288485116331ac31d471b8d2a09d453485d50b9a22c438d8edf11ee09cc483471b84ea1c6c48948b184ea29a434688b10b9a15d45b88edf1bda23ac2e6868d1696246450588be96e31a3c13a8911173e2d2c5fd48b1910e227446188c511a629a45b883551dbe282c4584e8d90ce34cc47a4b4b8d1a09d426c85411d1a06fc41087bf0f8e2d2c2614ddf915a212c18286848f7b240462e8f1311ba224c46684950d2a15d413a82651bbe1ef4699873b0f4a20b43e28e3f0aea29a475c8edf11811ef62ba827514d23b7c5ba87bc9bbf099424a87a50f8a2eb23dec2650f7a377c45f4f139126317446685750d2a2374778c49516a2244a76fc51f002a11cc2cd8129023e2afa5a8cb511771306622a849092f71ac474c88e31a1a227a3dec265092a30644bd87bc9d9f15646084ecd80c2150c2544e9f9c32248a4e0c36113811ca6338872882ab00540aa4c6f8da2373a4bcc26312f1275674f89d49597157463740fb81f62b2a6c6c2cf1b192be657c802896bf1b4476243cb81aa0f2a0aac51502a9282e2708a0a946706345af4a0987ea28222ddc5bb14653b1e2ae8f249c8b0dac7664c6f9c8a3762362c4e318dd03ee36280fa9a2b18dc68a496b83de25aa501c5431405012613a80489d83163c7894e9f9f823f8a748c36b1d9d3a3e0138ec69cd700947354e8189623a7a671c26519c538a62888e289cab157c7c64e3f89b63b0270ac6811f29381e70389809a93116c6a44a318dee28c26f6c2e51dbd265e1be89969bc316347db4dd98aba12ca41dc2751bc11336351883a886f11f426643b1886e0ec2640c21d190130661328541183229ca682c2d519e9318629e8fba98bb02a44874c3d86ba19d436d4b418c1a228a412c579156d1ede01f81dc84e3017c51c40a981521edc34c82708f6f1bcc2d5c557155109c60548c3d1a6633cc1388b7518c22402139c6510be220942f94271987a02a46828d3504a609c41698c5d12ea1b0c35f828b051201a410681831f1509c60548c3d1a0a094c2068cf30d2a34cc6d188eb112624044668dc111ba22a44238db111ee173409c879f105a20bc3df87c70e761f7c5a084c304e209cc2d58a9d07e61c243db4d1d860a299a682c695015230f468281e11b91341667980a9187a3236699871b8e36224a129c6511e3e17ca0f0c1e10ca217c42f983dd031625d47dd41e185b6147c00a8b171a6631742b0856312ea1b0c35f82531e923de40f0841f069618f261ec6991879318647588931b82237445488bb06aa282a5c5c35514f62e2c6f74c3d92021a544898e3b1879317628f853319f23fea61ec893120e3c5c2ea8a0497df20b43e38bac95e71b045798c02975b368c6e088dd108e36c452e4ba7889e198a530c18f0be5294623b841c8e3722a41aa871a940b3e7441549f79fba239a3c1cba70f062c02054c69901511bbe5308b668c2f22ec30b886088cf1c8c0c681d503a2095c0d940a98dde119c05482cd18ba1be43e086af0a32))) (q (q (ReplayFast.packedGroup 6 0x6244ba87211dca280422c844f01a614cc43c800c85e31a5417846bb8eee1ef401c42f186921a8c0e0813105e207bc3e488231dea05b435d81b10486091433046bb919a19046dc82d106060a3402988eb0d762442411c6a3038204c41a482f10f9207bc0bf81831ebe348c7ec844f132a2c3430047c983de001c1998c951ace0bfc06789571d2638ac7af42f18d460704098882305e223fc144828f05a601f417f82fb03ce07b41bc87c9006a0034692868b00da25f401448ff991e0cbc21587c9001a0354474853b045e3a82178c6a303820bc40c98cd30436086471582f885e31a8c0e082d103121f2400680d511d23cf4178822f0b363a84576842b191d23a63338fd9131d0bc606a8601089a14ec178842b1e751f2621887c90cce3f6422c80ad01ba21e6592859a8f9310c45388ef71cbe389c3e44823866634d441188298d560a22411c8230326086c7158ae8904706244ba8a010cae2be21a4c69506911dae01280230cc91c866478029019e3b921a4c3490d460704098876b122623343908987104622841ad882911d1208e2bc8b5f105a1f1c71d87210af212546d1882314ba21e441c47218dfe0b4c5648b751222244c46688eb092a38ec52a85411056240448385d50b650d2609886a30382261c3b588bf1e620d444728349054223a439088cc91d323c46a18841189a31ba390c8231152136424a89130af21c844234349991e3244145818f00fa348c01480ff00da0d2429c48e585a6209245fc6530856397c7508a711c4e0f5c29d80d51d4521e626c84950af22a0c390882b0e36212a412cc8f19220a2c0c780730051208e2a08910902f194c691476b9fc60ccc3b586bd102e1afc2b189751df63a4c06a8ca513ae077c70785f8902f0ccc50089c70cb619740678d2313ae2b9c0f487a193060de235ec6511df617ca098c8dd120223ac4548695119a04c43d0881711020c6435e88210f7e1df46748a7714cd205e2a084d9092a15e46578a0c8f431a8c0e081310f422444334876b122638ec32888171daa18e240bc6510ed612142f883dd1db2357478d480d96f607ca35ec5410d7a190440b47a18f4220b434a880c902f0c642f985f1078605bc67489b114cd20364898db11a8a1b6a3d0c8a910f61a5446688eb0f8e1e1c24a84d90f4117f6067830084f7098c151827b0bf91e864898db110191dae37483c5878a3dac6ae413190f623dc09888a8826b150c09a85a8826304c446e41e199460032098c90110021a5446688eb1b62280c26c89011226205c3d087dd105a20944838cfd0d2a36c44808913187a23ac3b5840d1a8a1b6c33981e1108e04e45858c01062a04c20f0cedf03c1205e26c84950f0e1f1c406c4c307ea0fcc131835b05461fea3e1c6c71c5e1b223b5c87b0d2a1dac48847bd86ee1ef23bbc77701aa25ca3dec0d31d5200cc2cc8fa10f1710c477047778d0207b470a84310c7d1dae4758913119a23dc48083c911b91b7636c86d506a219ae3348b348bfb098c1ad82a31fe10f261e48a550af2125426c85fd186d180e1318d08869310c40f7800c815302a42c685751202244c46e88cd092a0a14398429f912621ec3358349053e24021a4c6f31fc50a7e3b580a90aea1b742c68bb910561e3c4e1868f0b16163c6f688cd053e227c47080390ed232b41848cb917e208842a4834905d10a7e2ba858d177220b43c385d50d1a162c3bb829f149a22b214fcded0aea2ee4415882d0f8e1e1c454878f13861a3c34685750ed232b4184853d0c820bac75e8ea10be60314215818f030e00a4006806d00a202142658603053d1dde453880d12151dae05485750dba2ee44168787119a1ddc44f88e11a1e2a543208a3a8dbb02a42c689128cd7240443d80a90b1a15d4466866b0aae1bcc63f88f5122638ec46e84951bda2d7436e466b91ba02a42c688cd0aea1254335868f0b9a228c47d88fd0612343468783550f3e15242a5882d1056270c3c78bf10e4e1d343b589c08cd702a42c6866a8eef1254398c26b168d1c6e2a089ad1386328467446938592351a342c18d0e4608da0e0c1c1121d0c2e4ba8536846f07540e8823703650706054857503821a14346868f1d1a0c2c47388c911b2398448184d90d2a241434989ad138617946748cc3144223ca349c82b1cb50c2e0e086851d1a244418581c10d0a21ec34a85d50b9a1c6c444888711161a4c446471b8d2a17547e788dd119a1a4c62a88f08d2702a4586880f059a1c8c5e3890d1a8e205c5938af10b361d7c095811f07411a1644988dd0d2a23ac48988cd092a09ac5a28a1e8b5f219c6998fde8383240444986930baa1734347868d015215d418586950b5e070447b8253121a38f4416868511fd07060548b0d0b9a15d446687310e36070445088af178e22b20e0c5d50d1e37b43bb88f111d223bc3cf81c110551dde00289108b5f02a4440886f0b5e29a4711887904e63b7c646400589b217642eb85cd0612150435c882110461efc3e387df19d2295c71f87770b4e00f421f80048e6325ec470471b91f623f44518ec911c91a4e44980a90d2a19ae2ba866a8d0b0b44054880f031a1c8c0d981cd18e20a22335c913140a3b122d9c9ad13861e943e187168b5f2204439887f0a823fb2185c011121d05964ad8a0713c231f4261819f180d004662e816506160044449440f8aae) (ReplayFast.packedGroup 6 0x213201dc51d0b961aac05e85f5013a05bc01d81650ef2299a1dccec5105a20ac3e389c30d6e238446883b9120511d6486890a884f3ae41f4c82b13863c0a1c2c6f31ab5029e098815112d61be405383e91bae376c47d84270a7a15546b086b5103626a47848351070a242a213c13107d2029c4b589810a6e14cc06980cf08ea01f448581310df20b5c21383270515109e00c8683084e35840148e4504b23b2c0ea817d0019109e0138427136200e41b581e91d7511d637c814f0a3a17121f4c13112d60fa4712890b05ae09640c587c1003207521f4c5370a66033c1c6c3bd029b29244b685f0814f25ac0988151029a029c47d853d0aaa38946b0838d06da0dac01c83511c563eac32086691de6376a1c6ce251ee62ad41f440a7826205440a688cd12d61be44c080ad001a28ec1a8836d06d600e42178535132a0bcc23a85c7029e0e3403e884705162374053886c94772604056800d0262233447d8f531e6e2ad422a864106060c9c776851d108e2f2c3be887b07c7098c670414d826225ac37c88bf147602b41f187fd085e123c2e3814d15911ff605689811d461ff429a4a3b917e15647128c1103ce38ac718852f8a5e3b5a4b5c13102a2297c53988fb12d6375c47a8ddb1c7635147848a3b10561ad43f7853d0a661084314890692d725ac2aa8e2503ce2a5462083791c56293468a8802952b32fc6438c810a5e18f24b5c9810a6639c430083e9007225ac56882191de929ce52f813102a22be4539800901aa11344c0853b06f2155401b843294e704c40a88a5f15f22c9c2998a73167a2a544894b3d80162daa54ac3bd12222b4c6a28a951e121904359882d0bee22a43be816f14ce21ea539c13102a2297c57c8b2714e60032593c1310a7a15542ac8e2516262b4c4894b13831e3b72569cad31a8a3c22539cdeb14e52be60988af906f2373432a8f4095f322fc098844d197e3cc423f800d1d52033c6088ee30be511fe21880ad1c4a320471843e9801a10c4056855507d2200c3f2847f08112b4e41589c31152244451a887a959329240144a959c763c1436b4a838c9217ca53bc987121529ce524857294db0c0431b85f094bf04c40a880d30a6e14ec29e85551c4a321c1de8a4911f629346eb8ddb14761ad2526ce2b03ce320417f4a498bea086c2f84a3b903626a450cc8a91c7628623e1c0d31e291e8e06985368f171e2c069844d1d5200323c5c033006a1e2a2e0cb7b1c4a3c520a8c6f30aae1e8c3e18cf1066e357422a898d0b8e17046e9851d02a123ee4818cfd11f528be122863e9443116c3324a05802a34140e98ac502ce353417c4a03854e29924f9c1b303a503ee37a80fb19e127867a18902939b033c4e0cf5d05fd26c60cb82369307107420d8451092125ee7df889292ef0a645b38e4a92e72cf441a490d85a21a12485c6171201213e15182ab109d21e61518a4890cf0de417c408381fa020a42cc8791d5a21e455b8eb29053158c4ba89c715c104c634c81308f7729b47624649843a0d3a2d7cf850f85148e53887fd0a7104c609888dc87932c4c66941318d2a148c09883c9119a23ac26c82cd0d460704193828b00a609d41be82e50b5e150452b87bf104223dc35a86491b6220842a086b90d6a13645538d528b5f04c41e485af12210f2634a852307921eec6eb88eb119a24442a088238d6a2006414881a8f7723ac46681310d46070437a8cf1145e25d410b83c912261bd467887bb01f60d4416c8bef10451eee26c86f519e214f419683a307560d44097857913e6208a1e4c6950a4604c469988eb119a2444489890111ee0f2443d45238d2a233409888670d4607042918b15031e0b34193828b1002244402988eb09b2150452b87bb105326a448985791d71200619388bf197e00a448d836d06d603fc01c87c9885e14e2291c6951202233409888670a4623ac48984d90bc238ec2bc86d5105a20ac3df89c30f9215043fb887b14ae09dc5a947c98af2125443f890b04c62d92291c695119a04c435181c1117e358443385e10a46239c43b89051d3636cc1318b5318de0d4465f452382621a8c0e088bf1ac232fc48986a3038204c41b5836d06a21f2424a852318de21cc42c8039105a098c152845f1ae5148e098852310020d4435181c1117e3d4a400c54109b212546578c6e8ffb033c60847c9922604c4291886711d6125426c85410e3615e43e287db098a130c2d48085151604bc55f89768a4704c44338910826304c446e434991ee200448041318d2a04c2178c26f0e1904c61788349026220a43e486a3038204c419987fd0a46244a3fec0070ac625d40c18e928a470d243e481310d4607041998d6713ee15e41788dd109b2002c0038a01155a3a4c0c181691a462e9c64a845908aa0d446e58379104600dc416840b0f8e1ff420b851f0a451f26178834902621f24414cdd711d623344148db70a821ad440d89a9121920a646688eb11ea3aac414890d922623fe2bc8ec490530b4424a84d9105616cc48848238af221e23fec4951516130a3e4c6a3038204c419982f10f9203546528ee515ce083441486c88f931a8c0e0813106660bc41a487c91ba2208c0678e9319a6064c64a821b06a22804364853d13ee136435587fd00a636c452b87bb13522ec443cce3b0db5208e77282ff004e008c6698edc8f931a8c0e083331b72)) (q (ReplayFast.packedGroup 6 0x5062ba849512260de401a868b0f4614f471281e702821ad443d88a91042098c540884f06321efc3be87870a0609f425f8a5b12ba0d3a0a0c6410c7502660448351007604c42ce8285028202640ca408381120d44098838501062444489825f06a20fa46e686410caa304471280cf13820c0c28e85750c01020e0988385007602241a8859d03d205040df852308fe14f43e18379013608fc0d280d5194a020c028452391a6238c4578881109a0c644bc447f9e1220ac4e1887b146a22a20dfc1310b3a02241a88385007607a40a0847f1b9a190432a8c111c4a033c29b857513820c0c28e81be88ff04c404483e986f2163c1f486551f5d0fa67158e250f85050647088d1123222b443f884b02822c0426f8317062a1e144d6854f1f4507a628c801505b63ea41bc803702a104664898dd71c7636dc1f486d6813322a418c887a811307a408c88cd0132088448988dd092a11fc47a88471a8a022c26f8f09105a20ac3e3873b18a2022452184c704da24044a283f30e1111fe08c809903da2b3c0cac8dd119a211c6a2897910f5046604c8033006e07a401d8131023205446db89131a8a109c2ba819504bd109e6db8e091d890d3e45188f304f621d20cac1ed05f207b40ca85551529065622680ad001a17f45948b3482a3146400a89cf05b6325c2df8c9e8233026401b81e9026200ec28c86f30aae1b2c36385af162e0cd46ae8683174e098424684590c7a09240d7800b0816105a04cc1310076054414281e90a32065434180990072162c245844d05ba00341a782fb05f204640f18e250b850d3e6eb88f5060635f42e1853d069e1dd448c860311010d3e71d81411a8a33120a0c8ad06b6050216ec48b07f23b2c71b4099850a02620cac13100760544142840f0072162c217844d032a003455a8ea9084e324a0cac1310b1602b423f8555197d05460f4803b0262054416e81b11b6e244c6a2819504bf3824784419584be103c01c858b089a065455a81ef0bfa05b20cac48b0b1600340ca83f9015a2c0c23f853d1c4a19a40f3821f0dae190450942dd826200544e785bb1a2632d20a8cd1302a10a1628c86f30aae1b2c19b8d5d091a2d820f4c131007614641c2834f050a005c16e8523006e325c2de85b5130207a2291c285069e04c41c2803b0a4606c435980390b1611342e3452382620e142e04285869e04c41c2803b0c9200cc04d8523034a03540288083138106960198037050a00340d2818119550a162ce83d30be229243208e250ae619942ba8435050a22bc48c8881063206fa142cec5050a20b441587c713861adc35a80ed11f6227418d893891f721b44a688710f7620d2436c89f10721eee24a8c488a4707b43dd852313fe0032291c43107a63bdc76785228f7734ac59a4649807604c41a783850b821acc01c858b089a1eec43681810ed619242fa8ac107ba3abc014486d95221eea324c76b0c911eee3fe894a8d670e1404cc58f01a602622e0c40f007205962c58164881f163c3c5434f82620e1401d86b30b82103c01b87bb03d2002406a89c116f60c041a780251c4a10cc31e41e990da07a417c83010bfa033c54147bb806e07b423a82450f7627fc43647bb8f762ad2436cb790ffb0f4c00647bb8bfa32aa207c3850b8206c401c858b089a103c2e343858aae0e12207c40f117e00e465f858b085e39c423f8c81089a3a8a0b2c42f0ffa15640b28e248b8f21b42e388fb07a60f742f787bb001923ee67285f490db21b42fa85f10ed63b8a436c3d307ba00342fe85f30f773abc33245fd8faa17f477145c181a61702359c1310a3200544e782db0de61acc0198c9f0b72113404e8dc28d6735d40d98181158231c40ea463d85ea14e22e3cce50be514b617d82f9019e03546698e928a570c0c28ec6d914221ada23ac1ed0cc1109e06786488813086c76e43bd9c4a15ca1dccc870a6d050647088d110fe25e44254099889a0264096814116fd06fe46988e3037e2202142c8ad06b637a2054c98103d2077c2b9800c807704c401d82850152224a142c1310d46004414f887b0f82006423a40e78ebe0ce421586531a71029e12a8f58807704c401d86f9014e15d46898e9106d61be4073890b05ae3932073c3030f820a1201dc131014e163c2c58575007614f4296855701ce00e447d89130f760c0c4e040e7826200ec2ab8e25014e15642aa852b0a5a163c2c585750bc2059448980e7191e270401c416583ce304431e403b8262029c2c584090b1e15d401d816512260ef401c8dd71222216421383b9105a0c0c3f489c1019e03542988e9302de1474006817f1215147647a83c1078617b447b43bd814e15d409886f30d960c0c19982850a3a2f0c48542859da221ea0b2c03b0262029c2c7858b0aea056401c88cd03da244c76288dd02ca20b424a87c71892211c1698285191e348c648821b19110a16013842b1e7a18fc3208c41159e0ee20b2c8cd1d8a2374416849510f6098c39d82851201056637985ae8077029c2ba81310bc20e1401d891314ee039e4888ec515a6109c4168831088e21ec359877d0f0e1c7c454835b187e31f41518a6702b20e24653817b01ce360201dc131070a029c2c7858b0aea22fc291848f077a14c4536835106f208fc1108dcd138219046088303191e368407c83b9120a234c47187751bea22bc440803b12f2) (ReplayFast.packedGroup 6 0x244448089230c2a218413b87c50fb6202c0fd82b70b52169c61c83f50212029438a8c050f72007c2434277892a26b44e18bbd14ae1ae4029830304ee366c43d47bf8d061a6c74f47a39f3a224a3c1c15311991e0630989008eeb30ec7c7476593c624c2050c10901423012341c1530d061ace34d80828d07243c2c988dd0b66164c34d868302a624741108575119a2404204861510c206344808495127e202450384c5056e2974047808d108e301c167801502ae08da344c61f10c11a0e48785930d36054c4758dc111ba241c454887b1202289c4058263177919ae45d861911ed02de1d380b70745124659d86a682a71a6c0a984910d2a2e5c491464985c20e8231ec035085e341a2ccc83b124a21f21e5c2a9056a20d20a9c695092218f42cc81530796316c0a68a491aa214ca31ec3df0b651666248859907be0f2a2ccc15309220f2c2cc85fc839b062c0e6460385aa2c222fecf6d0a31171e1ba8f5a8b7b0ddc0698b7a8b3329246a841538d2a054c4874597964601420a9c1530796354424883df14910fa628a8d3082a712441e583df09720fa462d8153029a04920a9c3cb07d216642488be30a2a0f7c62d81530b2e16f41b7832705f200e411a86e1074d16f61e58593125612445f1851507be12e40298d71072a204c3a588eb11ba211c7cc88a887d30f2c24883df0972014c2c9892b07d2171c2de85c9922221ec18788928b8f0f2c24883df09722f8c28a8bff1a96164c029892b13820c0c2dec5bd0b83202c35385bf855221ea2dec77b10f60aa465e45bb85f603f45bf45b787fa0f022dac02507b631d22d9c69b1245153e1cb839d193d14b61ed844f1d8e14e2291c3710d021b9a28ccb690a6d137e3c087a489971bb45ab44c38a222db2248c695121e11fe34d840e88bb271c01486cd043217ca17ac2f513221b32213c42711e6184c45b44278c1a186445c441f859e351a207c9010813184c45d43e987961b846cb43cb8d361a5449143b98d8e1b2c7c48aad17910eb65f686ca872b35c435343858352182a09bc13707110d3e705832f041a0bfa1a4cbb313050c3603584b685bb049425a429f912e22b4477884b10fe1e0c470428597d2376213ec55d1f121b2c5f48c790971098644488871b7a312441b425f90da2272124c6410be2375a11fc67d0c7d08e659b8892842b114c24841e98f0e21e20dfc98d194506be46e8dc109850696406830082b31a5c041415193820f2a08cc2470d1103ee46388d711fa36a415b40a787fa0f4c3f240998a6e033c4e385f10d9a0f746ae40838d2a020a044c2db1951020e34c801080773bfc17c8301042a254a008c1310d4600ec0418011053e21ec37c8098810704c404186f90076022404cc2cd18b102260988083007602241b586f90a3231643b2836b06da17242458038811304c404186f9007602242c5858f0072026437c8519072a1f041864099891a16dc6b080a7139a00a2044c08302621be401d851901f6022404c865f0d0611347b18d6107720be406980cf158a00a47778e77001a0b7401c4099826200ec04186f90a320e543e080171ea615542468e71192d022609880830df200ec28c83950f82005c044858b0b1e325c24685b71ac20e9c17c82350071022628c86f9072a3d8c6b083b905f2033c3ea80291e0e17ca041c0890692020c04c8119007604c41c281af0ed605446478665162608446524151826200ec0418089013204640d78641070a244c48883510a3210d42aa848d07ba113c3e1841706f20fac01b840b0a660eb42ba8f09105a20ac3c387c70fd6270c28e86b501da06fc0a8819d13d2241a0a8c857169a217c26589e9052a2ef208cc13102b2054408c81a5191e199c0118f73081106962aa842b1ba631041bc823f0c7d054645f81190caa389469181ed0c6e374c1bc40998112020c09881510a5a0c0c1998c8f065e36dc04c8ddd103626a450c8912813315546db842b1946069432089131a8a026435b8575103615cc4d4800d0cd61b5a0d2c42b19463cfc75e800c82a302240418131007614641c281510d0606bc0f4848d07ba107c00b81a5122507a664789590cc906be2f985f1030e063c1ee8720834b38ec09888e505a60094013855507ba1c8c130814d0be206bc29986410aea344c36a82491056075c3f78901034a241a0dfc8d91192229442e84950636355c2658c0f0e5506962ea862a82a322fc7984089810604c401d851905a21abc4c386f3119a02241a881e902a2244448988f511ba211c784849509be20b441587c7138616cc6248ddd0a7a15d41818537032b01f41454151823205441238239048608fc0e6863f031210ac333415186f2163c06987a3149a3eba08ccdcd1c560de4712858f0c01022604181310076022408c89130a320b4435786f3130e197c6eb8d451e1220ac4e18ddd0d6a0c0c29e8db905f6359c0c480d5001a1c841e7848d028310a422e41198262146416886af0de60224798840f004e155421586011ce23a8429c857502a2190403e828b0606244c04ccd450a39022628c82d10d5e1bcc4884083807604c40448351010602640f4814102321bcc2ab86cb0d8e3574179898e828304c401d8089013207a40418159119a244448988dd092a109c0a0819510f622a44a68263063220843be87870e76299c1a785cd02ee21720cac6411b99))))) (q (q (q (ReplayFast.packedGroup 6 0x375c18c8ee710f50916353880b1386290451c86b910f6014c1818cb283bf001401d858d03be00e2120c253122108ee002858d03bf034c2de8fb280771a744878153000a163401d81df0d36233448081f106e21b9c44988dd047609141838923187218541548861135621ea0efc90f007600142c683750dce090417c83030d3a054c0ef8d61064e155429984491dda149c28d88cd10f63adc42341df807600142c683750dce090417c83030d3a0954358844d02a61a6c4668907115223740ef82af09ba207419789230c820ef42f98187001909564888de10009094e002858d0b5500ee34e890f0d36054c00286f1007607c646e88cd12021374483893f101617543d1403b8dbe00ea0efc4dd124a1a9c4058901092a2ef4131887a80771a6c4918375000a1634375844d007608f417c81df0be6320410e8665089e14ca0efc0050b1a3f440f883bc80770dd4002858d0dd61134378803703be07c41de8e25001a02a40c3803a83e308642e3402d892a137461985d70bb215ec0168f8083bf0dd4002858d006600dc655800d077a171c0ef8eda8383233426e88dc8343050c7cb40058d2a1a7400240e7878612b2052cf7d107a13bc420400582a6070400280a4813310bc7d6863f0c7a001c0f8400591ba054c48e8099038200142d980e712221a6c46681a111d6224c5db861510f6102443089d3031a0b2460885f50e4639ac3fe41a191ce240c4478bb710ee1c6c40586a705420acc519885c81cf02642d98153000a070448e86810d36054c243862104a6039c475871b10161a9c1ca89250c2a107c157885081cf23bc45688970b261254353880b101220544d6878f12b6281c38f83f505ce09ac1a98a93185a0a640d0819f128a02343a780e716b1094e46288d108fe221c44e8e65061210f20b5c16b035907ce0b78d1c800b237404c80050382054c48e81f31c321944129848504e617c449283c307ba1a9c40589ad119a318452d41f3813219e404c81c104aa1a6c50589228383026400281c10dca07cc21782f70c7d07ce0e0837703e5070604c81c10cfe3ec44aa8c8112fa32fa0e0c1c1000a02643c581f384aa00e20e0c005013216bc79386e315d1029634d81c08133243c46e869b014a02640a981f28aef32a4682816703650c4e39181b283e724744668893092a244448089231d2e23ac48385d504d61c3c1898d09174a19042bb8f0e814b23740a98005123a0264052869b119a0dbc2268255122223ac1b781530e1e0c9c4a882f9019e07cc491470f920e21ec154877683e71c3c0c3818f03e51ee630a8854862709ac3538c33101620242ed85dd1386256c50386b90d6a0c4c17383110c8a15ea3c4c2a910e11dde2a084950d4e28e440589c310f61ad41318bd900c219143238c330e56176c5be46e18b9e188e15486e08af71cac393870d0d66023431140a5814a243a2bbc3c306af06342fc40a58d36054c48e8099119a23ac46e88a9120e24044888e970baa24fc15780a51866202c40888090aee15ec137826d135a270c3f6895b0fee32e435a831b16b2191439581a106ae19b414b40998d363a7c04c4775841a07ca04cc099121d1c1e0c682cf0511026648388dd0d3602643834685924a1a12383c783120224f4381c5d502a630e43d1880a8d0b342c61942978c0a0a5c1f987f487eb0fd434246e184c630ca359c7330e0e023452146858aee0ada341c66b121d09560a986b304a914964e1878f0a491a0648e86828a4b0c246bd44178c2a21821a5c34b19f2042429284168b83186445d425584aa1a7446e425584aa243a13bc0150d09039e08780e684ab054c25e891d04aa1a6c13b88cd0b66240448888eb11262edc38d887b10161a9c30a82a10b43351c430459385660aa415a886510fe107c42544d990c2351c43d4487890e229221ec2af0b410c2e06b853684ef1e0c12a8777097a1a6c0a9891d1246240430a89111d2e241c430830b115209dc4d385c08617054c00282550d360dd43c18923097a2474480861510c2244474b837d14821c0c43d86e713a606341208d2b05f232046f585f485cf15ec61a425584aa16cc70c88a884ab0df425e869b02a624740028255038216cc1738893127e0c1e48389010baa054c7ce880a85cf00cc01b86810ca22bc47288d7f1c8e0c2a12ac90f01331a6c00285b31202102430a809910c1042667c8d88813320a404c40e7860e0e1c0fc82e6800b00146a540a589b2125415787d9148224c451c880b1012204c4f189ad1386281c3ef8aa719d21ae45f585a700c610f418d8b5a800b1a542c988dd0f0602943bb859302a61a6c0e0800516aa0dc448e86810aea23ac1be82211222150405086a712460a8415482b510f61c8c38d8af101ce1f143ed82b703f6169c2d4808f08c204bc60283a101b2095401440a18a82202c404881313c626b450387df154e295c15b81fb0b4e16a423080a0800b054c2c9869b021215d40528777000a0702341c775113d121e61d89e088ff230c44e88d1110e0c2473282af126209ac18e880b101220544e1878f12b6281c38f8bf105d20bac59b815f17b6266a002c901119a23ac46e88a91126399c4888005055e09ac3c44109814a1a6c340892315e219443708bf2814b054c359890f0b2623742c9869b02a62474341837d044215d423f840d0f061efc47589071d56) (q (ReplayFast.packedGroup 6 0xc9c7098d4702aa00e404981cd0019055620081090c16120468140b585aa0a340bf828b064e384c5148d47002a070c05a8a7f15fa146c12a869b035218246ca800d03e20dec37d83a8816b0b541458d47073a2c5c491801505aa384c146817f029e050c145839d016a02fc285833b02aa28a46a38b1706720c9c4f583030d3606a43038609122600e44b7834b0912375c2418575041614741b08892816b005405a82950352182401c848908390a560d980371306134c20580090139095653f8922848b0b541458d4707362c5c49141f18126050c56141cd87fa36520d7c5131a61054e03c82d30a2e353c061412d8516324403c8d2e81631e1c10140a9922204b47e3855d0a6e14cc0d7823b19f223ac05484d709f613dc2718dd91266211c45d88dd150e11dc05840a9971223dc00289131f8e157429b8533035e08ec6d8861b0c32218445d81f10d4e20244d481cd1cba02a41b58dab192a054a058c4d5016210720d7c0050e0219ac2ae80050a1a3bac4998a8708963a040788035006e357417a8866825b243c105812d122228c44758245119a13bc0d788090d4e084e15082a9056613620d7ca3111d6001448989070aea26a45038ab71d721b5436c8add0cde19c438a87370f5e1a7c0d7821304aa176c1fb4255940e370446e8213098a0fb42ee8c0e848b04b41058911146223ac00289130aea1574122887b0552095441689e30d4e135c27b891f1175095651880051cba1b641968dab06a2094e57a89c68217042c5df42458aba0cf44ea86cd172236644e385ef051e033c092420b921e2444122820b1245091609685890aae1bdc4fe823b0483241c47b88cd11ba1b8443d423b8dee155c1a0420b825a15d4002820b122623dc47588cd09de186c30c8861117608ec2ca8591080600e412b81a9070a19a436a882d13c61a9c15082b503a60054423423b91ee241c2e78005122623342ba880f1b8223743988893065a188c43d82c915da1cf42cd83c9031205fc65289750e42252c22c8a008427281c6e088dd098a0a4c39c420b825a1a7c2ae88f70c3222ec0f8861b10c2001448988eb0aea203c46e81cd09c626920f8c2b50552211c7b0887a839b15740028e5d0db236ac1a8815305921cf41e48c9482a715742968f070cc5051e1b48f66825b243c0a9812d0aea00144898901122222a442c82af105a278c49f840909ae247c46684dd028d054e491812d8aea00140968913121e244445481cd141a0abc0a988cc828f2f340a341df913e137444e41cd800a365c2ae87010b62361456583e11b32033c22e412d8aea00140968913121e23344548a0d055e054e41689e3179a30e40a3c8eb0b12237209ec82d055e1c62096c12d12220014565813d0b621c0209ec55d077104b62ba8005025a154c2c4858b0b1e244c4878911115223dc46e82af141a20b44f186a70c32135c27588bb178212cc4238d991aaa0f441ed8d5d12361b3410d8eb1001904b60028701121e244445482af0aba3e241d686cb10f60c0c4db40058d2a0014487403b855a2122016c18d1245001601d80050b1a073401d813d005a00142c682530a461a6c34e8153119a237448080390f7a0dcc0a3889304d63f547d7812d03e23f2c43d85f305522f1447b402d807604f4105869b03be1a740a988cd1152237448088931cce137413582af005a24fa105c13d048107c610b821d074d04b6002858d1f5e051c291869b02a61d7c1d383a504b2084c105821707260b2c6e28963009601f409641df84a61aea09ec03b000a163409e81cd806e19fc04c842f0cfe00142c689951e8214ec7a28f6e827b054c00286eb0de200ec35d869b1126244446689011152399c13582af0d3a237461c802d9016202418e89c30f1e256c503876917e21524016403b8076243a06dc10701b604f201dc69d120e237401d81df047607c434d89010f0600142c68f9f0e060a84154887b0ebe09140e68f0e848b00d4002858d06160a2a0e6ce251246096418981cc83e3077c34d815303e108ee34e825503be091401d829511b600e4448823b1f221a6c343423b84d6054c46584dd114e0d4c498823b10150a56122803b052a1a6c14b80391f6a227a14bc1df0d3600ec122829502a600e47da8883113a229413585d518661a141508ebf1a8e2d0214ac1df0d36054c1be81f0847700142c6852483bf1a74483823b048a1a6c002858d03be22a41b786e708f6248c29985551c4a358478382f9041a17ca11dc03b04aa054c34d800504761674368803908be233446e84dd1262202c40888090fda256c50389c311ba370448084dd177a175415782970fea0fcc183871d0fae023c14987150cda0a5214bccb9052e207435a831b0a921caa14bc6450c8e1caa14ac4dd092a1fd414b83f3052a1c72122c69d04890bde42882c710710916122800502a61a6c37881f0848b241c12288dd02a63f22122c8dd000a1bc445482af0d3600140a982550de2077c466849505ee0912183c307035d0bde29e855505ee3892122c005120217540a9859d04aa117c4668c3304c621ec353880b138632e424a803500761b44703842d048a15244918187065e29d440e432f8d4e2024503880b135a1254181831b051e1cac39380530fea1f4425583f304960c1e5da8586848b091449142f78d621a9c51c880b00a6270c35a86b91152) (ReplayFast.packedGroup 6 0x215c46b861111b1116e22d8c810b6518f60a7851b0b95189e4388579000a22021c0c0730c4d012e2eb804b068a0e02304c18d13a6271c3608f108c0f04ac04445d980da00322ebc65d14c10e061698380883b00d420e45c780ea040425a40bf8a2e0b4c03b80be86f329c4225845d16dd048e17f82f902460de210ac215192d16f62af80828b670bec78380f5005116ae287856d096a2f3c2cdc06f0019164e19682f88b1b098c5014587815a15ee4c0800c8aef0c6445441ef83de0bfa1b1c67506c61b5a2b2c3df1ad513ae42384eb11b90f961f2893b0019133626688df109213a445e42518aca212426b85271a6222f434f82508adb34f469645658a4e135c698869f0999153e2f985f1031e2742296c0790ad212d2293c69f1c3513b642384f5119902960528e4289b7136c46788b51c023a1c46144db89b622d470084f31d0e22ca26dc8bd09b613b478c88de8a4b04a464f452386da0be2272c67b0cfa00e226cc36d00710326164833d05160324016869700e6271c34140c9867a0b2406484d914520a24036818d12ae35b226cc33d05920a2c06483c11aee27f2064c6bf0dee1bb419e83c105921a7c1458693051201f410d817f0a7214dc2278ba7101e11e45918029086200e4064800c89830ad44234405909a238c46982b5011601721e0c3c1064e095c22d844f024a13021e0c2c905160a24038817f001a095c22c82c91816113c2db845b07820064105840509a7037401c425785922ccc3af825689830b241458e131902116425c44bb819614e2244c14f0a36180a243c26b1111120e03c8028890314345f1447f914a185442841ad9352256c58d84c116cd059e0b381ac88ef01dc233c5111725117e6a88f60875f1c2455d83af0955114e6a88f8684671b5411986d888a3138c2d44245848a271c2b683370d95113616686f90d5d112627586a6887b194436385f108ae2fca216c8bb108e2c5c430441d806e0de2096c12d02b1106e03c84b4880301e44ab412d88020ffc50083330d5604b422c840b8d523762201c4b3096a116448d440186661b2c1ffc55d02b10fee19982d3181605621fcc3330d921b2c4d089c70cba03d471081871dc90fb6323831f0d6d0f9e2a483c98c8a1ad21dec2b3033a33b212ec21704b90ee63b2882c875b2aac60285a8863b15e418e41d186b60a8c13181d0875319a430543a78f821be45ff82cd0d5d0e7e2868b94873b008c0f38d40873314445e043938936176c3d243858c161a82197c59d11c2212c272832e86f7159455c4377855e2f321bac8d30a8224621b9c26b112d096e12d83a086e301e42d1436f8df234621a9c2c91e9d0d2e2878bc086830014457431d89ca0c72197c32f10950cee4508841149e222a197c32f11590c7618e8a0e865f24646da8a0d063b20b43c387c7159a1dfa189c8d5092a2312186c99f056d0c2e17f82f902463102183cb851bda392a0a1c14311c103260648df285eb338c736850283d328341ad81e910590ab66ae82fa852f253c72586d6852b3514454887910f5095e727802884ab145c18642458aae1b1a0f8c5dd0f49074618c8fe68397302c64d8197990235ba0aacc0d00ee1b0c60183db0975050e4448793113d04864f58a2e821304a404440b583a6074412c819681670ff41e98418809700a44e38ab0805b00b403480b4805b012c0aa802901660b5400a8d17021200b41fe800c82130f3c006402d81660b5400a8d17001a00b400a80b30a2a146c49681090b6d012e02582d500e6052456140b785aa15da059c01505aa00b428f8467124500b60258015145604844c1804b0c06005416a80bf00d228ac0598077005a02dc0908143039607c400683fd077e14cc67d8c9683e33c8c26a4121816e012c5ef812101660054200841d091207c2090c0370096180c0a182d5002a048458b854f073e359c4f94121883e248a05bc01508e6012c3018143002a0b5405f8069145602240e58f23002a0b540258603028628ac04480b3016e04820e5c17f039600e2090c01505aa012c05f80770d3e119c1f340b78112002c34f82371b2a3da2049c3fb07f20226002859a805b0484025801505aa02fc03480770166024c006860302860fe401c825707fa00b44f88a7d0112248a016c04b0c06005416a80bf00d201dc0598093001a050c1fc803904ae0ff419e80b70dea00b400a82d5009602fc03480770166024c006860302860fe401c82571a09048600a82d5009602fc03480770166024c006812103e300a40aac18904b23412090c3cf083502ce16a8073015f052457e409382fe0cf46d2404b812602cc16a8015015e00d404b814308ce332c025800b19ed012e05982d5015e050c57e8073012e024c00a8035192e012c0aa8237083606241df802908a60482057c0b5012602cc16a801500ee01a403980af03e2012c0aa841b07f602720f8c00b02fe1c8c5118039013a0ffc1f3415580960f3c3af802904b207c2049c0b305aa00541058093007210040aa80690d3e0272049c2d5002a345c0598093024e050c0068afd07fa01cc20e841b08a21d7c7d38028841706a451240b3816602d20f8c9f3039b00dc019825703a627c41d0415585aa005457e841d08360524228875f1b1600a205ac01505aa02d40e9824505aa0a2c00a80b503a60e6457e851b0172332c12b828d02fe))) (q (q (ReplayFast.packedGroup 6 0xcb425e8dc1119a006c430817500a6055c36689c71b5905d614084ab049605d20e1c4e3056e2a6422885a7049604ec23087550f5a0fda0d9c01b121e00b416588611452014c0398a390a7a28044e38bae833b12f42ce8db101ca20240258515119a006c48784e3140e0adc6e082e7017e204c3ef895b101626b4206837d013e0fd41f9819d10f600b420b419d897a16746d8891304c63b343fd83670e6630143da8c011939054e2c2840a81cb012c00d890f09c60392050c0050b3a012c28a8911097a233400d890f09c60df44898db10142039635380bf8036243c15982a910c200b443d40a189c6202405089a90465012e00d890f11761a2400d859d097a148400289130096006c48784e301ca287c41689e3017d051e06489d281cb054c25e859d000a36c4489804b093e006c48784e306fa224c753887b0552098c05f880b1012204c3bd89a912b6281c3ef814701c9055e0a48c8481cb006c487887b09c6027c11981571cae0a0410280e5064a1e543cc87330eba1dc2072c0e501da11420abc23309c62fac0ab80eb01c611420abc0650e7e1d0439987590ee1054e25e859d000a36c4489804b1176006c48784e306fa027c05f880b1012204c4f1877b13521f7c5538aa504662c6c5c08b4311263a9c43d82a904c60c7c572881c817f243c3538683055221ec1e089d2809722ec00d8781121d006e34b80830a2e1a5c480801b10f6054c4548155000a351448982a30096244437f80b10d5e067416d88608097145c08d8005017e012c34b812d0aba255c1bc4155800a244c5e0805303a22444379828482a702fc28b82d902aa0f641f086950d321f046d8804b11761a5c48088dd07de006c489811b0052054c10d82171822241c75c882d0fd6185c55e89e882a717cc5958219031608340068ca51c05046e03a8be0817f145c259881902aa29246bc85f08037145c03b84b70096006c05f807705a6145c66e8c0b0486062400683d50b8e00a205fc517000e002412a8cdb1936063422b83e4803701dc169801b02a602fc34c87ff07c2302c50d828c817f02fc169851714de046c12a8c450139055634b890111ee012c67e40b596de201c63b86388097012c34b80831caa0b640d788f7036621ec48085cd093e103404f826302aa270c3bd87a50c222184216836f0d321bd447588dd12222b8c24d849d1346072c05a8f510e5502d600a887b013e1d04386806502ae0a0c05a8237198217240e18a04839705bc0b98d050e1a0964785872a82ab012c34b80830366055443d41b385b2117c03b833905150556415804b05b21a5c04181af11ee0014489890104ea1844430836f002a1a640a088eb1b6231bc46e8a551cba0d4433486dd08ea06cc05a404b82aa2c5c02586b11152147c34b80050106244c37f8e83178221ec0bbc05303a10556002869702aa06bc04140b1816231f20aacd450096244c43088a911ee055443d82d31152012c43089131a8a23dc358815510f61a5c28f86af0dfe3a0c04141558556098c0bb404b9776244434b804b085221ea025c4bd0a3e1a5c02581550105012e34b8901009623dc2e683fb11260b4c28f8b1712f61e140e58f9c8853020c28f8429050912be249833512e22a7c36344938d9615c4575442991520a8c1318697120212f40d788f70b9a147c37486f3122636c44998dd90852014c1ed83031aba09fc4498779035a2d42214c517025a1574499807517f105de0bb820306322bda1ffc9130b3a36c446e808b03d10b5e6a884b3096a36641ed891a850f01dc51f414182b2050416d82d1050e0d2c7eb85531efd0a1e096800502820b4443d82db108e0b5c6eb869904fa23740458287115105060ac869707fe04b40a0832f000a1a6446e88eb1bae3f9428986af0dfe10a429e8822885312cc25a83db1b320f4448d804d17fe003412c801502fb05f40ea428794b2102a0a0c12d0d2e05641ff82871ace10a435785170a260502214c287000a04b40ac83ff0aee1bfa0a0c0190cbe08dc0c48d51095e3c8425c8c5b001a00a421481411642124c2b98de30a6912be257828a8aef359c354828b04ae01c42ad89c900190ffe14381590a1e0d2c7eb85530d5e3a046cc804d07fe393c6b3872107aa00321ffc1590d323f5c2a98d99009e04b434b80050df20d2c2878dd710f62ffc48883ff0a6615d42dc8abf1bb6140e6a285770a390ffe5b78a8708e200545284287825a24440ac83ff1fae0d2c2a98e811b32034c02685031d060b441438f4f191e3ad41ed83d50b1600640068a230071140e0ac83ff0a1e04b47eb834b0aa6375c18180531b320e9c43d82630a060a8c45443ff8606001434b812d11d60cbc34c83fe8817001448943ff9bae237440086b6865f04b4488427d865e23ba08ec3ab07460474634424385a224da096c12d02b106fe07e8219050e0d1a096c12d151206fc74086a9126506fe096840b151104b648381bf025a09f434c8517126601ac12188f70b9e0014489812d037e1bcc2ae8db10d2e3ae44808e3b10561fbc30788bb0b6a357436686410c2218a443084211dbe14ca121c55d07fe145c259893300ea090a1ffc12d037e09f6354855d1f05090e1f089c71abd06fe1ff8159050a1b2c28b8d5d037e09f20d8c243036119e64cb8ff710d519d67e688d28cdb21cc434897310d518fe028800c8b67) (ReplayFast.packedGroup 6 0x3044320809b1016270c35b86b5060614f41b88b3d015a15d473780cd813214da056c80b1012270c4d486b51cba0dd4478409b8d4e0a84519890a80db0404002806f000e035460886530c821a7c056809b122e22544768daf163620ac4e18cc3119e316c03c85ef1bfa01b2056c91d12520f7c49a409b80de1954329809d0c82194400386a71016270c35a853d103a0c0c0378c1106e23aaa037c0050ca2001c06a8c11015a0334090809b122a37e443f80ff027601ba04dc0cd01aa00140038c110c82026c445887311da29a4154806f184a04ee26b811a8137194406680d5000a001c60886410276046c26b85051126026c0a187890096249204dc9171b5e026a0a1c6a7184a20244408c7310e104ee00280d5000e3724037c655019a3544056800701aa01bc0c081a70d3e17d40b683df0c6e14a416e406f8caa035406680a71aa202b40038c11001a01bc25c84b507be1a7c29441218d2e02b2066c0cd015a1944090813b0d2e245209dc0050276056448b413b8c82194406a80071e9a206c4d48697112a2c6c002869f1cf5048634b887c819b21ec00280070ca202b406a80cd11de234427780ff912e24641548b630d3e36d2066c00701aa1904066888711160aa44a140cd815a1a8c0038c090c820aa461240ad8ca2001c06a86551822190405680cd122223ac449887b176e2332066cd51019903be4738bf51089033648888eb1202224c43d8cd71042278c5fa884700ea334420440ad800a194400380d50c822444489890f112621ec66b881b0d3226a46d88e5c80a30d846c3400780a2001a04ec2a10b420b0c16388a91b26211a028c6551c4a3044743858900a214dc2188099819a0032003c07f000a001c350405180fe001c32a8e2501aa001460886530ca23a1c2c48e7115de18dc29b8039123603cc0778d290dfa014404c809d030e381204ec16d1bfa06c44af86488133060472c40519a521bf46c985090b86123c70282d515f9001e328807f0caa0354608865300a202b404c842f0c6e18cc07f869f007206ac0058007000a3894320816d013a061c0c08dff1c3a182c6fb8b39092a13741f5840702a21c742ba8537123603bc04581210a36170c20a80ba8243387c41a824d109903fe04c865515dd026602886551c4a035407f812109a6162c04c41218cf63b0401c40ff83d608fa056c0510caa38946088e71015a12ec07f8038815b19547128e71182238a45cb805100162bbc31b8633007206ac05684b318b6146421b860a815b17bc0b640518caa389406a8c1100a238a4053800d019a01bc4dd8c130b2d029e21883d908a5014603f86551c4a03546088051001a02b42188d13014e15d42c48539024219f426d80c501e603bc30580d50caa10c411f8d37000a194432983eb02a604ec48b8895119e237c1868b1a827708d432089270d4e202450381571b26050c09d88cc82af10145b18df082a70eec06a8655086208fc69b80050ca2190404d8d0b046a075c5bc89270d4e202c404878f1352281c7248b63163a2874130409b82ae2452028c6551c4a39c460880cd00fe14e4319865101aa194c320805080db343c4554051819a389429b858f007200142c4857502ce01b4028809b0296364c20f8103060e0c0c0ce8ebf02a5067648a851d122d054e2c785890aea00140a9851d1b3a20720b3c00902a2182c0d48b791bfe38746fb8b390786125426e8c3900ba202c04289ad174601420a8c3eb080e054443f891511c22344154813a82a3059c0a8815709ba04ec15b82a11bce249459c87c7041620b400a8b1b1ee9055e43e891702ae22520a8c88710de234c33a815082cf21c4471888902af0d840a8c30f0a3904ee24a84dd142a30e203fc6551c4a01fc00385ab02b101fe608813b00fe1a5c0418079069504ee32a865312360d2c0ac40ff9aca08fa03fc6551c4a304429b85750b121a5c0418e290696304407b80530caa389473880d5000a194c328864100fe17a4287848f0b961be448980f510fe344443540f59cba098c1838679105a0bd43c38e2c81ab195460880cf01ea03540ac8d5101fe38a41a585ab00de31e40f740d5800a244c06a81511822033c32a8e250a7219442ba813b1221054e4708085013601741cc88d082a303542ba86530c82040407f815111da233c661881b1352001448b86d906a23d4c761415181ea21ec08080ff119a1904154894311d504ee320863706020bfc1a8852a81ff035460880cf0caa03fa080c651122103fe6a88539182e18dc18082ff1b4204ac25284cf0111035660880cf01aa07bc080853681ab304406789bd0caa19442c380d5001a320407f815081eb30440678655027618dc29d8655027618d460880cf0ca6323c4e0800515da00e44e580f50f9211f44d38c671c42059c16683848277205c79e40f5800a08bc329841d1e6103562c3842f0a7603d406a802907ae0032072c49509ba276205fc4dd092a26bc61c40b98d2213bc25440a1800a36c2025c0050036243c271804b0a2a23340728809140e054c04684bd1b820b9c05f808510261f7c4ad89a910161dec4d680a1081a16741be809f122636c458d82b7112606740d9887b04c63b340e1853f02ae0b5400a817503962a741f8812f027602e43aa875700a61acc3d484ab04ce0f320e5cc051e5905d61b38adf0db5055e29e887b1126)) (q (ReplayFast.packedGroup 6 0x170a138c02d10c109a65f3818b153d020e041850f0de60a12117c26d05e107ee50381fb011a26a407286d904660a4c5d541ff813218fa0eece01116613cc46141b98c4e21ca0d0c033024505f61cd81d303aa069c6a6417b8a922cfa098c5110261057613384b907c2300c1474159802a0b540a78489193e04a4093822f04b20682099c0750ad9046e03b8cdd031231ea089c3d10965044624286bd1e3d03ae00388e903ce0bfa063c4311d7a38c471240a785921cf2036c00713f1019628689e680ab00a469e89e4809313d413840438be217cc1f08181031601b4014403f85b6046c00a806b02fa00a2017c4af151100ae00289130056003c487402b93860c3c015877b04ca09d4024803f11d6010c65b802f04f2395a021c2751386335c18786b9088e00ac103877b04ca24e40758e56807f09d44e18cd7061e1ae4223802b040e00fc04f878f0ef609946238ae30e261cbc3a18773008626741618e56808719040b785f311ed00fe015800f0f1e1dec4e1830f04ca243c423804919ae1ae4160822d00b609a410384470e261cac49c803f0ea61d845fa899d02f620240ad89a905da2b6c063403f9386335c18786b9088e00ac103878f0ef60994160805b0e261cbc49c864d0ea61dcc5fa817303ba202406389a915b500be132802b13860c3c35c8cd7088e044c3d282070b3a1dec099827e80571dec132830f05061e3c4e18cd70d72111c075802b0bc200bc02187130c9a1d4c3d28625007d010e13289c3000a003c3c78bf100861dec18783d680870d8448b402f80561dec132830f0506270c35c80eb0a7a335c223864100a62a14007878f05ca128c021802f03ee191c0ff8bf105da044406280c70ea21d343a087cb00ca153404f82c1057a167448488cf10c6029c5f285f313f214dc0c0852909a218fa017c043094603ac22387130e860152015c77b04ca0c3c14189c30d7203ac542802b0946010c0178055854e0192017c9c3061e1ae466b8447000a1e3c132873f0e861d3438989a303fe2fc447e82ed06ca031a015c77b04ca0c3c14189c30d7203ac66b8447150a003c3d2802b0582015447c8c1b1e9500ae13289c319ae190c310877b061e0a0c542800f04ea00ac71988f88057270c18786b901d6335c223878f04ca268c3f987130e5e1d4c3a18773058607744e18cb7061e1ae466b878f04ca128c02c87a5018e04447868dc7005600ba099c4a31271044e1038d8102b900fe17482ed02222ea2007ccf30ef6270c187826502b2003c2878133001e00fc37c81590a1e0a84357403f807e22a2070c2a70dde2c6a007c78f0ef6270c1878cd70d72111c00789a3133a23ac03785470e5e1c4c3b98753155e0d841538f0d133209a4070400f8d2e270c18786d10d7214f466b864102b21dec13282e511ee003c34c811309720f841ec81b906be17cc586880f116106e60ac89c3061e1ae429e82650ef6335c320811309721e3c55780c51b3100fe132877b061e00fc46687f900dd03860dc802b8056031a01fc9c3129a28d4223878f06aa371c070826517e20c3c3bd8f0d07ca1cac3a0872f0ec61c9c01f80530a7a127c5468065057226640ad804902ba137c46e43e584fe0ae4037411380a6044a1ebc2a9150905762f3815c87670ecc5ea42158dee2d5a05bc015016e00dc10a43bb984200e214dcf6f05fd034621885b701a1066e0cd829a87330dac72f842b1ea50d7e1af85f281bb03740448532870b17c4524866486f301e44e343758aa61f0a1b8c21916590d7e0c0818b005202647804341908e22a452788dc85a70b4c041845f00ee26e4605430d96521a2a142c2850105090e320865f0cce084410e82430616048c17f8d150fc1090e44989111152090c656430188161a5c71d42f585ea270429b853908f200e217ac0d313090b9e18f8b8d16ed0556454815902aa0014454806f11d61a641ff41558a1e0552163c57906810b0e03280010f6d0ade1f784e916610a1e1438267953e0d0c1334287850e271c03c83450b450a1e2f883e11e5d099e54f818f051e2a7c0c78571138e12c42fb42558316073a125c303061e0be44494243904208fe3c3897a846f0b3c143422f9a7a130a105c36d03e3034c17d41eb89c62bea0ebc5950b2200e20e1c26d03e104562c18114821b043409f41b38552098c3f141ab8be6153c0c7818700d9065e249819718fd06a626e8888833b15746df8f7a82cf26a4552415785aa364205fcc391016270c2a480bf088a1ad20a9ccb907ce1c9c62b83830dad05461af8aa2828715fc08685a8827730442a741358a0234c2098cb930ace01d45e789c70ada2cac03541218a22040625a8bcf00d502c615180b081ff15e426440d1800a3bda056c00514e1027627881348023001400840719a6604b2006c07100190206068800c80cf019c006406b80d60032034c06900190136026800c80130024040409b90ba187c45c406f8036211a036c5690b55001e608800700de01b404d81310b7a316c03c85ef189e12d204dc69700db01bc328800701aa195460886530c820404036809b09ae027435a88210f0e02b4052841f1b2625ea056cd510835027626b853d08363aaa04dc6411822001c328806f020201b448786550ca6026c04e880b138602b41ef8c5a813b027435340ad9d561ad204dc06f000a194400380d50caa) (ReplayFast.packedGroup 6 0x1a5c008802f000e04b403780ff0c820874108821b042e244400d8289051e0b3452483d902e1006e1808695122621ec00d82ff1126253c007882a80371a5443d8913018a006c028889280371a6434a869710f60c0448982f906a2209c779881b0a7a2534454801b17fe2acc25a86a90d5a0eaa07fc02f0be201bc01785f303160864106818f0d2a244c07f82ff1c0503fe34c8697002200bc1ec806f0be6062c0c2818f0d2a3dbc6e4406f800e00bc34c869700221a544898d5100de03fc2f985f11b320f841ec80290132033c0c08e0281ff00bc003806f0d321a5c0088d51025a190407f8d9907c20f642f7840300521aa435685170132033c0848a8701b9042634a891311260d8468580c50d321a5c01b8e1103ea1cd40b6827d0cf206646c38d21082103fe320802f000e01bc34c8697002235440968695122612e425980530d521ab428b85f50a322ffc2ba880f0a72305c01c844f086604ac08f8371001606941d28893060e0a7c71e86791d1620c4671871f0cd901be34c86970022354403780ff0a7236642278f3281ff1a6434b80111aa2100c356872301fe316c25c814d009a0374592853281ff0f842f78c8a80df1a6434b80110be6061c2f88d9907b202642a74007805e1a6434b8011000e17cc0378d511d7a314c06e842b005203fc03c818703fe02640848f0081ff1a6434b8011005e001c0378d5118a603742158ebd0be6066c01486950322372479a80cf0c0e3aa2037c02f000e17cc34a818b031e08340c2821912c60a6c6e4402f805e050430e402f805e1a5c34a88eb0d32237448988bb09c2004403781ad0a2e211c18e808b115207dc4498361151603fa0fbc6990d2e004434a81f7004e10ac69d8601015a0374586847d08b2265425c8949009907de34a86990d2e3d4c1b5836d00723eac2178e7280df1a5448985790d321a5c008855b00de287c4498ec51ea6072e1a886d880df20b43e38901056e01ba0d6c02f0d321a5c0088695096602d45b78e72805f1a6434b8011025a157401786a91bb22dbc05685390cb2100a0cdc35f0316060408485310052166c31f4171801a3a04087c6950246375417c41058aa6004207dcd3d090634fa06fc26b1129024e049869f04e2035630a8900808f1e3c135894f16360d845b38c230fc611bc5a48031008e01143b987a5155e0bbc0fe8bd0817b00dc708825a81270014049845f067236ea049c0bd050600b4165809f06fa1034351891d1226037c353880b1012204c4d689a912b61f7c04980d51d323a9455280fb18460e4c08288c511a215e40f585470a8a19bc1c18c051e5504164d4895b18462a945038c3301ca12542ee85d50e2a1cdc3d781710e1903ee74c8a0713521a8c48e869113b2041446280fb11dd0416348857913ea0a4c26240fb84de09b43488aa50d46247404f82750a96373c1b382930e662514263873f00c60eba06ac6a3123a1a9c40987df1012202c4e189e306fa0414087826b03360c0c19386b9112d024e351891d0d4e204c3ef880b1386278c404837d081a024c181875f064e10ac06a81050d720dcc08740d58d4e202c3c7853d1cfe09ac1b08b6305d615d4062853481271a8c48e86a710261f7c40489a913c60df420681ad01aa230c46281050af2287c36c8e7f06a2082c36e8cbf05f6161c7b78093079e1f9206ac40d0d4624741be81ad033633ac3518e99123a1a9c40480e513522a9440589ad092a281c20684ab0786110c0e5826b1cfe082c0fb80fb01aa17c20fbc22106ce08cc01c86d70aea10bc33489950b0d03ee137826d0e6e251411783af078e03ea0e5c6a7101203944d48aa510161254503895b184630cc1d987330e2a25143d387af079a27b42e68171811a05c20d6c6a3123a1a9c40987df13c6202429e810503371a9c40589ad0e2e043e353880912b626a440589c3135a1f8c611810f11aa23bc07280bf0d721ad46158208821f1a9c40489a912b6308c3f188130fbe202c55587330e6e25143d38747021e215c4708943035a126455d8091033506b64d684a70bca0ecc22283cc821f1a9c40489a912b6308c3f188130fbe2aac39987a7101626b46198c65092a296c2bc83b5087e07ec1e641059352230c46288d102ce15e406340df850602f414288130fbe20244d48913013e0df42068dc101be373c1b383690d46247446e88eb1b622334072853f0a86072a06fc283017a0b2c06f80531451037e351891d14722332063c233154e0eb205ec51b029e0acc13c8e830b3a0a0c14288091352256c05e80df12262a9424387e2817b053c159851b021e00b4141859d1d0609e43af8c5f020a00e424585c30a7a0a1440589c3135a0b2c41280bd00a6031c4708c2f11a102f614880bd19a6013c17f40c79c4a14f401c86b50c82190c2178e17018e3dbc29d41058ebe041410580df850a2024405889312b626a43c782cb04d6244c5b38c2306c233b406f894e821f0acc141814f0a3609e4741859d12260b2c3af823504420a14404895b1352202c3c7889304d62d9c6768361129e1f8c06fc08513ba307c05e872d006206b403987530ee61ce4014816303ee2f4417482ef01be043a159c2cb0b16163c01c814f0aea3a0c1418913050a20244d48b1b05660c9c44942b3846a224a142c8dd1872233211ac36b05f208d41d04283856609c213cc48d0aaa)))) (q (q (ReplayFast.packedGroup 6 0x15942db8cc7016601b4550847b05fa1a6c08c40bd817a005c1ef892d0aca27e45248d4919de34c428a8bff0d36320c059859b01b902ce00b83df0bea0ff405981c50c1502f6698851507be005c49689f9149235246778bff0d3602f406ec029029a34ea05ec01713f20f7c5248d4919de15946988513172e17d43b5806d0b3603dc36580b30e0207240e383a080db03f46408cee808715d46a885fc802f1a6c09a8d310a2627e403689c707be292454f84b900f2010c328865b0a2a005c0598b970bea05bc05e887b0e02356c685812c817b01e417087d501ee0dc45ff8a9f05fe02f421980dc80db047c03681f481672e5c1ef89f9016616dc2388c1883eb0f7c2fa8187149227e46a4876b097205342db800c823f34c428a83df149227e45bc806d1a921dac08f412d80a637fc140812d131612420d8c4b3096a0f6c2cd8028835f278c0a1803e835b12d4259807507c21172010c2c505ed000e00180208357205438f880912b60d640858388833b0abc1ad819b0b3e28320cdc82d1062278c38f86a70b4a0e220a1c8130fbe20244d481428317062c5f340b18a8a0f2204ac35b016100f601e82988013002404a402180420f320c8c3c319cd0616386876e8103020417d417988c61ccc794416b847a05aa0b8cebf050905563b6894480b301644b041419ad2050434140af80ea02ba064c33d01921b320a0c4cb042a35a432885f107c20672054c7d30152255c03a84ea815304b40544131802a3262054c6b10d4602a2096c12b0d460e7c09884cc815f0b54057412b91ba138c4754089802a0b3c1c08236806700dc0198088823f01ec25c402180421eaa087c7b10e4d04262b889c704d104161678d8a81ff003425a40f58d7e39e44ab40eb867a309a070c077059e063414640d1842e095205dc0950175031e0df85f6816f0c0448740b582fe029a056c0ed1271020e32186b480ff0aa44df4071861618ea037c6470c8a1c9a028c0051cf5010e59c8fc510c500fe3ee80c6803b0cec46a401b862e04da008c2a304061e1c13d400f81160ac414e40078d321a5c0088695000e04141a58fd70a1e003c6cc8e8101a6006c201821d0436084417c801d179e0e9c0268d9f02d900767eb814103623abc7b783d11459006e34c86970022001c7eb8105001e3664287834b074e006c0788bcf0ada2cac026401b801e1a6434b8007020a23dc0aa890110f6183c02888ba801f1a6434b8011000e0d2c0298fd7020a1a54489800f008601bc43d8263007e02b400d8b6f11260dbc45482a30f220c1400e403f801e001c34b8699020a39c4008850f1fae020c34a84590cce087401f868b0c66091c65f82dc807f001c34b8083001e1a640088fd708b2199c10b821d0c821a54021806f10f60d2c029850f020a244c05a880706de00fc5ff89bb05ea15d407a406f8d321a5c008850f1fae14b4168806f08b23da4645406f85a21a6434b80110a1e14b40828e710696020c34a8ebd015a1134006842b02fe359c648830d0699010e00780070d2e1a640828e710022143c7eb834b01061a54021852d00de3af4056800d085600a40c1830d02f101be34a869708b200a410e821b05120b341214043801e001c34b8699020a39c40088fd70696020c34a891310f609344498375007207b46d0801b08b200a410e80eb197e3454123880280371a5c34c81051ce200441ba803903da0d2c04186951d7a02b46e68ad1073218ec21585bb06e20c34026400f800e1a5c34c81051ce200447eb834b0d2a244c03f83e1008617cc0d587d506e218ec3458ad11c05001e34b8699000e00440d7801b0b661a5c34c8007001e01bc4548011035e0b4c00d807110862114308883280e31a5c34c86951226004400381af00360c744fb401b8d321a5c00880070a26006c068806f00e2003c34a82d11a0101c62ae8f2f080224ca037c00f02aa21ea007c6990d2e0044003801b035e1a54038806f001e29a444981f700361a6434b8011000e144c068806f00e206bc34a800f14d2224c6b0820b197e0dac01c842f06a2244c29e8d511f5a38c433486411de636da007c06f0d321a5c00880070a26034400d8695122621ec46e88eb0af2003c6a88259016e211c04580e1112635841058cbf06a20dac58080390f0e3eb44168c28801f1a5448980710d2e1a640088007035e006c46e88eb0af2144c037887b096612d40fb8125112639742178361105a20ac1a48787001e0054716406f8d321a5c00880070a26034412b806e81a3156c4f2406f8d2e1a640088007035e237447582d3108e006c06888930d2a244c037882d0f0e3a14158886081a31a6434b801100e206bc1938b1503ee38e46698d5109620bfc10d818301a23dba037c695122615e434c8c6f1cba29541a88b150cd2334c33040518d321a5c008851305ae009c25984b51b320f44740804d191e078c0c1810e805f2284163889e80370cbc34a89130d2e1a640968011000e06bc47588dd0af23ae441589c3105a1df43f4865f1bae0504180851305ae009c47a801b10f637242818a6b0d6e098c6b0853d096612d417a83c307a2014c5ff804d05b2078c357824b0722087c0b782810bda0a9442d401b8d2a244c34b8699025a00440d788dd0af2375c28982d7004e0b4c423831d11520b343af8a6b05160a2429e818309660f4400640078d32) (q (ReplayFast.packedGroup 6 0xb34457884d0d8a238a166cb1d13ea00bc3a4883e818f07d405c8333180615bc0638105059a1a7c21342cd83b60a3616684b4820b02e4082828c8597226452788e2851b02e4601856f05190b062b784b9058211646b740b98aba001405c8bf900f2065c16582d103f502e6002855d059602e408e82d18ace143425a40b98aba047416585670a1a02e4166c1251d3a12ca05cc567140202e4165850d01fe01e402a818303c6068409180371d62064a165c55d0595093e1478183051e062412742cb8d9a02e412542a18682224a05cc37901710a3612580c798060ccc32d83e1018e12e2082c343068a0152027c03b050e01dc08d8d8d01ba041454f84b916de0014489828d009e14e2082c34302090a36150803b059a046c23b8d8d01ba01dc14382cb055e0144506882b0f1e224c605830318062abc2b780c509720f54146817f0c7d0b361998c0a859707fc45186191135046e08d8ebf03fd08d62ae84771ec207ec11a8d6f08b23ce2163c2c117fe14e429b844b1b090b0625a84b90b62112c29942bd8cc600a454f84b501fa1b320aec55d057a05744d986d90dae15d4299842b058238ea0aec15d0db10b161e885b6855b15743668bf90cae033c5eb847901ee0ab20aec57502b903c62ae8bf915b203c4161cb6f097105762ae86cd0a6e14cc1618bf915b210c4078815d18dd0b0e78482c18d3e028215fc7cf0aa10af62ae86d103f62aa42ba86d881a301e44e9892d07c20f64014800d034e03420c2c32704aa308407b8184825310c431c40af8a2a02bc34f8015029e04a424442bb8d3e064a15bcb07056d05f637b817d067e18f424689b2856f079c71880f70a5d0ace2a1853f064a1c4c3cb41338a2212d4570813285630604155c1a71ec90aa612c832903ce3f0a152c14f02ca03dc15283291f4d0a960a78e25053e10ac6b0806700510a7e72f80390b1e14ca040cc21199e18e42178431085603dc01c8d610101095633d8b04844b089431c417d8dee155c3674159980a16b2094cc9f0252049c12a802902b205f47d3421d8c1a1c2a0e6c9a901ca2a944a24097829e002628d8afd0912002414f809683170d9c1b48b428187053c32f86f7043a198c22a818a80cf033c0f7810300ce10c429c40978a1600541528097018600e400480fd03990a9e07b83a2812f025c152c50b0c05087612c821d1e8d0a8e2df81f4853f0054245851b15fa11cc56a429d885e14ca13fc0cf0a6d085e3348d408183030429285c480133334004418b8dee155c2e54109821207d208ec1fb0d9504260c5811d021233bc1ef85f502de24b4029813507d20e7c43d821f08c9062e1f483df125a0f2c1f483df125a09fc0de411d87d224bc08e8cef17fe0f7c4fc898f07090476698892f000a005c09a83e907be135c28681f5023a062c10b83cb0d4d085e48988091352010c75c411d8a7a07d40f086411442320410b829d0d4e001c150811c853b244c4058809138626a435a8db51d710a6e07b82fa8533155c36642938aae14ca0f8c5750a6506160f8803882bf1a3424c84970a661084318822902be0612148c55714010a0e1b3873284ff0a9c0d8427d877e177a115c28b051e063410a41138456044a13dc33304f30a2c144827780fa04de17f89c1026d09c634f805084df276c136c1bd000e32f20d2c51513c900ce0d280330a6d09a65cc886084170234384411b855e0aac10540dd82360372008c35b0021042e154810a82b314540ac417d872e05f2133ce5703e9015628680548173099c05c41a18a460682132c2cf0c11096e013834e815f145405742558a1a0dea128c93d03e908c62b782be83f3195453041e989da07d20efc1df03fd066e40f819a808b342c0038893041206f40ff8bb9060a07a4531882b10621e3c38f823105d2006c1c3804503f2057c4cd40ef8d4e18340778f76800f001c2cc4051800e0142127c0071cc5037e00380de849b001c5fe424b800e1a0a123c0070999090e0038526847b001c12840a5800e029211bc0071b5908d60038ee88463001c6fd422f800e386a111c0071b55088600384f8843f001c4024215800e0b8a106c0070df9082e00388628413001c47641ff800e22aa0fdc0070e0107de00382de83eb001c48741e1800e1bea0edc0070a51072600388de838b001c46741bd800e21f20d8c0071091066e00388f88327001c491415d896a12e42808c768077001c6b8803b115505562468418826f05a43ba411382aa076a074ca9f022502e625c815d07c217bc79740638dae066c662404181721cfc01e806301d204da01ec041007902e63a28733149608c414e404789de28e405c8499169100064ee826b008e00045a4414d89f631b467f413f86ce32c2096c327051e0a2c1648192823f001c3504113822606c207fc11301fd046603e8c4a821f00ac68d410b84c6308a083c62b0c5a176c21c8469021e108a07bc36b09b1038e085813e81bb00b4044c51501123d8205ec2cf04ed02ce1828265057620b441588310efa1e3c38f8a4704fe0ba46f7838904020e1c0de80e30446041c127406d8d4e20244ec80bf12d1005e05989f9002e01b405e8c10816727e403683df0b6e18cc05940bd8aca166c2af8cee80db0f7c00b8a4913f23524677856500da166c05e814d03c101b605e8d310a2a0f7c00b892d13f229246a48cef17fe) (ReplayFast.packedGroup 6 0x2dc0058907119a23746e0890109ba30e450480428017155c19985d7005e0a444eb8ee51382196c4ef841d001610cc29a40b7809e006c48388cd11ba37046a28c39101226a407286d7141a010c3348557005e0a442ba83330bae14d477282ff0cb609f405c816b0c15013e15d804e811f224c11c826b0fc626243d2404f809e244a034c79b03a607540c489ea809f07d44548193011e237400d804f105a278c05b88cc809f01a42fd86210036054446684dd04a2224c02786a71ab22024135895b1845023e034808f032502de1288c3880d30aec48980690036035c0ff81c5016e09340e48893092a29ec41680df0e75035e034890711ee173c128889311ba006c70688cc80d30aec034801b019709040fa40c58666312c14482cf003901a60c98291006e08dc5568333003601a400e8c4b049e04dc0bf8029174e3dbc22c85b680d30b3c6f280150512345c09b821b00d2246c1fe83cf02a901ae328806a811f155c062808f0b1e162c1ce80d700720cdc4e6406b8aae032c035408f8cfa19ec769808e819b194409480cd01ad03162ab808f073a0312047c67d0cf600e40698535085618cc6af405d8b06023c02e40d792ae0892062c557052610ac2188d5d005215ec06781ee806f00dc00d80c504e6092a065c42b1e5d031601b824b00f719440b2855705320a7c2158d5c806f241c01b81f500f61a7c207408d8d3e38ea03dc8bb03ea006c46684f31152013c48988dd1b8201ec36b882d13c624fa03dc1f50ce20944621880b1012256c026c1cd11260944135897703860e4c1054037803600dc026824a80d71624149404d8b12155c026853705e601460678d62809b09142ab80510d9a14cc19b838c806f07d4489801b03ba00dc151804d0d4d01464e386c115e90136404801b006e241c46e88cd1b820394021c809135222a40a8887b12b6202c14a82630216070c0468393128d00de0fa824b048a006c1998269167a09940c689d302322b9a017c06b052100767ab807d15cd006e0028037003607ec6cb401b800a244c12580430a02007401781bd03fe006c449830506aa157425a8053009a15d4137404d8aba2b5c1e88501096a0a341188537018a035c026891b01962e2c0f282168087007401781bd03fe006c449830506aa00dc104824b00a207243cf8b73105a06c43be8515003a06f40ff8893060a157425a805304d900be021824b005e14042ae84b5003603a4416877d00f6228c306869f114901ee00e800700a6006c03d8a79111a183434f888e80f7087443a4043849600bc2ae8ad707a2140425a801b051a08c400e80370a6e031406b804d1236032c0f2811d1a160c1c6a083030cd2224c5c7894e805f007401b800702561a9c405801b101226a43c7855d005d00ce21882c4805f2c742ba81b9005e39d429b83551ea9006e489803701e6092c00d80370a0200742ae807b01f9006e021824b01ea20c438f882f0fbe00dc0288209003a06f40ff849f0d62157403d81b1043e0ae409c803306a22c2c00d80f081eb00dc02880f48087092c01b801d0aba03cc03d80430a0203f656b8f7f0969010e01b824b003a001c09580430d4e20244d480f5839600ca078c31501e101ee0d28d5d023900ce079855d003a03d46ae833707b6069425c8bff00f600ca07ac55d0239010e2ae801d023a0cd46ae83db008503ce0fd84ae81e316a460082be81d315d458e40b9834e182a03ac0cf1b3212e4259807503b502a643d884709d62592011c4b307b6008c5ff80f080d7033c4e34037800a03a405c85110ace00dc4a0823115ae01d41e8806b01e6159c4a08ad707a201ac03a823100521444054895703ca18ec2c4869f0a6e394c06b40f3851a00a46ae81e305f2162420e84330a6500de0fa891301d202e42888567073e00dc05485110ace007423381a5096601d401483d117f208640358a8f032604c411b40a9895e069407a8d5e806f02e42888567051a007407480b90a220a8c2b38467034a12cc6ae82bd07a21b34054821b042201ac35381a10246202401b89a91d622a1c0f8885881d302e42888567035a092a05cc1f5003a02e407440f19aba0af45cd86cc81d30494078880880472ffc01180fd066a01ec074402397f207bc01180e881e3256c4d480f301e214342b3801d17262ffc29c8537085e15d42c78039020a2c740634105820a2702079c0f10a1a0074079412589d60e52079c56709663dfc5c940f183ea007415185670172091c35388091352256c09280f115b2194408280c7163a0a5c2ba86690a6e18ec079820f068d03c600e82a30172091c353880912b626a42b380f1020a031c58e85750a6e14cc5ff82c281e3049400e82a30172091c353880912b626a42b386cb17f207dc0638b1d0aea14dc078853283ef2f5c0678b6f1b0a14da092c01d054602e412386a710120494082819792b60a82092c24b003a00640fb85670d961b34163865d024a2ffc20184b90b620f642f78533086600dc12e81d504d1049629b8d991b0904162b38d5d058e26345f68b690a7102e62b384ff0b122ffc29b401d800a02e4601856f003a363c11a404f92260d54449401d800a00740cb81fb003a013c05c40c7915e0b2c426404f980615bc199842b024a0b0200ec0b906660c1c601830303ea013c08280c70462087c3538809102a26a44ad871f003a))) (q (q (ReplayFast.packedGroup 6 0x7e55585a70b5205e400f8c04811f008c0468075119a011447584ef10f60a8c353880b101226a43bd88130fbe256c085809f000201444ba83c50d7e2b84134405191d62b7404f800b06fa088c04789c71556036460285a90aea0142000cadd11263c5c1b08a1f0001023e43d826311d60a8c005837d0d620b941968223138e0524067810300a6099c06d828080eb0234011855d17ba157401180cd008a023403a828d09ae0a8c4d280b280eb157411181ad138e141403a404b8a0a012a046c023008a211c06482b5018a1a9c40489a9140e2eb404e808d10f6039c047408d808a23ac15a86a7101226a44838add10261f7c4ad880b0fde1dec4d688cd004617841f1858d0216030c046894e8187081402f800b06fa1ac41598a3d17422aac256868d092e1ccc39b87150f2a1fc438687b3064a056c1d8801f0c9e18ba04ec0c5008a032442382b50d4e20245038bad12b6202c3bd89ad119a008c06f887b0186218404e869f11260ef448040df80be0f8c2c6830301bd03160118287008a008c4758847001621ec5fa8809135203140ae832d06a2157412986cc81cf002c19e83f904f60e3c17d807d019e3a3c4e389750445037e56c816f0a7a039c5fb40d5802e09a2066c651001627e40a0405180160cb402885368047002c01180d5019a011415180e900f704ac03d40b381661574282828c819b008c00588f7019a024c2e040cd91ee033448385cf00160cb401182a310f6098c06f88cd18662374074c69f1241037e11b804511d623dc00582d50aba1b3406f84590c32198c45d8259043633d206fc55d00162e0c259804b8096237206ac0930cd5032e0eb80d68047008c11b409d80160cb469a80cb0ac6158401481e715d20bfc1c78194811f023478b408789821a9a011c087008a008c052809d11ee233442388eb0142224c1b082b50afa1a7c3538901101620242e689a912b6023a04ec087008a008c052884711260ad45b140878016021c1648023019a09ea043c0d50046011405282a30d4e204c3ef880912b626a4405877b135a23344758087057636c2043c2a311ee241c43d884704c605d402f822d010e299404e86d5040a19bc5e940d58046011405280cd057636c415186a701aa202206dc2050565035e14e8efd0a6d035650389a916360982066c0cb0016158c2b089570052079c15b40cb80160cb43668bf917ae10bc31b80f70b25032642384fb11d5008e02280c9044204ac06682a303361a7c07788091352157401180d48167011472e80b31ce903262ae80cb0496011406482a30d4e20244d480c481ab140425a8e5d17fe2912064c00b019a032408f40cd801608c412b40cb8016032c1a98a9f0192064a065c24b008a0a8c065855d004621ec3538809140e256c4d488dd108e02840458cc916623ae436a819907d60ea2011c501004612d2065c00b065a1574156827f17f1031644980b386c2057203dc0a116c6224a022c00b14620112035c8cd09e622ea022c193046e01ec03580450d3e135c00581dd016608ba035c00b146201aa061c00b067a335205dc147001501ae0c9869f00d502ce061817c80d7092c03582a3008a002c46688f71b8221ec13180b300f6241a059c61b0b9e21842f5805300be211c0a7815680f715ac005406b8aae03ac00540458476002e002800a806f085413c401b8f722322005c037001607ec21e819300f6006c035800b006e18840fd85af03fe244c4498355008901ee00d800b04e1006e00581fb006e10f40c9801b115101ae01b800b03f634d200dc06b0036233409e869f001601c648980a11d8901ae00588ea806f07d4454801b001600dc4758377119900de4548809135201ac0058913006e38ec0fd8a7b078a224a035c0370325013e44e84ef114100de00580370d3e22a409583b91226028458e40378d3e002c0fd83c5001607ec01b85630ac23574364801b019600a410d801b018a08da01bc01b0196002c199811c805f079c038400b83ea002c0358e0500d6002c6858037009e00bc03d86510a0e006c5488299090a10f42f8830315361b0c0df83d308ba03e405988cd10f608b442340b3802a02ea035c04f005e01ac03dc00b060e00bc34f80cd00f6244c43d8e3b0dae22a40598892819b0c1c4898e3b0dae08fc416407b806e013c03d802e817338ec36b882d13c602de0f486a680f7063420f801b0aae162429b8aa900fa2bcc115400b809e01ec005404d81aa2182005c037005e141c02780b700160a8c026811a8017244c05b8e3b00160b94017801b1152241c4668d45120221ec2ea86d704c620b4415883108221df439d87ef0e3e08042ab858902bd02de34f802e8017002c027404d8666006c20f818d045601f44eb82ff138210744ef879b1ee200e40e7812709aa104c6b58ae70bf100be027802f00770a8c01d841f023500be0fa804f003600bc02680b7115e234c4718c3910161dec44c8111090a07cc44040b7803602e441689e30d4e02dc0ef40b9809a013c0178297163a19a42ba86510c76155c14c820f019a05a424240b78036013c017804d060e2334328859d11ba224c26e8c3904d60a645b1880b10120c0c2c0878f1352256c3e68aaf1846293c06d404d809e01ec017c8a9005e244c00d8043919a241c46e8dc1112630e4135880b101226a44ad8c23009900be489804f0036) (ReplayFast.packedGroup 6 0xd8405c4035807210ac01a8c111d4100d601a858b197614d2024c357000500fe03d800b800612f44498193081e04d4049800b0b3a004440480b68017000c46688eb0016150451b830319aa013201ec063013500e60138c111e3900c6001850d01fd00461b0826b1352256c58d8c2313ba1f8c388400784ea000e0fa887b00c2102c36880310632000c00380810bc200442fd8d450406098c0e880950efa1e1c4f18161036e21e401e86a70f3a028c0464031800622a2008c00503ea244c0188003000e018443d89011152233401c801103a2278c25086a68063000c003808101d207d447589130006001c43d80610062013c35389e3007100c64898003000e21ec018812b11ba1a9c40489e3011e26a447f40398006351410188a88063000c0038081026a103a015c5550ca610ac0b2829e802716247a0400383ea001403082a3122621ec00980310056000c06a80588063098c46e81c11b820a14466805110162024311805d13861dec4d4895b05ce308c036402b90f6244c01c8013000601640da802b0bf601ac46e88470d4e02a440588091126270c3bd87ef1352256c5038263011606cc580810b00b601fc6648199158e1b542c08737006225143b3877312ce068c11480bf02c6233421d80d9120d00e643d89130026000c02c806b0d4e20244d4895b0152224c085880b138626b446e802b00ce241c1f68039119a37046158044807314442a98121096604cc0d381811d5e0f84059402b80c20014151887b0026000c01588eb122617ec09586a71012281c4ad89a9108e028446e8263184606cc0588b3100ea1b52015c0130006244c1be809f005623ac09586a700b2035409580c2805723ac009812b0d4e244c1be809f1016000c02c802b101226a44f180c31126028446e8aa50162012c01f89070a7a0ac408040138d3e000e001806080131f0c73880388007240420b82a3036a002448080c50b3a0df404b80ef119a21ec353880b000a244c4e1884701021784131807f0c261a9c405877b0b1a20244d4895b036604fc13189c3196e017c409874b10221fb400989fb0ce611ac001868d0932125c302819f0e09000e353880b138632dc02f89ad009212ac3d2854900062c42009c72d0e6e1d6c39280e3002503be04080c501d3154c240840e812f21ec00486a7101600ac449808112020314074826300ce241c5de8dc1018a03a404b840e80cf0b540a782a50caa3044712832b00cd025e16a809681d30204062851101d1002648084170d4a0022075c58306ca1b62004c081001201ae06488dd0382139c1f488ba8013031404084d701d2032416a814f001201aa064c4d7108e07a427e8d3111750316030804d000a21ec4758913018a03bc1e580eb0d4e202c4e18ae310261f7c40489a90102240409f8cdf04c602c456e8907128a01fc064896680ff0c7c35b820700fd032621a85451ac21ad432084410552169c0148575019e0322061c8091352030c05081ae81df0014030887b11d60df404f8913054603ac07880ef119903c6151808107d2103a077c2a30a8228dc18f86a7101226a440987df1556050c40589c319862b8c04085e1120202c409f81590c9903ae04084d709de2334074cd31081d031643d806111d60a8c06280a911250316151808109ae13bc27b88cd1a62031444240e7889220244ad8e8481bf19c436b40db86aa20240d589a906c6307a054c02b1369018e30a861310a5013e277804f10de02a4464831906b602542ff8062819314ec217829a8163202c40489c313522b8c1f680b101921c9a062c02b10161a9c47584f71182031445c40d98aa61f0c73884e5007203dc23a40cd87062bfc39940c995ba1ca436a86d70afa0a0a062c02b0f0a043c2ff8cec8003000412440c380023aaa05dc0011bad02ce0008664815f000410640ad80020782054c00111a102060c98059800a244c040887b00b20004475891111520c6434f812b033a290202cc059049502763e1809184aa0eea02cc00100b2154c04088a9122221ec34f8091006601940bb8d3e8123000446e891110f6020445483191bae377440e882110361e1c4d48b5f097e0a52047c8a106b6080a046c9a906b6283436b89dd022e12fc5a4408191ee08dc43d808100c21a7c475837d014204ac46e86a703d6202c404881313c6270c4d48a070fbe2a9c4d18f510db208cc393816703161ccc2368b3081031a7c000806100b2154c2ce849f11ba024440588090fce270c3f7802b1352256c4d18893011e1ad435b8263036602b421a84390886092c046884712fe0d4404e890701023c1c333409d8b9e264c2f6862f0cde05cc089409181520234125408f8c82190c040c081184213942c780d6811b016416a80ae80eb11b433b405983ea23340c982a311ee1a7c0e0887b0d3e1a9c405877b138626b403089a300b2188c46e40618002244202cc68f0d1a174c2e8817b00b2178c14040518642152c030878c808b1a9c4048a0713520454036402381ca054a00fcb7b1c49002e0528093116900060fa800512260234000800b012609a4046800b0002024c01180bb081d000603a808d013e008c022800b06fa0a8c475887b119a13bc353880b1012204c3bd89a912b61f7c56e810b00020f14028853d12ea1afc5ec8aab0e6e1d1c5708861011e103400f80a10af2024434f8b1f1991)) (q (ReplayFast.packedGroup 6 0x71c15340118026001c0088243119a021c40588091386281c01189131012281c4d4880b1386001c009800b005e1a7c023802d0aea161c29e85551c4a1ad4041804503ce018c3208e35024500b6506825e8047004c00580350059004600580130d3e00bc12580070022008c01981251ede0034405863f13862c8c35a853d0b0d00ae0058067000e01dc13b806a803b27043d082fa80270014030802b0082064c026805f119a103c01c8007001600f400980370a7a15542ac8083010a00740298049072a0f0c50b40378016017c003804b010600dc042404b87ba01e2009c1930016026c009811e8083064c00380c8807b064c026805f0056233400388eb014a150410986a7146e250c40583030c8226b40368191009100de03e80368073064c005807b009900ae0c9802b0072103c084804c807301040c9402b8326002c03d803d026a047a014c007135222744538839113e0394615805d019a01bc3aa86b7021a0c0c01c8c62804f02845af401f8d3e001c0058041003e08540138047005638940418029019e00da023c0071012281c5d6401f80be00943298c110106033c04689c1003d01060058007013201a403a8040808b020c65f403980a60102013c02700ca020200dc35d01bd002600d80b70012116c712803901ed00ee28680070016154c3e18d27096900de4e08d130a6d00d600d80b70196190466c402f80b60aaa016c00b000e006c05b86410d6a14f42a080d700120c4c2ba8e69161e2102011c097016d00463208011016e3084069801f0ab6157c041802f0051007e06b853913be10ac049401b86d607b40534015812a02ca003c061002a08dc005800704d2007c016804b004605c440589c30c821ad429e86b70606006c60880ed101226a401d88dd000a244c45488cd1a8a0704483831b0dae19c4021401f8be217cc1ee806501063894014801b819e01cc0a58102802b006c0058051006a092c00a802d000a02bc00380230a36012c12882851016270c00f86b50a7a030409788cd0a961adc40a871f101226a448988a91a8a23745ce831b07161b5c1138042803f190405d8011013a034c7d4801e8037006c0c940238d3e0aec00dc0230099001e003869f005a0014489801b006e002c0228268806f00b402880350112092a008c641012202ea003c005005a244c00880070037233447588dd06fe22a2008c007025600b40088ebf0d4e20244d4800500e100460548010800f00b40028913008e00dc25e88eb009e006c23f84ef06ee15044058809102a050c4d689a912b61c7c4ee8006808f008c0c94037832602a41f4890a800f027c157835b0dae001c0234003806e000a05bc185000502d60688002808308ac0014007800e0102059c12d000502c605a80028153038400140a79862000a044c0890005028e0538002813707e400140998276000a006c00d0005025e1e08002812b0d4c00140939df2000a047c007064502367108002810b382c0014083991e000a040cc91000501fe599800280f7269c0014079925a000a03bc73d000501d603c800280e701cc001406d851e000a035c28b000501a6198800280cf0c9c0014065831e000a031c1890005017e0c6800280b705fc00140598592000a028c2cf00050046001802d0021013e1ad847e80973a0c0014045800601dc28a8f61096e157c2ad83d10052382c0c18f6f04b500fe35389c5010500b6001800b064e00b43838044805b08dc01f80028017002c128800b005a2cbc001802d008b024c13440398cf63eb2016c00b0982000c0168039049500fe016824a8063095c0014023883e000a008c089084d002e030800b002200c4011880b138600fa018c00300620044005803f1042278c353826901c208f201fc03f008a3e9201fc00300620044320803e808b00c4008803904d1010e24a8044807f274c13440398d26000a018c0110495008e353869f03b90046002800b0022005c02780390046010c48940018006190400085f307ba0f4c0c78187013200a2011c003001600440fc8017009e1a7c1838285101620244e1895b004619047d24023800600442f885f307ba0f4c0c380290bb2026431f8893010a294a008c005009e0044321803900620a1440589c31d12244c6ee804b00462a5a018c003009e00e401880dd046d00c60928197101100460188039050a00fc0088236807f00c401c804f050a202c4e18fa48023224c32080390062013c057800b101620244e1895b1d1214f402c859d007e0044063403f8006146c00a82cf00d2030431d814509c900c611b8003001600cc34f804f01ba049440589c31d1214f4028803f0061012e0ef8cad0095016674a88cc809f0014001800b01261a7c48988dd009e224a008c04f0021014603d8912809f039c423404b8352221a01fc003002e069c0bf806502da079407d4023903a03b4353880b101226a43f789c3004632b4188889f113a03ac24a806d046619c40ec8106804726a44418887111222340a8864b004500e634f800b800a002a01acd470005002e03089131202000c00588a90326224c184826b081e2c6430a88cd10c202f442389ef029a039c06d402593a6000a005c061122600fc0c9800b0072155401280348017000c449800b007e064c074804b0ebe3352025c2851012256c48083bd10c100e60c98893007e03a420780030126) (ReplayFast.packedGroup 4 0x3ea01840028007001a00040108013002208f435388130e96202450389a91016270c4d68019002a002c34f891311ba039400f871b092a045401489070006054c18186470d6d0006009869b000e00340098b2f0016019c00c869f11ba005c0048001122602fc003800d0022004c597823d103a0df400582e500321a9c40589c3135a30ac04781fd000e004c008823d001a2cbc35388091352006424a8a07022a039440589c3135a30ac38d88130e96256c3f7837d04d210342fd884710c2241c04587bb0386033438e8755021a318c055805703760edc00786d30c590006005800d04d200443208001026e17ca00cc0151199005e0068007165e004c008823d0d4e20245038bad002b004400680d50025004611b800d800a004c003800b001a08f403d805f004a01e41ca864108b2202c041808513861ad429e801100fa0072008c00b00be004c012807908b202140038017003202d2006c013000e0044321800d0486233400a8251103a00fc35380ed101226a4489890711520c6c00d869f0086237200ac00d00220164015400d801a02bc1258013000e1a7c09288091352244c5af80270aea00ea006c24b0026002c033809501620164051803100fe005402a800d015a0ff41628d95084a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h27 h45 h52 h56 h58 h59 h61 h64 h120 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),Z1778,Z2607⟩,⟨⟨(R Z472 u66 66),Z4062,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2847⟩,⟨⟨(R u70 Z679 70),(R (R Z4154 u56 56) u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1480 u89 89) u125 125),Z2251,(R Z3315 u120 120)⟩,⟨Z875,Z1590,Z2399,Z3570⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3876,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,Z1852,Z2700⟩,⟨⟨Z528,Z4094,Z528,Z528⟩,Z1375,Z2121,(R u123 (R Z3050 u91 91) 123)⟩,⟨(R u71 Z723 71),Z1500,Z2270,Z3341⟩,⟨(R u27 Z916 27),Z1634,Z2439,Z3616⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4024,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u6 Z1921 6),Z2753⟩,⟨⟨Z578,Z4112,Z578,Z578⟩,Z1391,Z2183,Z3199⟩,⟨Z769,Z1523,Z2341,Z3415⟩,⟨Z972,(R (R Z1687 u105 105) u113 113),Z2482,Z3713⟩⟩,⟨⟨⟨Z440,(R (R Z4044 u56 56) u120 120),Z440,Z440⟩,(R (R Z1215 u72 72) u120 120),(R u7 Z1965 7),(R Z2801 u120 120)⟩,⟨⟨(R u6 Z642 6),Z4130,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1425 u91 91),Z2228,(R u123 Z3243 123)⟩,⟨(R u1 Z806 1),(R u27 Z1547 27),(R u109 Z2363 109),Z3491⟩,⟨Z1034,Z1736,Z2541,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R Z1797 u67 67),(R u123 Z2640 123)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R (R Z1317 u89 89) u122 122),Z2038,(R Z2856 u120 120)⟩,⟨⟨(R u7 Z691 7),Z4159,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1485,Z2256,Z3319⟩,⟨Z882,(R Z1610 u64 64),(R u109 Z2409 109),Z3578⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3881,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1122 7),(R u109 Z1883 109),(R Z2721 u61 61)⟩,⟨⟨Z551,(R (R Z4098 u56 56) u120 120),Z551,Z551⟩,(R u27 Z1379 27),(R Z2140 u58 58),(R u123 Z3084 123)⟩,⟨(R u71 Z730 71),Z1509,Z2274,Z3373⟩,⟨Z931,Z1638,(R Z2458 u64 64),Z3633⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4029,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1158,(R u70 Z1935 70),Z2770⟩,⟨⟨Z607,Z4117,Z607,Z607⟩,Z1412,(R Z2195 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨Z777,Z1529,Z2346,Z3434⟩,⟨Z991,Z1707,Z2486,Z3722⟩⟩,⟨⟨⟨Z450,Z4049,Z450,Z450⟩,(R u57 Z1226 57),(R u7 Z1973 7),Z2806⟩,⟨⟨(R u6 Z650 6),Z4142,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),Z2232,Z3291⟩,⟨(R u65 Z824 65),(R u27 Z1553 27),Z2368,Z3512⟩,⟨Z1041,(R Z1745 u66 66),(R u52 Z2554 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3862,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),Z1803,(R u52 Z2651 52)⟩,⟨⟨(R Z496 u3 3),Z4085,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1321 u122 122),(R (R Z2061 u72 72) u120 120),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),(R (R Z4163 u56 56) u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,Z2262,Z3324⟩,⟨(R Z892 u66 66),Z1622,(R u109 Z2419 109),Z3593⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3886,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1129 7),(R u109 Z1895 109),(R Z2726 u61 61)⟩,⟨⟨Z555,Z4102,Z555,Z555⟩,(R u27 Z1383 27),Z2161,Z3158⟩,⟨Z746,Z1513,(R u109 Z2317 109),Z3380⟩,⟨(R (R Z949 u67 67) u91 91),(R u1 Z1647 1),Z2467,Z3661⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4035,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1187 u8 8) u56 56),(R u70 Z1944 70),Z2784⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,Z1416,(R u123 Z2215 123),Z3211⟩,⟨(R Z786 u72 72),Z1534,(R Z2354 u45 45),Z3445⟩,⟨(R Z1001 u116 116),Z1721,(R u57 Z2496 57),Z3750⟩⟩,⟨⟨⟨Z457,Z4053,Z457,Z457⟩,(R u57 Z1234 57),(R u71 Z1988 71),Z2821⟩,⟨⟨(R u70 Z664 70),Z4146,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2236,Z3300⟩,⟨Z847,Z1569,Z2374,Z3522⟩,⟨(R Z1051 u69 69),Z1757,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3868,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R Z1848 u116 116),(R u52 Z2661 52)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4089,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2074 57),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z714 71),Z4167,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2266,Z3333⟩,⟨Z898,Z1627,(R u109 Z2424 109),Z3603⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4019,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1144 71),(R u6 Z1914 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z574,Z4107,Z574,Z574⟩,Z1387,(R (R Z2168 u105 105) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z758,Z1518,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3386⟩,⟨(R u52 Z955 52),(R u1 Z1656 1),Z2471,Z3696⟩⟩,⟨⟨⟨Z431,Z4040,Z431,Z431⟩,Z1200,(R u70 Z1950 70),Z2788⟩,⟨⟨Z633,Z4126,Z633,Z633⟩,Z1420,Z2224,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R u27 Z1540 27),(R u109 Z2359 109),Z3471⟩,⟨Z1019,Z1727,(R u57 Z2503 57),Z3758⟩⟩,⟨⟨⟨Z466,Z4058,Z466,Z466⟩,Z1283,(R u71 Z1999 71),Z2843⟩,⟨⟨(R u70 Z673 70),Z4150,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1476 u89 89) u125 125),Z2241,Z3309⟩,⟨Z863,(R Z1585 u91 91),Z2388,Z3563⟩,⟨(R u6 Z1060 6),Z1773,(R (R Z2593 u116 116) u122 122),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),Z1780,Z2610⟩,⟨⟨(R Z473 u66 66),Z4077,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1294 u58 58),Z2005,(R Z2853 u120 120)⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,Z1481,Z2252,(R Z3316 u120 120)⟩,⟨Z876,Z1593,Z2401,Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3878,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R (R Z1874 u5 5) u45 45),Z2704⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,(R u27 Z1376 27),Z2124,Z3052⟩,⟨(R u71 Z726 71),Z1502,Z2271,Z3351⟩,⟨(R Z921 u3 3),Z1635,Z2442,Z3619⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4025,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1153 71),(R u6 Z1923 6),Z2758⟩,⟨⟨Z579,Z4113,Z579,Z579⟩,Z1393,(R Z2191 u59 59),Z3200⟩,⟨Z771,Z1525,Z2342,Z3417⟩,⟨Z978,Z1693,Z2483,Z3716⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4045,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1967 7),(R Z2802 u120 120)⟩,⟨⟨(R u6 Z644 6),Z4131,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u91 91),Z2229,(R u123 Z3244 123)⟩,⟨(R u1 Z808 1),Z1549,(R u109 Z2365 109),Z3495⟩,⟨Z1035,(R Z1741 u66 66),(R u52 Z2545 52),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R Z1798 u67 67),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u27 Z484 27),Z4082,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1318 u89 89) u122 122),Z2042,(R Z2857 u120 120)⟩,⟨⟨(R u7 Z694 7),Z4160,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2258,Z3320⟩,⟨Z884,(R Z1612 u64 64),(R u109 Z2410 109),Z3579⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),(R u109 Z1886 109),(R Z2722 u61 61)⟩,⟨⟨Z552,Z4099,Z552,Z552⟩,(R u27 Z1380 27),(R Z2141 u58 58),(R u123 Z3085 123)⟩,⟨(R u71 Z732 71),Z1510,(R u109 Z2304 109),Z3375⟩,⟨Z937,Z1639,(R Z2460 u64 64),Z3641⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4030,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u109 Z610 109),Z4118,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1413,(R Z2196 u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨Z778,Z1530,Z2348,Z3437⟩,⟨Z998,Z1710,Z2487,Z3742⟩⟩,⟨⟨⟨Z451,Z4050,Z451,Z451⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1976 7),Z2817⟩,⟨⟨(R u6 Z651 6),(R (R Z4143 u56 56) u120 120),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),Z2233,Z3293⟩,⟨(R u65 Z830 65),Z1562,Z2369,Z3517⟩,⟨Z1043,Z1746,(R u52 Z2557 52),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3863,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1829,(R u52 Z2655 52)⟩,⟨⟨Z501,(R (R Z4086 u56 56) u120 120),Z501,Z501⟩,(R u27 Z1334 27),(R (R Z2062 u72 72) u120 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z701 7),(R (R Z4164 u56 56) u120 120),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2263,Z3327⟩,⟨(R Z894 u66 66),Z1624,(R u109 Z2420 109),Z3596⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2729⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,(R u27 Z1384 27),(R (R Z2164 u105 105) u122 122),Z3178⟩,⟨Z749,Z1514,(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3382⟩,⟨(R (R Z950 u67 67) u91 91),(R u1 Z1649 1),Z2468,Z3670⟩⟩,⟨⟨⟨Z421,Z4036,Z421,Z421⟩,Z1190,(R u70 Z1946 70),Z2785⟩,⟨⟨(R u109 Z622 109),Z4122,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1417,(R u123 Z2216 123),Z3231⟩,⟨(R Z787 u72 72),(R u27 Z1535 27),(R u109 Z2356 109),Z3446⟩,⟨(R Z1002 u116 116),Z1722,(R u57 Z2497 57),Z3754⟩⟩,⟨⟨⟨Z459,Z4055,Z459,Z459⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2823⟩,⟨⟨(R u70 Z667 70),Z4147,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2237,Z3302⟩,⟨Z854,Z1570,Z2381,Z3524⟩,⟨(R Z1053 u69 69),Z1760,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3873,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R Z1849 u116 116),(R u52 Z2662 52)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4090,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2078 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u71 Z717 71),Z1496,Z2267,Z3335⟩,⟨(R u27 Z900 27),Z1628,Z2433,Z3613⟩⟩,⟨⟨⟨Z368,Z4020,Z368,Z368⟩,(R u71 Z1146 71),(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z575,(R (R Z4109 u56 56) u120 120),Z575,Z575⟩,Z1388,(R Z2169 u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z760 u8 8),Z1519,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3388⟩,⟨(R u52 Z961 52),(R u65 Z1670 65),Z2473,Z3707⟩⟩,⟨⟨⟨Z433,Z4041,Z433,Z433⟩,(R (R Z1212 u72 72) u120 120),(R u70 Z1951 70),Z2796⟩,⟨⟨(R u6 Z635 6),Z4127,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,Z2225,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z798 1),(R u27 Z1541 27),(R u109 Z2360 109),Z3472⟩,⟨(R Z1025 u5 5),Z1730,(R u57 Z2505 57),Z3759⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4059 u56 56) u120 120),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1286,(R u71 Z2000 71),Z2844⟩,⟨⟨(R u70 Z674 70),Z4151,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1477 u89 89) u125 125),Z2242,(R Z3311 u120 120)⟩,⟨(R Z868 u2 2),(R Z1586 u91 91),Z2389,Z3564⟩,⟨(R u6 Z1063 6),Z1774,Z2594,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3841,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1074 6),Z1784,(R Z2620 u59 59)⟩,⟨⟨Z474,Z4078,Z474,Z474⟩,(R Z1295 u58 58),Z2022,(R Z2854 u120 120)⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1482,Z2253,Z3317⟩,⟨Z878,Z1599,(R Z2404 u45 45),Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3879,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),Z1879,Z2707⟩,⟨⟨Z533,Z4096,Z533,Z533⟩,(R u27 Z1377 27),Z2130,(R u52 Z3072 52)⟩,⟨(R u71 Z727 71),Z1505,Z2272,Z3353⟩,⟨Z925,Z1636,Z2448,Z3620⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4026,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z2761⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,Z1394,(R Z2193 u59 59),Z3204⟩,⟨Z772,Z1526,Z2343,Z3422⟩,⟨Z980,Z1698,Z2484,Z3718⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4046,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1223 57),(R u7 Z1968 7),(R Z2803 u120 120)⟩,⟨⟨(R u6 Z647 6),Z4140,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2230,(R u123 Z3255 123)⟩,⟨(R u1 Z811 1),Z1550,Z2366,Z3498⟩,⟨Z1037,(R Z1742 u66 66),Z2547,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3860,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1089 70),Z1799,(R u52 Z2649 52)⟩,⟨⟨(R u27 Z490 27),Z4083,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1319 u89 89) u122 122),Z2048,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z4161,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2260,Z3321⟩,⟨Z886,Z1619,(R u109 Z2411 109),Z3589⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),(R u109 Z1889 109),(R Z2724 u61 61)⟩,⟨⟨Z553,Z4100,Z553,Z553⟩,(R u27 Z1381 27),(R Z2143 u58 58),(R u123 Z3088 123)⟩,⟨Z735,Z1511,(R u109 Z2306 109),Z3376⟩,⟨(R (R Z945 u67 67) u91 91),Z1640,(R Z2461 u64 64),Z3642⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4031,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R u70 Z1940 70),(R Z2776 u56 56)⟩,⟨⟨(R u109 Z613 109),(R (R Z4119 u56 56) u120 120),(R u109 Z613 109),(R u109 Z613 109)⟩,Z1414,Z2201,(R (R Z3209 u122 122) u125 125)⟩,⟨Z781,Z1531,(R Z2351 u45 45),Z3441⟩,⟨(R Z999 u116 116),(R Z1716 u2 2),(R u57 Z2490 57),Z3746⟩⟩,⟨⟨⟨Z453,Z4051,Z453,Z453⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1977 7),Z2819⟩,⟨⟨(R u6 Z653 6),Z4144,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),Z2234,Z3294⟩,⟨(R (R Z840 u89 89) u113 113),Z1563,Z2371,Z3519⟩,⟨Z1045,Z1748,(R Z2566 u58 58),Z3789⟩⟩⟩,⟨⟨⟨⟨Z187,Z3864,Z187,Z187⟩,(R u70 Z1097 70),Z1832,(R u52 Z2656 52)⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,(R u27 Z1336 27),(R u57 Z2067 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z703 7),Z4165,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,Z2264,Z3328⟩,⟨(R Z895 u66 66),Z1625,(R u109 Z2421 109),Z3598⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4016,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),Z1905,Z2730⟩,⟨⟨Z560,Z4105,Z560,Z560⟩,(R u27 Z1385 27),(R (R Z2166 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z752,Z1516,(R u109 (R Z2324 u105 105) 109),Z3384⟩,⟨Z951,(R u1 Z1650 1),Z2469,Z3689⟩⟩,⟨⟨⟨Z424,Z4037,Z424,Z424⟩,Z1191,(R u70 Z1947 70),Z2786⟩,⟨⟨(R u109 Z625 109),Z4124,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1418,(R Z2218 u105 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z789 u72 72),Z1538,(R u109 Z2357 109),Z3469⟩,⟨(R Z1003 u116 116),Z1724,(R u57 Z2499 57),Z3756⟩⟩,⟨⟨⟨Z460,Z4056,Z460,Z460⟩,Z1269,(R u71 Z1994 71),Z2824⟩,⟨⟨(R u70 Z668 70),Z4148,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2239,Z3303⟩,⟨Z856,Z1575,Z2382,Z3545⟩,⟨(R Z1054 u69 69),Z1763,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3874,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R Z1850 u116 116),(R u52 Z2663 52)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4091,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2080 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R u71 Z720 71),Z1497,Z2268,Z3337⟩,⟨(R u27 Z907 27),Z1629,Z2435,Z3614⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4021,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z576,Z4110,Z576,Z576⟩,Z1389,Z2170,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z761 u8 8),Z1520,Z2329,Z3390⟩,⟨(R u52 Z964 52),(R u65 Z1673 65),Z2475,Z3708⟩⟩,⟨⟨⟨Z434,Z4042,Z434,Z434⟩,(R (R Z1213 u72 72) u120 120),Z1952,Z2797⟩,⟨⟨(R u6 Z638 6),(R (R Z4128 u56 56) u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1422 u91 91),Z2226,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z802 1),Z1543,(R u109 Z2361 109),Z3473⟩,⟨(R Z1027 u5 5),Z1731,(R u57 Z2506 57),Z3760⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4060,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2845⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2243,(R Z3312 u120 120)⟩,⟨Z872,Z1587,Z2390,Z3566⟩,⟨(R u6 Z1065 6),Z1775,(R u52 Z2600 52),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R Z1794 u67 67),(R u123 Z2638 123)⟩,⟨⟨(R u27 Z480 27),Z4079,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1312,(R (R Z2034 u8 8) u56 56),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z688 7),(R (R Z4158 u56 56) u120 120),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1483,Z2254,Z3318⟩,⟨Z880,(R Z1609 u64 64),(R Z2406 u45 45),Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3880,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u109 Z1880 109),Z2713⟩,⟨⟨Z550,Z4097,Z550,Z550⟩,(R u27 Z1378 27),(R Z2138 u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z729 71),Z1508,Z2273,Z3372⟩,⟨Z928,Z1637,(R Z2456 u64 64),Z3632⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4028 u56 56) u120 120),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z2762⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4116,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1395,(R Z2194 u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨Z775,Z1528,Z2345,Z3425⟩,⟨Z989,Z1701,Z2485,Z3719⟩⟩,⟨⟨⟨Z448,Z4047,Z448,Z448⟩,(R u57 Z1225 57),(R u7 Z1971 7),(R Z2805 u120 120)⟩,⟨⟨(R u6 Z648 6),Z4141,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1449,Z2231,(R Z3261 u125 125)⟩,⟨(R u65 Z821 65),(R u27 Z1552 27),Z2367,Z3501⟩,⟨Z1039,(R Z1744 u66 66),Z2548,Z3776⟩⟩⟩,⟨⟨⟨⟨Z161,Z3861,Z161,Z161⟩,(R u70 Z1091 70),Z1800,(R u52 Z2650 52)⟩,⟨⟨(R u27 Z493 27),Z4084,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2060 u72 72) u120 120),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),(R (R Z4162 u56 56) u120 120),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,Z2261,Z3323⟩,⟨Z889,Z1620,(R u109 Z2412 109),Z3591⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3885,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),(R u109 Z1892 109),(R Z2725 u61 61)⟩,⟨⟨Z554,Z4101,Z554,Z554⟩,(R u27 Z1382 27),Z2158,(R (R Z3104 u116 116) u122 122)⟩,⟨Z739,Z1512,(R u109 Z2311 109),Z3378⟩,⟨(R (R Z948 u67 67) u91 91),(R u1 Z1644 1),Z2464,Z3651⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1186 u8 8) u56 56),(R u70 Z1941 70),(R Z2779 u56 56)⟩,⟨⟨(R u109 Z616 109),Z4120,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1415,(R u123 Z2202 123),(R Z3210 u122 122)⟩,⟨Z784,Z1533,(R Z2353 u45 45),Z3443⟩,⟨(R Z1000 u116 116),Z1720,(R u57 Z2493 57),Z3749⟩⟩,⟨⟨⟨Z454,Z4052,Z454,Z454⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1978 7),Z2820⟩,⟨⟨(R u70 Z661 70),Z4145,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2235,Z3296⟩,⟨Z845,Z1564,Z2372,Z3521⟩,⟨Z1048,Z1754,Z2586,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3866,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),(R Z1846 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z507,Z4088,Z507,Z507⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2072 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z704 7),Z4166,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1493,Z2265,Z3331⟩,⟨(R Z896 u66 66),Z1626,(R u109 Z2422 109),Z3602⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2736⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,Z1386,(R (R Z2167 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z755,Z1517,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3385⟩,⟨Z952,(R u1 Z1653 1),Z2470,Z3690⟩⟩,⟨⟨⟨Z425,Z4038,Z425,Z425⟩,Z1194,(R u70 Z1949 70),Z2787⟩,⟨⟨(R Z627 u69 69),Z4125,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,Z2223,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z792,(R u27 Z1539 27),(R u109 Z2358 109),Z3470⟩,⟨Z1004,Z1725,(R u57 Z2502 57),Z3757⟩⟩,⟨⟨⟨Z463,Z4057,Z463,Z463⟩,Z1275,(R u71 Z1997 71),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z670 70),(R (R Z4149 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2240,Z3306⟩,⟨Z860,Z1576,Z2387,Z3548⟩,⟨Z1057,(R Z1769 u3 3),(R (R Z2592 u113 113) u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3875,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,(R Z1851 u116 116),(R u52 Z2667 52)⟩,⟨⟨Z527,Z4092,Z527,Z527⟩,(R (R u27 Z1348 27) u59 59),Z2117,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u71 Z721 71),Z1499,Z2269,Z3339⟩,⟨(R u27 Z913 27),Z1633,Z2436,Z3615⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4022,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u6 Z1920 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z577,Z4111,Z577,Z577⟩,Z1390,Z2177,Z3198⟩,⟨(R Z763 u8 8),Z1522,Z2340,Z3412⟩,⟨(R u52 Z966 52),(R u65 Z1679 65),Z2481,Z3710⟩⟩,⟨⟨⟨Z437,Z4043,Z437,Z437⟩,(R (R Z1214 u72 72) u120 120),Z1958,(R Z2800 u120 120)⟩,⟨⟨(R u6 Z641 6),Z4129,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1424 u91 91),Z2227,(R u123 Z3242 123)⟩,⟨(R u1 Z804 1),Z1544,(R u109 Z2362 109),Z3488⟩,⟨Z1032,Z1733,Z2511,Z3762⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4061,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2846⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1479 u89 89) u125 125),Z2250,(R Z3314 u120 120)⟩,⟨Z873,Z1588,Z2392,Z3569⟩,⟨(R u6 Z1067 6),Z1777,(R u52 Z2601 52),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
