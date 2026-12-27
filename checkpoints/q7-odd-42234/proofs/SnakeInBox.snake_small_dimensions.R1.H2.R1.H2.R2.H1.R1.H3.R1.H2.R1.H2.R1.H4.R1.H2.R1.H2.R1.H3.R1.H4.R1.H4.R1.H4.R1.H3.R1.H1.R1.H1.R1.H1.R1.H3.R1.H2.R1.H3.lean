import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2454607 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 94905178115550791936065562) (lf 6241820693)) (node (node (lf 9961593105864873607174) (lf 1153061708850118846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 786439) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216705583) (lf 68725718556749)) (node (node (lf 84023517438318590189256710) (lf 3309863) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (lf 13624729795) (lf 13134550210374361710628)) (node (node (lf 12684894365) (lf 3408215) (lf 12684894365) (lf 12684894365)) (node (lf 135802505322663) (lf 138552693194836) (lf 135802505322663) (lf 135802505322663)) (lf 1053955576194228418) (lf 7181459499))) (node (node (node (lf 873787397950718084) (lf 16577781943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 12080685108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 855786745484361882) (lf 5839052823)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866551) (lf 1826911)) (node (node (lf 88520954929301) (lf 3195187) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 125908377182403) (lf 13208364209916567371846)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 31339772715033) (lf 139652607492186) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 7181475885))) (node (node (node (lf 1237127) (lf 8389615675) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 15301910628) (lf 100617059377319) (lf 100617059377319)) (lf 95509714830349899919622172) (lf 52233044189211)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 368677) (lf 786449) (lf 368677) (lf 368677)) (lf 11806208975238779502624) (lf 139652943790238)) (node (node (lf 50031738740763) (lf 3440955) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (lf 1035941177349128326) (lf 9076870067985174806694)) (node (node (lf 53330676293661) (lf 3178861) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107974297) (lf 136355146301546) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 17114718443))) (node (node (node (lf 1679505) (lf 2089087) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 11274616839) (lf 57727649128485) (lf 57727649128485)) (lf 139100905971885) (lf 999920078253867210)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 100065759117336) (lf 7449468971) (lf 7449468971)) (lf 9445602264933595545776) (lf 106993846205060452603936802)) (node (node (lf 981886983818403986) (lf 3178821) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571364) (lf 12885606464) (lf 846777897163571364) (lf 846777897163571364)) (lf 58829979623499) (lf 15638257833)) (node (node (lf 87650737709102135901454371) (lf 3424633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184537) (lf 6107619411) (lf 17248936169)))) (node (node (node (node (lf 286739) (lf 2023651) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 57349) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105016045559963) (lf 121510330785989)) (node (node (lf 1302663) (lf 141304359002361) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 15435874311) (lf 1400875) (lf 1400875)) (lf 96111964126363120197550110) (lf 139103053766869)) (node (node (lf 100615985488019) (lf 3457321) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 11275075624) (lf 106114751783085) (lf 106114751783085)) (lf 15235375299) (lf 127558718603428)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361651925142) (lf 15301640278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5167996997) (lf 109412288176132714901618730))) (node (node (node (lf 303109) (lf 141303956299961) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 33539064504365) (lf 12617996332616565440534)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 101715094462601) (lf 3473717) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 125908377247941) (lf 13208364209366475784230)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542169) (lf 16643981408) (lf 35737953542169) (lf 35737953542169)) (lf 5302214727) (lf 8389435437))) (node (node (node (lf 9739988966106397196292) (lf 8255266907) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427555) (lf 15704563818) (lf 127005338427555) (lf 127005338427555)) (lf 106115557187741) (lf 50033349713947)) (node (node (lf 7748434236364146507923) (lf 3293453) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 15435874321) (lf 12684992683) (lf 12684992683)) (lf 141300197744829) (lf 6510338081)) (node (node (lf 87421711769747) (lf 3309885) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286643) (lf 105565599039546) (lf 33538930286643) (lf 33538930286643)) (lf 14027382921) (lf 66527500754985)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 16040911055))) (node (node (node (lf 1417373) (lf 1720444884831944766) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 12214255623) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9298023808194401697948) (lf 999919527894007962)) (node (node (lf 117110136316053) (lf 3162395) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 10201251864) (lf 11879702699) (lf 11879702699)) (lf 9445602263833815416992) (lf 15369789603)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 126456722931776) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328513094859710530) (lf 16712016101)) (node (node (lf 15235063971) (lf 3539321) (lf 15235063971) (lf 15235063971)) (lf 9150449853405433594008) (lf 6107586579) (lf 17248886993)))) (node (node (node (node (lf 1335429) (lf 1859763) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1187845) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276715) (lf 990909030104334484)) (node (node (lf 1695903) (lf 141304358969537) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 16643981319) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117051) (lf 139103053717709)) (node (node (lf 819742003734659206) (lf 3244331) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460911) (lf 136350717116456) (lf 12953460911) (lf 12953460911)) (lf 55531042021443) (lf 1892455)) (node (node (lf 4228128799) (lf 3539291) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 16912449622) (lf 1515577) (lf 1515577)) (lf 761933) (lf 129207851638955))) (node (node (node (lf 1351813) (lf 1153058410315186360) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 14228168788) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860061) (lf 8120967255)) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 12885426193) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588751483038) (lf 69825364451359)) (node (node (lf 828750302635278484) (lf 3408183) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 56630687948871) (lf 135805726941351)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119897) (lf 128658162139236) (lf 66524279119897) (lf 66524279119897)) (lf 7449731143) (lf 69826438324327))) (node (node (node (lf 237585) (lf 8389369917) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 16912523388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100906021045) (lf 104576584816600607743361050)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 846773498580123812) (lf 16643981329) (lf 846773498580123812) (lf 846773498580123812)) (lf 106115557171377) (lf 6913040483)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 12483035194) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 127557309087940) (lf 136904835916005)) (node (node (lf 864779649611399312) (lf 3391859) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115288703145) (lf 14027448525) (lf 140203773485287))) (node (node (node (lf 253969) (lf 141304358953151) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 12885426183) (lf 128104447402149) (lf 128104447402149)) (lf 35738356244535) (lf 68725987057755)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 5570601027) (lf 15772442819)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (node (lf 11437233557518980268054) (lf 139650862661696) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410282221763) (lf 16712016041)) (node (node (lf 12013887651) (lf 3391869) (lf 12013887651) (lf 12013887651)) (lf 1531963) (lf 14295916691) (lf 140753462165680)))) (node (node (node (node (lf 1597575) (lf 16712130791) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 10201636888) (lf 125905692598437) (lf 125905692598437)) (lf 855787295844221098) (lf 120960574849172)) (node (node (lf 270353) (lf 17249050817) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 17046683655) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200686117039) (lf 1135028616763703452)) (node (node (lf 2214797335) (lf 3211569) (lf 2214797335) (lf 2214797335)) (node (lf 12953460905) (lf 102266661453876) (lf 12953460905) (lf 12953460905)) (lf 14295802051) (lf 61029808365639)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136309) (lf 126458467762266) (lf 66524279136309) (lf 66524279136309)) (lf 14027432133) (lf 129207784521898))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 14630821978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723839311917) (lf 6510256153)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 368683) (lf 704529) (lf 368683) (lf 368683)) (lf 35738356260913) (lf 140202699612367)) (node (node (lf 1269787) (lf 3211577) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 119858981978166) (lf 12148170899) (lf 12148170899)) (lf 13893165251) (lf 9076870068535266394278)) (node (node (lf 53328528793625) (lf 3506535) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279021593) (lf 128658296356966) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 69826438291535))) (node (node (node (lf 630813) (lf 17181941948) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 3522835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 141300197728433) (lf 7181492323)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 127557309087880) (lf 1908967)) (node (node (lf 6644080675) (lf 3539315) (lf 6644080675) (lf 6644080675)) (lf 136901614280873) (lf 5839167571) (lf 140203773485231))) (node (node (node (lf 647175) (lf 140204310388927) (lf 647175) (lf 647175)) (node (lf 101716705222821) (lf 704519) (lf 101716705222821) (lf 101716705222821)) (lf 69823350956087) (lf 68725718605853)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (lf 97322144410151951708749891) (lf 57731139264549)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (lf 129206509461699) (lf 8255299691)) (node (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 34638576115739) (lf 1744981) (lf 140753059315888))))) (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 94905178124557991190806554) (lf 5704818709)) (node (node (lf 1302673) (lf 1153061708849987774) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 1106016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216705567) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 3375401) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (lf 14161600707) (lf 128108474425541)) (node (node (lf 14832378013) (lf 3424599) (lf 14832378013) (lf 14832378013)) (node (lf 135801968320663) (lf 139652204838996) (lf 135801968320663) (lf 135801968320663)) (lf 1053962173398212802) (lf 7181262891))) (node (node (node (lf 1089541) (lf 1144050661371723958) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 12214255621) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1548349) (lf 52232641470535)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866543) (lf 53332690034775)) (node (node (lf 84122774184073) (lf 3375413) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 12080382004) (lf 3557187619) (lf 3557187619)) (lf 14295867589) (lf 13208364209916567371814)) (node (node (lf 10805829783) (lf 3195235) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136297) (lf 15301640288) (lf 66524279136297) (lf 66524279136297)) (lf 5436465227) (lf 8389484621))) (node (node (node (lf 1368199) (lf 8523833451) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 15435874309) (lf 127005338443943) (lf 127005338443943)) (lf 95509714816837451367415836) (lf 51133398278219)) (node (node (lf 12013723795) (lf 3195149) (lf 12013723795) (lf 12013723795)) (node (lf 499757) (lf 1187936) (lf 499757) (lf 499757)) (lf 11806208975238511067168) (lf 139652943691934)) (node (node (lf 50031738707987) (lf 3522875) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 136351656640566) (lf 12550824083) (lf 12550824083)) (lf 14027382981) (lf 1908841)) (node (node (lf 53330676293657) (lf 3195245) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297269) (lf 138554169589866) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 16040943823))) (node (node (node (lf 1286277) (lf 69826438225983) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 11275395112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100905971869) (lf 999920078253867162)) (node (node (lf 117110136283283) (lf 3227927) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 9445602264933595545760) (lf 15504023779)) (node (node (lf 1286173) (lf 3195205) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 119859653066816) (lf 846777897163571348) (lf 846777897163571348)) (lf 58829979639883) (lf 16712016101)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 5839151171) (lf 16040927409)))) (node (node (node (node (lf 548883) (lf 2023635) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 1089543) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648939) (lf 121510330785941)) (node (node (lf 1433735) (lf 17249067261) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 15436144742) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405495) (lf 121510733455517)) (node (node (lf 711652314142883974) (lf 3522857) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 125355600674856) (lf 11879702701) (lf 11879702701)) (lf 8338874188302428700867) (lf 1044961022799544484)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076626847213796245654) (lf 15435874390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 630859) (lf 131407411962059))) (node (node (node (lf 565253) (lf 136905775456441) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 12885426181) (lf 30239321546787) (lf 30239321546787)) (lf 33539064504349) (lf 6510272597)) (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 12215001142) (lf 129205167055019) (lf 129205167055019)) (lf 7084410014100092207262) (lf 69825498701855)) (node (node (lf 101715094446217) (lf 3506485) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 8412670172895966150788) (lf 131407277777063)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023605) (lf 16912449632) (lf 66524816023605) (lf 66524816023605)) (lf 6375989323) (lf 1639368545190641708))) (node (node (node (lf 9740061023700435124228) (lf 8255266875) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 16643981317) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472891) (lf 104576584825608357357961290)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 15436226662) (lf 11879686309) (lf 11879686309)) (lf 106115691389105) (lf 6510321745)) (node (node (lf 102815008792731) (lf 3277119) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 116560715481146) (lf 33538661834789) (lf 33538661834789)) (lf 15638077637) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 3309935) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107875993) (lf 139654889193596) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862) (lf 16040911023))) (node (node (node (lf 1679517) (lf 1720444884026638398) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 12214919222) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298023808194401632412) (lf 1810525)) (node (node (lf 117110136348821) (lf 3195163) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 1597507) (lf 15772475619)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 128655746220096) (lf 1499191) (lf 1499191)) (lf 12175328519692063703115) (lf 136904835899561)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 9150418326558640242840) (lf 102157552558725185994768402) (lf 17248886961)))) (node (node (node (node (lf 1597573) (lf 1728691) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1089553) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276699) (lf 120960574963860)) (node (node (lf 1695919) (lf 17249067201) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 16644104312) (lf 58827831861283) (lf 58827831861283)) (lf 106115691372719) (lf 139103053717661)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 11953868503918561476612) (lf 61029942616163)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 17046683734) (lf 35737953558581) (lf 35737953558581)) (lf 14027432139) (lf 130857656139978))) (node (node (node (lf 1613957) (lf 140754200477880) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 704517) (lf 56628540137507) (lf 56628540137507)) (lf 35738221977645) (lf 6510272537)) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 12886089792) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588483047582) (lf 69825364418639)) (node (node (lf 828746454143238280) (lf 3424567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (lf 12027664488512300269574) (lf 131407143297191)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (node (lf 35737953443865) (lf 136354743648356) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 61030076833839))) (node (node (node (lf 368657) (lf 1711436586065559612) (lf 368657) (lf 368657)) (node (lf 8486322021408760414342) (lf 17046683653) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100906021037) (lf 104576584825607806998102042)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 106115557171361) (lf 7181475939)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 125356808634426) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 114362498449544) (lf 15638257893)) (node (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 106115288703129) (lf 1712335) (lf 131407411994831))) (node (node (node (lf 385041) (lf 141304358887647) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 12886007872) (lf 101716705222823) (lf 101716705222823)) (lf 35738356244527) (lf 53332555816989)) (node (node (lf 7822230220957885309060) (lf 3277089) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 5033746499) (lf 15772442787)) (node (node (lf 4093878293) (lf 3490127) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 14227783764) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206375243971) (lf 1908905)) (node (node (lf 15235113123) (lf 3416479) (lf 15235113123) (lf 15235113123)) (lf 34638710399027) (lf 14698569923) (lf 130857454665904)))) (node (node (node (node (lf 1335443) (lf 16712130743) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 11274616837) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221082) (lf 5839151127)) (node (node (lf 401425) (lf 17249018049) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 17046757502) (lf 96218878664867) (lf 96218878664867)) (lf 140200686117023) (lf 1135028616763637916)) (node (node (lf 2214797333) (lf 3244337) (lf 2214797333) (lf 2214797333)) (node (lf 7084346957107568115856) (lf 105565196386356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15369543875) (lf 61029808365607)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 128657491050586) (lf 35737953558569) (lf 35737953558569)) (lf 14832771277) (lf 1071985919098699946))) (node (node (node (lf 319495) (lf 8523849851) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 786437) (lf 96218610196643) (lf 96218610196643)) (lf 68723839311901) (lf 8120868889)) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 1187926) (lf 3288703013) (lf 3288703013)) (lf 35738356228129) (lf 140202699612319)) (node (node (lf 50029859676187) (lf 3277113) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 12214599734) (lf 12550856883) (lf 12550856883)) (lf 15503777987) (lf 8781695141208057757862)) (node (node (lf 53330676293663) (lf 3539303) (lf 53330676293663) (lf 53330676293663)) (node (lf 94300641436780481776779288) (lf 136354877866086) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14966989007) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 140754468700348) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472885) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 3178773) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 141300197728417) (lf 6913024067)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 127557309071496) (lf 15638257833)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 136901614280857) (lf 6107603027) (lf 140203773452495))) (node (node (node (lf 385055) (lf 140204310257855) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 1106006) (lf 97318121808009) (lf 97318121808009)) (lf 69823350956079) (lf 68725987057749)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 13356277955) (lf 6778806309)) (node (node (lf 12684861595) (lf 3227987) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (lf 129207314800843) (lf 7449960523)) (node (node (lf 55528088969251) (lf 3359103) (lf 55528088969251) (lf 55528088969251)) (lf 94905178124558541550665770) (lf 5704933397) (lf 1007715))))) (node (node (node (node (node (lf 286727) (lf 679987) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 105016045559987) (lf 51132995510293)) (node (node (lf 1433745) (lf 1153061708313116862) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 15301640199) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216672815) (lf 105180088500219139439820828)) (node (node (lf 100615582834835) (lf 3408169) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 11274993704) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15235342531) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3473751) (lf 12684861589) (lf 12684861589)) (node (lf 7010591510958326464662) (lf 14630469718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1679437) (lf 61030076801099))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 12214902838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738222026805) (lf 52232641470487)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 12080021521) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 101715094462613) (lf 3391797) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 15369609413) (lf 13208337187768711561254)) (node (node (lf 12819112095) (lf 3309923) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136281) (lf 15435874400) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 8389484589))) (node (node (node (lf 1630343) (lf 8523833435) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 15436128358) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187765) (lf 51133398278171)) (node (node (lf 12013756563) (lf 3244301) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 11806208974138999439392) (lf 6510338141)) (node (node (lf 10404224882845128286226) (lf 3178813) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15637995717) (lf 66527500755045)) (node (node (lf 87045020344130017658339344) (lf 3309933) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719529) (lf 139653681234026) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 16040943791))) (node (node (node (lf 1417349) (lf 1720444884832075870) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582308) (lf 12080021511) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084401006900703232156) (lf 999920078253801626)) (node (node (lf 99516339658901) (lf 3277079) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 105563317338136) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595480224) (lf 15772459235)) (node (node (lf 2214830107) (lf 3227973) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 12885688384) (lf 828761849185206420) (lf 828761849185206420)) (lf 58829979607107) (lf 1908965)) (node (node (lf 11476967587) (lf 3473785) (lf 11476967587) (lf 11476967587)) (lf 7084382990303170461848) (lf 5839151123) (lf 17248936145)))) (node (node (node (node (lf 9518817198302440767492) (lf 2023603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 1106053) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648923) (lf 121510330671253)) (node (node (lf 1695879) (lf 141304359002305) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 15704342535) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405487) (lf 139103053766861)) (node (node (lf 819738705199775878) (lf 3162411) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106114751783081) (lf 126455112319016) (lf 106114751783081) (lf 106114751783081)) (lf 1613893) (lf 125909249589412)) (node (node (lf 1302559) (lf 3440987) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 15704342614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 663629) (lf 131407411962027))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 12885991488) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860085) (lf 8120885333)) (node (node (lf 5570207763) (lf 3326211) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751548590) (lf 69825364451415)) (node (node (lf 6789122479188201341064) (lf 3522869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 1630279) (lf 131407143526599)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (node (lf 31339638497305) (lf 17046683744) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 1639378441197944876))) (node (node (node (lf 11342651529) (lf 8255135803) (lf 11342651529) (lf 11342651529)) (node (lf 127005875364007) (lf 16644087928) (lf 127005875364007) (lf 127005875364007)) (lf 103916399665325) (lf 104576584825608357357961242)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 15704342545) (lf 12685025453) (lf 12685025453)) (lf 141300197744825) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3309887) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 12482953274) (lf 33538661834773) (lf 33538661834773)) (lf 14027366537) (lf 1621361843598295080)) (node (node (lf 725166411895472272) (lf 3482023) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614297257) (lf 1712209) (lf 17114718415))) (node (node (node (lf 1679533) (lf 14093884496544365527102) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 12482723847) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808193998979228) (lf 53332555817045)) (node (node (lf 6641530511650192507012) (lf 3244315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 10201333784) (lf 12819243183) (lf 12819243183)) (lf 4765294659) (lf 15504007363)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 136352327729216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410416455883) (lf 15638241449)) (node (node (lf 12013854883) (lf 3219847) (lf 12013854883) (lf 12013854883)) (lf 9150449853405433495704) (lf 14698586323) (lf 17248690353)))) (node (node (node (node (lf 1204359) (lf 135255098540210) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1187973) (lf 125906229436579) (lf 125906229436579)) (lf 105015911211163) (lf 117112082825364)) (node (node (lf 927837191354318982) (lf 17249050873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 16912449543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691372703) (lf 1135028616763703500)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 139649252048936) (lf 11879686313) (lf 11879686313)) (lf 11953940561512599404548) (lf 61029942616103)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 14630518874) (lf 31339772813353) (lf 31339772813353)) (lf 13758980293) (lf 130857656139946))) (node (node (node (lf 1105927) (lf 136905708339384) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1089622) (lf 56628540203047) (lf 56628540203047)) (lf 35738221977629) (lf 8120885273)) (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 9371806279240076607646) (lf 69825364418591)) (node (node (lf 828750302635278472) (lf 3506487) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550840499) (lf 116560447045686) (lf 12550840499) (lf 12550840499)) (lf 12027736546106338197510) (lf 135805189808295)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023593) (lf 138553766936676) (lf 66524816023593) (lf 66524816023593)) (lf 100949364644900102929465414) (lf 69826438324303))) (node (node (node (lf 630801) (lf 141304224522429) (lf 630801) (lf 630801)) (node (lf 8486322024707362447494) (lf 17046741118) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100906021021) (lf 122610379350227)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 141300197728441) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 126456320278586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1044949476048404616) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 136902151184565) (lf 1712333) (lf 131407411994799))) (node (node (node (lf 647185) (lf 141304358756543) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 14227767303) (lf 97318121824393) (lf 97318121824393)) (lf 69823350956091) (lf 68725718605909)) (node (node (lf 1237015) (lf 3391779) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (lf 5570617411) (lf 8634112179769926238370)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314784459) (lf 16712016041)) (node (node (lf 8338730055520019054755) (lf 3441021) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064422427) (lf 14698569875) (lf 140753461969072)))) (node (node (node (node (lf 1597587) (lf 17114783975) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 11275378728) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844155546) (lf 6376054855)) (node (node (lf 663569) (lf 1157564759124410560) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309487) (lf 9298154428528259072156)) (node (node (lf 3825410069) (lf 3260721) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (lf 117111747289283) (lf 56631493189671)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558553) (lf 136354072559706) (lf 35737953558553) (lf 35737953558553)) (lf 14832738501) (lf 8389484645))) (node (node (node (lf 581639) (lf 8389615723) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 1089632) (lf 100616656707747) (lf 100616656707747)) (lf 68723570810925) (lf 8120967193)) (node (node (lf 12013707411) (lf 3211529) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 11806208975238779568176) (lf 139652943790286)) (node (node (lf 50029725442067) (lf 3359035) (lf 50029725442067) (lf 50029725442067)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (lf 15503843527) (lf 9076843046387410583718)) (node (node (lf 35736342732825) (lf 3211625) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719541) (lf 138553901154406) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 13503516619794991923246))) (node (node (node (lf 1286289) (lf 140754468700348) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 10200743943) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472877) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 141300197630113) (lf 6913024035)) (node (node (lf 837756402579759250) (lf 3457347) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (lf 1663051) (lf 16712016103)) (node (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (lf 106115288604825) (lf 5704933443) (lf 140203773452463))) (node (node (node (lf 647199) (lf 140203773386943) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 14630469639) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956063) (lf 68725987057741)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 100066832859176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13624713411) (lf 7047258149)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 135802102669479) (lf 128657088397396) (lf 135802102669479) (lf 135802102669479)) (lf 129207314768067) (lf 7449960491)) (node (node (lf 29140078338083) (lf 3383707) (lf 29140078338083) (lf 29140078338083)) (lf 94905178124558541550665754) (lf 51132995624981) (lf 1007699))))) (node (node (node (node (node (lf 548871) (lf 1666398938913718322) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 105016045559979) (lf 12544200348022960848916)) (node (node (lf 1695889) (lf 1148553160883421374) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 15301927012) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216672799) (lf 121510733455565)) (node (node (lf 100615985504407) (lf 3424553) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 119858042454056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14161633475) (lf 127558718603460)) (node (node (lf 14832345237) (lf 3490135) (lf 14832345237) (lf 14832345237)) (node (lf 9076653869361651925158) (lf 786518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5436448843) (lf 61030076801067))) (node (node (node (lf 172037) (lf 206716307046456) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 12482723845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723839311931) (lf 47834326425623)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833775) (lf 69825498701911)) (node (node (lf 101715631349911) (lf 3424565) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 15369674949) (lf 13208364209916567142438)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542185) (lf 15704342624) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 8389435469))) (node (node (node (lf 1122313) (lf 8523833403) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 15704342533) (lf 100617059360931) (lf 100617059360931)) (lf 106115557187757) (lf 51133398212635)) (node (node (lf 14161240211) (lf 3260685) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 106115691421881) (lf 53332690051105)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (lf 13356277897) (lf 57731273498665)) (node (node (lf 87046200935750735069642768) (lf 3342701) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288719513) (lf 138555109113976) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439) (lf 17114718439))) (node (node (node (lf 1679493) (lf 1720444884832075838) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 12080701492) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808194401697964) (lf 990912328639266970)) (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 9445602264933327044768) (lf 15369789635)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 125357211287616) (lf 846776247694688404) (lf 846776247694688404)) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 12013838499) (lf 3506553) (lf 12013838499) (lf 12013838499)) (lf 9150449853405433594024) (lf 6107586627) (lf 17248936113)))) (node (node (node (node (lf 1204357) (lf 1859795) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 139269) (lf 125905424130211) (lf 125905424130211)) (lf 103916399583387) (lf 120960574963908)) (node (node (lf 1433759) (lf 17249067257) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 15704580202) (lf 58827026554915) (lf 58827026554915)) (lf 106115691405471) (lf 139103053766813)) (node (node (lf 819742003801809030) (lf 3195179) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702697) (lf 128654135607336) (lf 11879702697) (lf 11879702697)) (lf 55530505150531) (lf 127558718357668)) (node (node (lf 2214846491) (lf 3490139) (lf 2214846491) (lf 2214846491)) (node (lf 9076653868811560468630) (lf 16643981398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 630853) (lf 131407411765419))) (node (node (node (lf 1220741) (lf 140754200477928) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860077) (lf 5839167513)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751548574) (lf 69825364451407)) (node (node (lf 720660063086346376) (lf 3359031) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 56630687883331) (lf 135805726941383)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 126459138850916) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 2072701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 16912449541) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 103916399665309) (lf 104576584825608357357895706)) (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 141300197744801) (lf 1859683)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (lf 15637979273) (lf 15638257893)) (node (node (lf 864779649745649808) (lf 3359091) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614297241) (lf 1513254010252525584) (lf 17114718383))) (node (node (node (lf 918828892453732484) (lf 141304358953183) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 12483354682) (lf 101716168335525) (lf 101716168335525)) (lf 1564735) (lf 53332555817037)) (node (node (lf 7822122132367603810436) (lf 3277083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 15504007331)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 138551351017536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206509478091) (lf 2040041)) (node (node (lf 15235080355) (lf 3375485) (lf 15235080355) (lf 15235080355)) (lf 9150449853405299277976) (lf 14295916739) (lf 140753462165712)))) (node (node (node (node (lf 1335431) (lf 17114800375) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 10200743941) (lf 99517413531813) (lf 99517413531813)) (lf 102816351084699) (lf 990909030104334484)) (node (node (lf 139273) (lf 141304224751809) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 16912539772) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117047) (lf 995415378645057692)) (node (node (lf 1677910037) (lf 3178801) (lf 1677910037) (lf 1677910037)) (node (lf 12953460909) (lf 100067638165556) (lf 12953460909) (lf 12953460909)) (lf 13758931139) (lf 57731273252903)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813337) (lf 125358956118106) (lf 31339772813337) (lf 31339772813337)) (lf 14832738507) (lf 130857655943338))) (node (node (node (lf 73735) (lf 1153058410315186360) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 14630469637) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723839311925) (lf 8120967253)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 1581121) (lf 105784551419033653416149022)) (node (node (lf 828750302635262088) (lf 3522871) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170915) (lf 12214517814) (lf 12148170915) (lf 12148170915)) (lf 12027736550504384708614) (lf 9076870068535266394310)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 139653278580836) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 69826438324271))) (node (node (node (lf 368669) (lf 17181941980) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 139271) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557138605) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 3326223) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 106115557105825) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3473729) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 128655343566906) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 127556637982856) (lf 16712016103)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 101716973658265) (lf 1728595) (lf 140203773485263))) (node (node (node (lf 253959) (lf 140204310388959) (lf 253959) (lf 253959)) (node (lf 101716168335497) (lf 14228185172) (lf 101716168335497) (lf 101716168335497)) (lf 35738356211743) (lf 68725718605901)) (node (node (lf 30238247673875) (lf 3424547) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 6644392003) (lf 1876069)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (node (lf 101717107957927) (lf 14227865684) (lf 101717107957927) (lf 101717107957927)) (lf 120410416439491) (lf 1925227)) (node (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 34638576115755) (lf 981901281160872082) (lf 1153052362061512880)))) (node (node (node (node (lf 1597603) (lf 17114783927) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 12080021509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 846779546229620890) (lf 6376054807)) (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 105015911309471) (lf 1135028616360984732)) (node (node (lf 84626873552489231146975240) (lf 3309873) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691421747) (lf 12080300084) (lf 3691421747) (lf 3691421747)) (lf 125907840311491) (lf 61029808136231)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023607) (lf 138553095848026) (lf 66524816023607) (lf 66524816023607)) (lf 990906280989769924) (lf 7181475917))) (node (node (node (lf 1122439) (lf 8389615707) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 15301640197) (lf 127004935774371) (lf 127004935774371)) (lf 68723570810909) (lf 1794139)) (node (node (lf 14161191059) (lf 3227913) (lf 14161191059) (lf 14161191059)) (node (lf 401453) (lf 14630920282) (lf 401453) (lf 401453)) (lf 11806208975238779568160) (lf 122610177917086)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (lf 127007486173379) (lf 9076870068535266164902)) (node (node (lf 53328528777241) (lf 3391851) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974313) (lf 139653412798566) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 16040943847))) (node (node (node (lf 1417361) (lf 16980345020) (lf 1417361) (lf 1417361)) (node (lf 31339370061861) (lf 10201653272) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472861) (lf 120410684874907)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 7121298999747529801888) (lf 7181459523)) (node (node (lf 981871590655615122) (lf 3490115) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 50032947060803) (lf 136904835915945)) (node (node (lf 6644129827) (lf 3408249) (lf 6644129827) (lf 6644129827)) (lf 136902151184553) (lf 5704933395) (lf 9372022478413690945710))) (node (node (node (lf 647215) (lf 1153061708850118878) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 14630838362) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216705591) (lf 68725987057693)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 15235326147) (lf 6778560549)) (node (node (lf 10805813397) (lf 3359063) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (lf 981897982156300482) (lf 7181459531)) (node (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 94905178124558541550600218) (lf 46734814781461) (lf 1007667))))))
set_option maxRecDepth 524288 in
private def p2454607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a2661c4510835330619d8388997f099c50d4c938436324a65ec52900dd32ee40d833307860e2265cc42710a5242645a8908996f1f1c3f84cb588962162659c7c7110132c63488856995f214c656c9df195727cc4f84ca9990a248a653c88f105d32960148027063e0d541b68ca39806248a650c49117fd327e3528868993b0ccc1de838898fb31f44844c9b88a2216264cc21b0e11325e44b8858992b22dc4964c938ece1c22648c45d00dd323e4ef89f3124a0d5263dc891112e31ea646c3d91069322e61f89289913149c3874c8793ba32164fe89fa9907316c4ee4c818ce2214a63fc6d10e0131f64e689e498f7294c41d8a4e98f30cfc19e802098ef0f244184c7587f624f645c893c98e700a4013835498e30f244194c6f8a4e156a636c3d518d7226c418496b93b625aa634c6d9100d319e3718be4982b30544924c658666206c1e1838a98c7116c42c49139392244a630c321085a0d4262fc31f072a08c41aa872518bb248c62dc9fd13613166406880b0c2618541b1818918af16740374c5583121a6c629c5970f31314622b806e989f165c42b4c4d863e27ec50088b91166248c4a8893306a612fc08a836e987b171c61e4c4b855a1e6a624c819102930f617d80949853205c447887e984b1b4c3c4487390e62e9c41e8bab10862eb46128c18881b204c2068662984b21cc5d3883d175621245ca868d158628f4347806f08a61a244218c251759307e3e6888b10fd305e4d48c1593e6277a609caed01a62c8a4dbc9cd136d21ce60a8bad10e6305c6244873982a2eb45618a8318260aac6148095094a21cc3c78c17187a307c5d54c29987a2eac60b8c15175a304c43982a5158628f42b7806f08aa309260bcc3d175621cc60982a5158628f460b85970d2601ba60bcc3d175630545d68c1310e61e4415582ad054a2b0c5418a3d10be215c614840b081e101c2258455004201bc2f8856f0b2a205404a861710de02e406f81d10369305661e8bab10e6304c15582ad054a2b0c5418a3d108a305c5ca857d0af615d460a8021012a01bc0ad83430d1e310a624c81717a5311e0658354983f307c4404c3d90e6304c15582ad054a2b0c5418a3d107620fc5d68b950afa15ec2ba8c15004202540378c3d02b60d0c2528c458312106a621c41b0366198a61ec87318260aac1568ac3150628f441d883f175a2e542be8c3d004231060ad86629817123c20d487390e6203c6058792987f22d44d64c2781f20dba608c23106d9302e51e8a8318260ab44398c15172a20fc5d58845175a204c6138ac31822216425288890836031c01085ef17a521ce60982ab054a2b0c5418a3d10e630fc5d6883b108a2eac5ca815902b6054c04a8c0b00de1e4c34685c90cc130fe4398ac3150628f461f8bab107e2e540ac815b1822302c3c94c3f984e217c4398c13054a2b0c51e817d00de1a446138c2590b2307e4448bd290e7309c4398669184921ce6138c1305560ab41528c1f172a211441f8bad175630fc3c9887310b130fe408885910ea106a61ac41b101a220260fcac3150628f43338c3d175a20ec5d58c1f0d1e01ba613cc1305560ab45618a83147a103c6138bad186a2eac41f8b95182a19a461ec6bb0d72025261acc27175a304c2038c34987722c449283529873207461bc6eb102930d644587c1110220243c94c338a462f4a618c7c10f2530be3ba882e985b1c34383876b043d309e609840f055a0a945618a83147a20ec4228bab172a11540378c1f8d1a199c60ac5f50be60082609cac3147a305460f880f1022107c6138c13175a20ec4228bab172a1154229866718571a340374c13984e305460f881108422b0c54184a51825309e60a8c1f1022107c2108ac3150628f460b8bad094a128c04a856f0af6309a60fca831586307c5d68c2b18221e52615cc1f175a30545418a3d094a10742108341068600843cc8c29958628f42be8573184f2e5441f8bab08aa114c0374c1f982a2a0c51e8845172a1e642be8c17083e306e1a083430041305e41d8bab08aa305a60acac3150628f460f817b183605640ad8c0b0f2a30445d68c171829306e60d8c1f983e056c612cb95108a20fc5d68bab1847222c42c4c218a1a185260fca83147a302c60f8c0d00420d046104c1f972a21145d68a3d1506302c60f4c2188321e540d58ac315060bec04a85c31829306e5ca883f175630545618a3d02f6114c03785971835307e3e08794983b08a40fb81f498372e5441f8bab108a2eb460cc88b10ad305e5618a3d107621145d58b9508a615d40374c1595862a0c51e87990f2e1bc4379802102b605545ca884518222eb2609c79718231f643eb8094981f233c452c05b114a230a44fc89f00193036378857d0f31302e37886f300413026006805b113e27ac4604c0786da30164ee8c0393fa24ba600c57b0d7219825ffc335088a106a5f8c811101a2fc25fec47f10cd2fee0068081114627b44674bf9919e02025fbc8b313e92fd627f84fd0f252fce1e5813497e3091439e4bef83ee1c325f6c5210e192fae293870c97d3149c3854be7841a0d925f2c5270e0d2f8e074861497c30eac5994bdf96660ed457e4bdd97a62f6e293860e97b32f5c59983ab162d2f5e1cc839f16352f565c4863117452f4e5e68bd1979e2dcc3188b76979f18dc3168b86979b2dfc5c7862b1751) (q (ReplayFast.packedGroup 6 0x1ebc3904d8787922aaa6c2c3cd0715360e4fe89229b03108c42f4d7f87b220c26bec24b0e8135ee125873c9af316043344d77940e256625f88b7916e25626bac7b10e4135ce35388649ae303e454f4d6f87860ccc1b04d6d88de11fc272844b155d35ae3d887229ad30db412d84bc9acf178c44f4d6581f211c41b74d6384621c926b0c68910ad357e3d787f2914727b44514c0f981e02026aec31f06dd356e3c4858b0acd189642187b10c49356621284be9aaf0eac190842506a135563b087369183230402d4d53814a028c3fc48a1864a227e450889e9aa310dc42949cb81a60d4a3dec0810f7a23544ca89ca851b0a34149864d0c9604fc0a185650ac230224b6c9eb12d911a627e85950a55119e234806908cd0dee0f1837b06c9353e2f686629a9b2264658c8591962117a648c6d10da62eec3df8bc088bf117c6484d4b8b321c1a6a4c7cb04921ce26a3c3c5070d3516627857e9a8716742954d418dc61c2a69fc85710b211746154d3d834606bc2724c2b8d1e30aa3fbc7cd0ba61fda69dc497110534de22d83629a6714f439b4d2f901e1852695c7590e7134a64f288269a3f03a4098492d925a347c4134cfd908a32fa664c6e90e113296407870898f71b8c3834a118a421c1a4d6c7c70e71249623f8cf8916b33f452348b1859e01ba312c47910cd09c652582710c4a0e4445888331036205c5118a53108e20ec5138a4f1936287c1c98cb5145522c6312839104e2292c67b8a171422008c63d8a2b1162203440d88171446294c1c9839b108e20ec4228a1f1436289c5278a3708a20d8c1b080e5042e01bc346885e9163292c31283910ede3292312c2710ffe292c67b8a170052009c31288b11036206440b8a231486294c423883b144e293c64d8a1f06aa24a445a89ad124a34a441c492587c20f8c5158d37143522c63ff8029004e20bc6958a1f06aa24944588833120a0f3c1f18a231992286a695c3db1065342e1ed88308c4b09c45258625102e294c41d8895149d189652582710ffe00a401386251a56287c1aa8d0b125134ae525862501ea34ba685c8b5135a34a2312ca4b0c4a20d2652c83514951896525827118f628ac3ff8cf7142e00a401383db079e0f8c50f8a2314360d5449188b913f6223c529884308f2291c6528229046228ec52186eb0e721ebc43586a7146509c652582710c4a1dbc1c888388c4b09c452586251a16206c51183931a65342e6958d33074e342a695c3911069316664289ee8c4b09c41c88cf7142e287c3128c591a5628ca312c27114960e446964271949618941384d3988462162138c271143e33dc50b8029004e34e469d881b1032288c521831f06aa24a445a89ad10721d0c63f8769147d34ee67b8a1704e2287c4198d398052009c1e783e107c6288c5158a1b063e0d5449288b1120a33244178819102e290c5298d37846211e46524d358f8230a2664c029004a1d0c6644625949628cc51d86251a67226c5154cd3917227ec67c46258c4a334c5118d31903634b63b7883499a709c450f8029004e0c7c1aa8923117227ec668888f14a518961388a1f19ee285c0148027079e0f841f18829105a288c5158a1b063e0d5449188b9139e27ec4478a53197e11e43128ca510ce201c11482310f5e1b3c39c8a4299a31a9c65fc47910d1260e4f1898284e333dc50b827119a525fe4fe897e84e328cc6968a2b1122294c51d86a719ee285c1ed80f50c5628bc62c8ccf106a286c138875d197e33445114d2d99ee285c1ed80f51a5a294c40b88351a5f333c3ae8cbf1436290c114823118ca288a669c3db106620e440d88191446290c3ba8cd3197d34b667b8a1707b603d46968a231036319441a8229197d34b6519861f08f221a44fd88b9134e34a46964cc99992099a696ccf7142e0f6c41a8c591a5728bc3158a3a98b32034508802301d231641b18cf1859e0d9265fc7430ed21d746788cbe9a531d0c3ab87631a52290a678ca4319e228fa694cc7f147d252e040848911a627244a54c939012324a693c46110b1349637288149a471a2442f4d218dca1c222d3c42707f916962d285a69a3f22dc4f44d1d866a11141b04d1b87a20c6426f48d7932e22be04088af11ad346640d88329a2f10b41fe490390221e52138c7431122294c1e4881b0052009464e8c65066611bc264822910d20d844fd82711172286c48182669a2b1ee44324d13878620d267bccf714653446228885e99e333c463f4d0f82b61082485c8b71215241e4f189069a1b32144d34d0b8eea286a684c43706b2341e5fb88529a0b269c3804d0380de14a43864c7f805600a463f4bf797ee249a680c6d10e4133fe368872499fb1e7451f4cc18916330267dc2450e7133e6353886899ef18cc51d4cf592a61312679c81b19b533c64d4890499df1f6c43f4ced90ca32144cc4ceb85ee0252674c763105d339e3ab882e99cb0f0c4194ce399be254a670c607145d169e2d38864928b25142204cbf805200943a18775197d337e4f98924935327cc4d448e79342239a66eccd5104d336e3b7882e99b31ec43944cd78a46183a4f0c92f13fa2542459c8b313c123a64f588e899ab27844f1895499a708c450d4cd18462290a667c7751919333643485b310cd332e0408147119e23ae4f688ea999308c43ab8a42998b33144914cc7990e21a2662c8b913f6) (ReplayFast.packedGroup 6 0x3a3e2bd879898d30f7c72c49d193e627446344e8d8af61e4a745c7f10b7a1fe2744c7af0fe13a1e3af88349d0b33e45b94e838af6172a740c6a716e539fe1cb8c269cfb013409b4e7b86a2249e4f189269cf3086438449bf93e626fa271c17709c539de40e8880919f205c44048c3907639bc3da8081119e27b446187a50f46016a73ac5950e0d39ce0d6841a9ce30a9420c48cd919a0202737c67f087e214a736c2e705ca0db2735c4871cd31aac4344e6781a210fc1a94e6582ea0d4a464c05b132a2322731c67116e9398618c87730fe1228e451800c9c9339241ef8b7f07ba38f2481c903083125964ed89649cbf0b6416b836c9cbb20243834e5b81960d4a4b1c9ed12c539267248bd31cb31dd441c4e578eea2f4a72ac1e50449394e026812c9ca307b40f584189c9f013409a4e4d8eda20d2725c2c70831392644d8bd29c8f1ebc4434e458f3a2df2721c7b110c9390615684189c7f06840bb81cc9c7b2dcc31a8ae69c770c643f84c6b8eea31aa41bc775106d38e63ba88349c6f17845ba4d9d8a4a1c1a063c0c71b3938d61228386936b278c4da87229c670c9c23f83fc9c632ff443384af88ea2cca256c24b071d0e36257808f09590e161c6880d070933ee4108cfa9c5f121c716c6b510d135ee37788211af538ae24f8c3c9c5330541a84e278d261a440374e25836612c2711c745104e320c3924e21892a041c1c44e1f96ae109c5b54e1d8736386e193847106d935fe3b88d7e9c3327444034e17911e339a675c04319d538563e784a31101384e01780330c2938463b1870e9bbb0bb43f84dcb85da1fd26e2c321063e2cc26cdca930129364e40b8b8e9ae3198c33285070b01329e36886d3177123364f588cc990f13f42c048e5805e00cc30b40ff810203fc46989c911c9296e190835080bf12841c7405d80be296c02e48b9902e329a02ec8b900ba31e63b78c86983720ec6b9406186660d8a02ec05d00c21a7a557c2ad0f3122e602f88b914b71a246c949f19c1e2aea45ccac30eba27c4375805f10322aec6e5805d142a296c030866b15ae1a7c2f68815063a377460d8c79155e366c5558841106a371456d86a7124a11fc45c8a01126635c26eec57d0cd2377c6cd4dc593e220646e587d11bba21fa4bec9e312f936462be87929abf1f4443f49f18eae2b3c40c8abb00ba01843358d9115ae20f4417889b15861a7c5598d5f13fe27cc4f88d51154e37143198a9e9abf2b0c4478adb0d4e357a6c8cabb00be1a246c84e0f8c562ada4d5c9e31355383623c8dfe9c17226c6734e098f2219a26ffc31f1aa20e4c6ff4e078ec620d2702c6d10e8e36d26c3c52d1b0d380e3f087929c031b643d88daa9bff27d4499836e926f256c49b4dfd8dca1c1a6fac01d018235e26f8c84310cd373e3c884209b37020c02e8d8f818a057263cca1514b631e26c4c3331029361e6c487929b070f7426f4d538ffe219a02fcac300be3762679c88b0f8e207443f4c87814a027c52d80870ab2156c28c8540925f321c432469d9be221a202fcdf50d3a2b1c6e5805f00ba37f46798adb102e220c419882f10fe0e443a187c71b9e1dc45658aa310b2108c2638d8f08ca2a9c250820515560c7c11883511b0624ba679cac3157e1a944228dfd0d3a2b1c6e48ce715961b444328a0113c626d46a98d8719e62aaa6c3c7430ee2366a6b6c0a3014211bc6b68d8709cd339e40c8ce69b9302940518dc89adb028c0508d6c9bfb22546fa4dfb9b4621926fcc8191bef1d7441a4df580ba018434d4df3814a028c3ce87f30f7e2b3a656ccad104d379623783869b5f0cd4692469d80ba01846d78de50d3931be3b48c6e9bcb1d946374daf9bca1d946d74df1990e209a6cdcd9b0e4537be2bf87989bcb01740308de50dca1a5c6f6c76517c9379602e80611bca1b8c3a787070a4e1a5a6f2c0a50146021404387df111637926f5c47510cd17de00d801f0bed234646880809bd31b8c6f3c74f0e0d37963b287f8933f26844cf4de3803a056c6bc4de18d122f4a6efc8130afa19a420b8c0c9bbb223c6edcac31bb32b4c3188aba9b8b028404f83db1b89375e40887929ae30e441f08d7106dd37563a88dd18dc61c226e6c841085a214a43bc8770f25372e6e58abb1b9a223c561863115a532e64208cb898df029404f8c6e9b9b372c6e680a501461fd456b87c1159e37446a94d8d9b1a2b3a6e9c631158537463ce8765158d373e3e387c115961b645674dcd9b26021c04186890d7d372e04380830d8537263d787f49ac71b446b149fb90a608144fc8c9506a122e65558adb107602140418ab3096632fc4fd88b913de214c2118437084e2a9c5578dc7866a106a6e2c0e9026d370e62c88529b8332ac4cd4dbf863e0d426dec1390c9936ee19d8418984311bc44049b181963082497c92f13620db4391846f0f5e22026dcc0e306cd36de1f380e907d936766ce88149b6b08143804db38f1a10826d8c8950eae1fe26d7c0a501461fca6d6c0d306a936ae11887229b5311e465f8da786da3696500893393c624ca6d1ca011b43278c4da4d9f8dd61e4a6cec01b003a1bd26cdc2311545366621188529b2f08141ac4d959a720d4a6c9cabb1b232adc3158ac299cb206c6724d8f9066131c042808308a233942554d8d8f821fd26afcacf108602940518d5f10c9362e0f488149b13))) (q (ReplayFast.packedGroup 6 0x234278acf0b1e2a2c2478bc62b16093c562ed83211dee3c4c5c98b87198a18e45b08ae907c220cc40c881b17163c4459b4f13864218bc3158aed175a33145b283e11066206440d8ba516763c463688f0f9d6e3c364bd89fe9e172e543158b849e1325ec3688b8a9e0f2c843518b1e9e071b547814cc588ea33144f94f0591d62fe2781c6d717f53c0678083b507562bea780cb01075e2c6a77fceff07460ebc58b4eff95f60e6457e4efd9df612ba4f9c42513e53bee4238845169d3be642384ae9def3bdc77c8b950d5a2e1a77cc6a50d4e2e1277bcbad17261a8c5d04ef5864e0db2779c29f0f2d3bc65d4867117393bbe2dd85c50ab13bb64138bd50e963bae5848ee98c622c12773c9950f3a270a772c0eb08b20d8a771cee315fa0ee45704ee3874a0e8c56e4ee19016183427e86669dbf2d043ce8b3c9dbb06b40af4edb975a19c45d04ed9976e1d2c58a4ed785ea0be40fa4ed584921d02769cbb31da31e745e04ecf855a1e52766c5c10f253b2e3ac87369d93210441e8b569d8f06c40874ec583861b32761c5c50a813b0641f883d173535ae36c8d6a9d732e9c3388b9a895f12bc75c4ebf88ea11fc59944af90d23adc2574ebd835a057275dcbc50f3a2eda75ccb49197e2cc275bc47f10d1358e5db8b15177e358c5a34eb5811e1b0a759c031005e0d92360c6f3066e205235ec6c101221af2758c08d01121b0a757c84110762d72756c5ef0de22052755c1b10215154e291855294ef2a0c53b4ea983620442753c6ed0e6d3a967528afd073a2b72752c3b307362b82751ca4d15a601ba750cba30c7a2bba72acba30ce22e5a70ccb3d14a22c5a626caeb01f22ce254dc671170d2a0e5418b870c6a2bb254bca930d36183a549c615030e183a547c3390be22052545c83f10822d3a543c2c50f292a0e318863d15d129fe4e78631004129ee4c48671139d283600d8339141929de5d48b8f0c662bd2539cb23163e18c45954a6f80d60572535c04500861d02533c6d114c708c44bd87250c4e0dc252fcb43139a07ac1c349e383ca278a52ccadf079e2c5a528c20518c1292659e83cf15dd285632b8792941b038c4fec36506c60b3c11049f386420e9c4f6c20506a127ae0e183b30989278e163821e93b7278425e4021946a00824ecca3113b1275e51689d693ab28944ea49d394a2274a4e7ca3d139d273652689cc939329544e449c39492270a4d2ca211349268e50c89a2934329144d04995948226524c7ca1d131d262e514898a931328e44c444ad904212b204aca150129253e509894e807f00b401f4035941600d2027c0311ca9012e016804e804b025c0124037812e012a012c0370049012e01b804a812b283404a40198032025200bc0170129005600a8094804329ec01049d994ee00824ebca7300412756535802093a72a5c01049cf950600824e6ca930041272654d802093872a3c01049a594ce00824d1ca5f004126865458020932b2a1c010498f94c600824c5ca6f0041262653f8020929f2964010408b81160082044c0890041011602280208087010c010403f807e008201ac03500410236046802080830104010405b929e016a006c94f001902064ca80809157265445548c79392231a456c9c9115922a64e488a8923b272448e45eb93b617aa453c9db114d23ee4ed88fa91c7276c47148df93b6237a45fc9db117d1b864f686e0866327b4198498793da270a4b7c9ed12dd243e4f6890e91bb27b446e490d93d6243247fc9eb11fd23de4f188f69197278c465497b93e638620f0c9f303c125ce4f9898a927f27cc49f48f593fa23d24adc9fd131102de4ad80b69287256c4a145b5934216d2469c9a111a5257e4d0898e92bb26844c344f9939a13e2403c9d9100d24864eb880691ef274c40348f5939e201a46cc9d5100d1b864d186e091ab269437045eb92f617aa2dac9730b6913e64ae84f891a7257c27c433192420cc20f0c8f503c1232e47b81e0816f236405b408191aa0202463c8d30101016e465805a918b231402d48ad918e016a006c8ad001922ae455800c915322a400648a7914e0032625c6f318950a36425828c818f0e5c62640c5818a031a6fac5f51be9378e2fa8de29d3f226469f4bdd904a2f72711c6d11c450dee19e837a924b211c4924cd98db2336274ec3e31cb132ce40e8cb29c57011471544ad867a12b271ac3e31c9d38864108e349a930f1c7104cc3866a330a5fec6ef1a91040601c8100860f026c183430581360c120e2c0990389071e04c81c681b3009c06c4537908e2ff2104c029041108e601d8238846f00ec11b4533807a14ca29ac03d0a6d145601e85348a2700ac28a40498056144a012c0250091173e04e85ce8097009402540d7804e035a74dc83b10cd39561638e54996b225c65a4e9987aa34726a1c0331a851506022854081db00bc07640ef805e03ba078c02f01e10c6e051831a809f00fc02741d1814207420e6c0a1039930f60228c3c82170104085410f8082043a086c041021909560218254849f010c127411180820442079c02f01e5089e0188226839f02840e742538086094a12bc04304ad094602182508a5700cc295422580620892110c0310441088e0188222843f00c410f4e3f814238fa643c595190d11a601984689d2f070c1d484be9d2b062434f8e9380da11b2748c57b0cc1) (q (ReplayFast.packedGroup 6 0x18fc7b28bcb1efa1a9c5c84f7d96263eec7dc8bb51f6e3df27ddc395074e3eea7bec7631ef93ede5c88fb71ec7281c45b89ff127e2804493832108ea10947b14fbb875a3d2c5a24fb9962633145c88fb78c663d2c5a28ce71ede2ef27b2cf651f6b35845c14f659ac22c0c7408f649f670b846654fb186a60ff425e8e97097e02ac0b2830101b2237c4684d39924e34e452d4f6594622adc190863f1a7e2d7c23a8425074e3d944344f6181563d827d7c5c1190d3eb67d483fc9f571efc39b4fa99286281a7d3c3af1f070c847c145ff86aa20042ff87009f4b328c4f94fa3905e20cc7a58fa107c22bbc57087511ede2bc27d0cfa11ede2cca7d0cb670ea22da27cfc5e9114d1a7623a83b50d393e763808bf90b1e22927cdc7ad00b6271a7ccc297122623827cbcac91512303a7cac30704d53cf679e8b389f2708147c74f91904e277c7c7c9a919be1c044d883549f0f1c247c38b649f1b1b7c7c5c5e712f53e26117822d17f53e1e0fb8d56925f24bc4134f859aae098425e4f8388523e0610083509eff389c42b4f4191ee192c3268f5d0db6161c2d1813f1dfb15a44b688c0947328e47a08efd1e593df64348eb708ea2d1463b8b6e9dfb2f4c77e8f7b975a3dd65c9862b17053c464a0898d051a0fea77ecef71e3a3bf45b98b85163e2e1c2ed83210cda1da47ba8b8d1e2228044ff88f712e61dfc3254f1190d23c447bcc47516c13bf63b48efd163a3dde3158b229dfb3dd477b8f1d0642339c77e85d90c562e9c7ae8ba49dfb2dd45bd8b7d0bc23d726b4c39106420fc41e783e116722d8c77e8ebf084a28045038927126622dc6b48a5a9eeb1b9442b88590e0e16740c486969e8328e472e8f409ee733e474b8f71916e281a7b7ceb708fe0e541188da51de93db63b187089ed73d2c59b4e5d8a4e1da472e882e9ed30f8441c4f67903620ba63bc81b18ed3d9650089ff140e249c49f88b71ec70d4c1fe8e97097e0594055818f1ec3051c06c88df11d93d7e23f836e9ebb1b643d8897b13fe21927adc5270ed21c1a7a8c6e30ea2206439b4f4194723d645398f411e9f2f247a4cbad1e8f18c45c94f419dee3c747a38b8f160a0ebc7a08a011166209c3a187490a4e31ec5c54f41957628d443484751e813d1e7a88ef71eba1b3c78e8f47140222cc7a78f491eb53d3e5d483af104e1d0c5f24f498c62281c45b8f49127e337c19085f914962a447a78475074e109474b835307fa0fec52d84bd027e050c0eb82010602036446d890d113e1b7c14b4f479e3a21a423a8f4f10d211d43188a3d15863d1a7aecf5d1ea33d445844f5d86423c747a4897b0bc22e547adc63117393d264ef89ff10d211d47a783af104e18c4789c7430e92149c63d8ba494733bdc35e8f1d07e23c4c51c8bb516162e8c5928bb706422f545d98f491402281c4938933116e3d6c5b38475074e109474b8a5b097a096c1b68b3d149234627adca41158e32c27a4ca41158e21a423a8cb116cd28e635e83f11e2628e47a48f5997563d5e5e38f4d8c622e427a4cef71e3a3d2451a8f4d17253d565fc879f11493d267a48a729ea7120c2408c0e9ea318c45884f4f9e9e2db2776c3af1dd93d267a48ef71e3a3d443188bc89ea33d445518a1d162232c47808b011dda11d466989dc9ea333147a8863116d93d463188f4f949a2b4c6584f499dee3c747a44a399dee3c7451c8a3517262e447a6cb0515762c7c6628f4199622d82788ceb710ca2cdc3d88abf90360f2478a8b8a94733c747888ba114722c1c55f8b21173e33146588b629e7f036445488e09e7b2d8c79bc81b18e13c563ab88309e233c742f08f1517562cb45898bcb0c660c846628f4b19ce2d147888bbc9e2b178479b8b230c662b7c6738b270da23d145978f1d162e3c541938f0c9e6f178478e83211e9218cc79b8b151e8225ec4ff88691e2a11d47a54f3786423c7479e8f3716e227cc49188f50da2339c5df4f37896e3cda79ec3211e3a33147a58f15140223dc3688f3d19ce2da279ecf3d1e7e3ccc02e880b1c2632c278acf1d1e2a21a27a5c81b10660f241e78ae49e932eb451e8ac3161233147a3ccb116c93d1640d83cf10653cfe79f8f331e793d0e0a18c089e83298450e8a1b15460c842fc86d10daa1b5c586881919622c0423a842519f228044ff8a07124e24fc45b83fd1d2e04fc0a1889f11b620cc06c839106a53cfe368880b103223945658cb09e7b2a7c50c8cb09e77237c4624f3794aa2b6c6588b709e2b11fc75f8a25155632c2789cf1508de3cdc7894f0b9e162dd279ccabf0032005400b89889e6f2f4c40b8cda9e273ca47898bd29e6b0c844bd4f139dee3c747898b8316f22c0c5bb8b7516e62c744348cc50bc20c845008b5f11ee1b445bd88190c6620cc1f08ae69e273c7477b8f1317122e4c5828b85163e2e1c4348cc50bb60c845008b6111ee1b4431c8b8b15d22064799c3e110653c4e78e8f131e6318ac5d14f138bb218ac5848f1316453c565e98f151e5f205c4414f2d97022eac795c62b17213c5678a8f2996a23c9e5a58f258c562d32791cf0502893c5678e8f151e432c7478fcb230c562c7a78ec847109a2e8278ac3211dee3c545c18b7916062ddc5ba8b73198a17845af863315ce0f84419881910362dec7888b349e2b3c545d1862b1711145636e85149e37120407f4f1991c6) (ReplayFast.packedGroup 6 0xc842168ff905a63f941c88395074e0eb459d8b6515da206c5c385d92006219c50089ff11ee32ac49f86cf1b9a0ff41fd86810d061e04144828b115a2e9c60688ef0f2a051c3cc80a70b86273c19e8d49002d400e40d87bb1e2a2e927f2cac114760c8421690011fca219a800c321085a1edc3dd82e1174e2e941fd86eb0eae25044938a5b14a207dc3848ba29ff31b7c5848ac1147618fc190842d170e17647fc8fff940227fc47b8cab127e37341fd86810d061e040ef82b91192245414b4ff9950228ec5608ff9074e2d941ca8b3b085a219c66688c70102233447789151ff63734340868311821ea45d18ffd8ec631da7fdc32113ea27bc49388f7127a0ff41fd81df0f0e0a5c02b8201028e033c1ab4ff9864210b47fb8ccd1fcb28044ff8927195624fc7da8f831b9a0ff43408fe511d223027fbc321085a231c46688ef1fee37343408683118231d67c182b918ea248a7fbc32113ea27bc493893d1fca0ff22fdc321085a19ec6e689ef127a32141fe83fb10ce21a467c86ab0dbe18e458289f50c7e10b42fd8395074e3daa2fdc2e1124e0c8452d8f8306a63f940fc85fb11de23dc4898787052d3fd606a83569fcb0c847da8353019e051a78fc2d508fe11d436f8f1f16763cdc5b24f1f88ea11fc78f8fe515f93c7e7fa83ad08ea11fc78f4ff58cf637344fa892708ea11fc190842d06a6034c78fc62b1ed528e614b840085ab28e416a8b2d1e3e358458e4ff38d4e2c7a69fc63915bd0b5651c82d5175634fc6b08b769a7f2eb44238b0915822a04190863f1a7e2d9423a8425074e1b7c4cb89f314b62e8c0fb8b870bb23fc44338a0111ee1b3c7b64ff18ec63fbe3848fed8dc61b945d28f658f622e9a4cbc3a7084a11d442383211246337c49e8c8512a60ff41fd886710d212fc0cc82e10b66059446688af11e2265c0e3862f0d6d34fe5618a3d1a7d0b567b282d51e553fae2ee85df11453f9e0f582ae9e37120c78d4fe3920a099216acf6514720b544238fde85ab0b547ef4f05884a3c127f0c5d917253f7e3158b929fbb2dc42388b469fb70cf419f89c89fab025c04d826a9fa30ff478cc1390cc50b9616d82e504c91b2636484be85ab0b5436f4d3986de39b478c81008dbf17e45e942d585aa1b7c1ca83a7075a3f8416a83ad074e0e5442c885708ba01747ef8c2a8dbf0b5469c86df1faa3f6c3538fd09fb7216442b842308ba017452d8c2b1246321475b8f3714493f5669c83f10f5e216442b868f08ca0b346b6c76f0fe11b7e0fb82050dbe216442b845d00ba30ac0198e1114811b7e36f82051ada0fc442c88570d1e11943538859059a08143d78b891f431d8c3f84d6d87e212bc434881b08ea35b441883cf1edf18e45724d6d8ec62d9a36fcd6d0dbe120c7ee4d6d8c563f4236fc63f1ada1aa435386de9adb281c45b89ff127e28047ea820516ce07dc1908fdb16663e847b787090dc62da269ccd6d0d4e3f8c69c8fe69fd31b4c5c64d399a7228027f1cd6d0d4e3f8c7f3cfd110ce11d47188fe58c723d2a7f1c2d51ada1a9c35486ab0dbe3f4642c885708ba017451a8c2a8dbf28044938fb513fe24fc10081f900520c8431f8fd1090211d45588a7111a22fe442c842306a6033c7e186df114d3f4650089271f6a27fc49f8933040207e410283210c7e2164211835307fa0fec06780d3028e23b447788eb11c6244c080836f1fa23f867a58b329fa3281c45b8a011b4207dc25f84bd01320c0412d826117f20a5c6b58a851baa2a226b6cd6d090621947ee8483140e22dc7e989ff127e2804499832110b2215c211805d07fa3f447f04fdd940e22dc7e989ff127e2804499832110b23f6c2118b3307fa3f460ca836e9adb18fc16a8865140227fc49f8a07116e3f541908fd108fe3f746b688651fc32804493885910ae108c22e83531856034c7efcf4b14493f7631f8865140227fc49f8a07116e3f541908ebf1fb72804493885908460d4c0698f4a9fa318fc16a8865140227fc49f8a07116e3f544938fb5064221642118a5b06a60ff4067814711da3f5c22e8fd11fb3017442b4fd19fa207e410281f71402249c1908c730066282c52088a70bba23dc367870c9faf18ac5b04fd5924e3ed41908c73126611d42128cc51d2e12f452d835307fa0fec180830304b607e406781471dea23b44778913052e1b7c4538a6914ba2a1440d83cf0ec620c236fc5dd0dbe23da16ac2d51f9f1a9c5824f0581a63a5c671835288531bcc151879485ab3c14580847510d23f3c50388b713fe24fc5008927084a11d45308aa10c7e296c7e9842905a93f4e21281bb097d3f466158856885310a450e8aa306420adc1fd8d3f08ea2c0248ec0f915b90b5650089271f6a281c45b89ff127e0c8423a842505aa12f41fe835300fe02ac0a388ef123a0c127e7c39107263f3668c8afc9f6b0c842158f7d81aa0d4a782ca1d154634fa16aca07116e27fc49f8a01124e0c8423a842507fa0fec1a984bd0156051c16a8f049ecb28e47b288471f6a2f2a7b2ca391efa3d947ab4fcb834e13927e4c019002a010a7e3c35302ce0ff27e2c63d15ed3f0e475890f052e100405581469f831b943864fbf8dc61d3c3844fbd99f22e427cec2050da21eec7ce4f558f6e3d527d8c32108ea10947d8492d840a1d2c4968a5a9f77249c7dcc3531f6f032c3094f7d9472)))) (q (q (ReplayFast.packedGroup 6 0x32ac49f8dcd07fa0fec335813905123ba45888ee115ba0e5c7e64ee18bda20cc309860f1012203440c881b1dc2032c06f8d4f0cce263c81083569d03005c4c74a2b94362a84190842d1f8e28ac4348a0113fe249c655893f14b60d4c6e683fd07f60adc0eb80ab0cfa231446488ad11f624544778209028e1e7403d829694573f1c5308aa1064210b435586a91d0227d44f78927127a32141a983fd07f6219c0558fb28bd70c8421683f11d5e28ac2f58391072a0ebc1d383ad0f0e21a450089ff124e24fc1fe83fb19560a2409c85ed064210b41f88eaf1b9a39bc335867d0572407c4198f4b0c26183c404880d10323b8457080cb01be353c333835713aa40862e081f70d8607d40478254a03f17b45258ad1118a237c5ed8bb3040a0d5c05580d89227005c4e647878d4e3dac67b45eb945617b431f8321085a3f1c80489f513de249c49e8c8518e6296c7c1835307fa0fec67c886710d207e405582e10d56051c47688ef11be244c06c82970f0e23dc2f580071572406a804c321085a37343358e8110d23eec5004fc7864210b47e350078c7e0c84216900713ea27bc493893d190a31cc52d8f8306a60ff41fd8cf910ce21a40fc80ab05c21aac0a388ed11de237c48980d9052e1e1c47b85eb000e406c31e8ad0a00f0c842168dcd0cd619f463a90071d0221a450089ff124e24fc639835314a20ff445680cb0156238406c863d20113a063628dcc94572f4c7408395074e0eb45154e81864210b480f8b351d023f1e73789f513de249c49e8fc69d032ad4517863f064210b47408869140227fc4938933195624fc1b78dcd07fa065433e8f1ea03f18fc742881b1ec631c45af501d9cde2fdc733501b8d521aac190842d1f8627d44f78927127a32141a983fd07f6219c0668fb29f871aa43558321085a373433e8c75114a23245fc89c51f86219c50089ff124e24fc78f83fc9f870c8421687b705c20fec3d58941124e294263ac32118e93cee79d80d88b1b11fc23a858d15fa2c0477486e19e6e2c422c6c28b07e20b5475786e10722163451cc76f1071163616a83f11d5e0a2c37083ad075e11d4240847f09060c842168b7f15222b445a18b6d19ee28e44fa89ef13ee249c642899f10ca405c335858d00b23f0c4578979203208141ab816d82da173c366501996fe2ecc804852701960d5c0fb8fc117821ec45dd90158eca35022c6c66b075e11d45b6847f16862dfc240848307e2163480a50178bda2f6c5d982051f6f3edc1ab501599ee2b445488ad3149a292c343868b00de0ad44528fc317f116361d7847f16860eb467b847516da2b44548848109060fc47e188c711e607142c686cc9f8721943da8fc3178125a6463896911c2002406c50138f622eea51ccb7f08fe2d0c67b85ed08ea2db45688a91149612042418321085a0fc46e68e6f0cd619f45ed8bb31da608143ce87a9114a22b44608bf911c224347e18a0113fe249c49f835701b200240558a389f87219468a87af177620843ac86eb0fe21ce43ca82eb062e092c1574cf78d4e2e3a370c47508fe14d43708ab11e6e2aa2370c53508ea120423f84830c7e0c8421686e1124e31cc52d8f8306a629440fc80cb19ee399c319811b16e617b4309866b1b9a27bc4fb893d190a267c80886cb0d9a21942d28bf9157e1ec47e1501194e229a4542900d87923ffe40d8e0699ef10b4190892706a6032c23a847f145617b430a8f4b0a4e3862515cf4b16691b8631f894113ea28047ff8dcd1252248c3628909145618cc67b8a7910ca11d423f863f0dc2345455fcabf202128ae23a847f145611fc23a900d10ca18fc3708d151e9640466738b3e8d9712042418321085a1aa4365500f8f020a5a55fcabf16c11b862408483118e2fe447786e0a01b29c4534871314b928ae50b8a2b14461c4e40d8f328dc3373433e842d1cde12042418321114a230c10082b90f520afc2008147016a002400588f50dc21c4c38d82649fff27d46e6867d085a39bc50089410902120c1908c7314b63e0c7ff8f1f03f22304200890d052e29e43be8c1aa01718c455c4535885a0c8429a89f5124e0d4c0658a5b03ee294480488b3104e1d0c3188bd319122e22804cb7f176617b47f2c5270c2925a64638bf911c23f0c06c80ad015623dc3c384008d972fe445287a31f8514d62408483064210b46e68e6f0cd619f48038fe5124e22cc6398a5b1f060d4c52881f9114a232445680cb12d2238436286cb11aa18f406c800b015a23dc001853517f123565bf85b58bda184a29ac8270c621d2429a88d511861dfc43285b51409401e2168ad1156a24b42f68bdb15893f967f29005822629da7ffca011282373433e8e6f0902120c190842d14b63e0c78f81f9114a23242008bf9122a1aa414b88c310c93f967f290031ffe18c452550038c622a427ffca0118361ebc3538dcd0cfa19ac7378475090211fc24188c317a618c42f68b4317822f6c5d9820514a21ea449488a5121222f448c8bf9004a0c1c68a826b04c62eec3a1822910421bac39c4ff994b63e0c0fc8c089fcb3734335842d16e62e3c2f6892d17ba2e227efc5210c1d3c7e1908f8306a622b405588ef028d0a2e14585fb9fbe2eb2145c32105aa10b41f88eaf1e3e17ec51d8ac1051601ec5c385d90d6a3ffc43446df8d6a2e1a145c6df16122b0c5608a3b0c7e) (q (ReplayFast.packedGroup 6 0x2064593823106ea3c0e057885107f935a645b881b1e8a2b7c6b488329cc7120c2408bf89ad30e441e48abf1635186e6558cb90c3618cc58f461b96362b7c7a28f3307c22c5c58f881910720c9c23f8b2704620dd430d897b0ed21b445924ca5813a0b541f88eaf165e1e1c5918ff318e33adc4348b1708ea206c6388b1a980f0c9c7af4abf88ea14523c3c09d14e519063a48231180e209a2fdc9f513de256c326864b02860fe42d68f0311ed1456213828b838612fa0cacaa7002a006400b89a4822f3bd458b409d85aa0a2c04e8b15032a2c542168edb1b9a27bc49e83f11d5e0c8428a8ba107fa04fc0a185fb1706256c4fa88b31266249c52d8f8306a629440fb81f9176e07145e48ef70f0e19045a3811706dd1e1e56c8a9914a6036446d88e11726227c45685e10abe192a0e2c8270e861d240e28bbe8a2b2c540ca8b150bf62e0c76d8dcd13ea249c5d68321085a0d4c52880cb176e3d1c5e4851515f21b863198b928c83206c67445159e8a3f945a3880b08e23ccc5b8409d85160fc416a8eaf013a0e4428a8b09160e1b2c23f8afd1dd634645884515813a0a2c16a8395075e0eb428a86e107e23abc36586411739145604e83ad075e0e5428a86e196762ea47a28aec8a2b02741d683a7072a0e44145832107e20b5475785150c8219c46e689f51e963dac41988390bc2206447b8b3f0ed21b4459e464196723d145754515813a0e9c1ca83af075a0b5414587870902120c19083f11d5e2e747788a4b15222b446e689f513de260c4ad8c8510ca2e3c2f088f70c9619342d684f702862fe44688f1b114625ac28a8628878f19ec731409d85160b541f88eaf013a2c2458386cb08fe11d457e8b011dd61b8204ec28b06420b5421683f11d5e02745ca83c7157e248c64a893d190a27e41fe88690c82373255fc3c70e2610b41f88eaf14b63e0c52881f703f22e8c55f8a5f972a2b0451d8a81064210b41f88eaf1b9a164433c88c51dee2e1c43485e1140227fc47b893f0d9e0ff438481430ea2229c36d8ba48e272e54190842d07e23abc5d4892d17462f4c55f8dcd14be248c49e8712957f27bc6428ef710d1297e216832106a6032c52d81f71b9a19ac3c288270e863294309478593be277449f8713990a0ff43208868878f0fc4757847f08ea2cec5b28f37023710b45d4892d17462f4c08d8c9513d23c4c413411b885a2ea44968ba317a6296c0fb811b13ea22cc41387430e922e940e2c5271a81046e2168a5b03f207dc19083531f062ea44968ba3172a12042418ac114762a046e685910cf222944648bf9122a271435781c502363fe47c687aa838b277c4ff882710ca1d0c7f7411b927e1c4a04ec28b07e20b54757809d1f8e1b2c51b8a7d157a23c45ce811b1246325464289f91f8621a208dc6cb157a29f451b8fc7038a0c842168a5b1f0607e408d8aeb203621a450089ff195624fc6e6900907fa0fec2c885d711923c7c47b891500f6403a08dc6cb023627bc6428cf91709046e3658abd14fa28dc7e390091f86202c6b48832813b11fc23a83c7013a32544fc8dcd0ce23cf204ec1c5078e11d4240847f09060c842168c7314b63e0c1a98a5103f21e1433886a51b9a27d44f789f712b632144cf8a5f019a18cc08d90110d9a02742d28bf9157e228c2f38f4094bf032c5288f4b1f4638644058fe48f0b11d423f8f3c878f11d423f846f038a0c842168fb30ce237344fa89ef124e22cc4ad8c8514b60d4c52881f701963ee45d9900516da2d0c35288650f5e2bd41e38fe5101e175c40588130be217bc32588f714be15743c2879b17813f360c181369f73209c31887431f72203c5f48eec9f733f945c44fb3973a23c63188b84838b0c8421681c50d9628dc53e8abd16ea19ec6e689ef127a32141fd886710d2333417086ab1fed1b2e33886a51b9a163662c8868838b11fc23a8bd3038a2dd459a8b5f0ce237344fa892714a23ff45bc41c588ea12042418321085a19ec6e689f513de27dc493895b190a267c6398a5b1f6a3e0c1a98a5103f2033c069858d0d4a176c432864b11ee16b43c284f7038a00362b4897100b6295c00641c580aa161c366862b038a23c453c88cc8b1b034c33d8dcd13de24f423a847f14fa2af459c86cb10363e8a145c58d162a0a2c0cac395075e0eb45a38bc91e8a2be2057c195015e051a4c9c66b0c250a2e145858d170617b458a832105aa10b44c989f5124e0d4c5288bb701963f945c1499397062c542f685eb179210b46e68993125230fc3358b830c1e14345ed8ce7176e38145df4ee18da21d1c38049938cd6264a2f5cb83064210b44968bb71dc210b44968bb70bd62e0a4c9c3211f711c4e05580ad080225ec16f900e8b1b0a2c31f83f105aa3abc2c68b0916ee17b44c98ccb072a0ebc1d383ad16762ea43898b6499972b0451d8a81064210b45158ba918ea27d44f78927127a32141a983fd10ce21a46668167015640040cc8cca98eb0c842168dcd0b2231d4342816b02ea0ff41a989271281264e23f847516762d944c983af075a2ea4389c71315d9264e23a8b6508fe2cec5158f3717511a1634288ad132528ae5bb8321085a24b45d18a2b1dc327d4493835301963f92515cb77085a24b45d185eb9b9a19ac5ed458d851618fc19082d5085a0fc4757858d0bd62c0c51583911f9e21a450089ff124e) (ReplayFast.packedGroup 6 0x3fac0a381f91fe93d865fb8dcc9e9710b4190847511362d7c75f867b1b9a27d44938f4b1e9b0eb44e54ee98cf62dca4b4cbf706a517ee130842d0236211c19085f912d217ec35286ab0d4e3de47818ee91e9a3f1c80489f513de249c49e83531ec20ff27a6c3a716c13ba642383ad1dd24022781c5ed1ded3ba64238321075a4074352842d13ea27e449388b71da614545588a71203517ee2fc842d108e0c847748f4d0d9621a450089ff1e06249c6558b631b9a17b433590090c260e441ca80cb16660d5c40d85fa9e9b11d475f8f4b95ca3c6e40d8f17879e34b2774c5f9108e0eb477486cb10d227fc7818cab16c617b48044ee988ea14d2769c02700520d5a751c6711b99399640c881b167d23c6065899284c309844788e639e2e2c0a3c3c3a90f0d23c61308fcf0bf2098404e811b1626225c580847514c2286c423832110d228044ff8a07124e22dc79e8add1cc62c1c4788e6515f923c61908847084a11d449f83fd028604fc1fd83931b52296c1a982dd03b60adc4784e6590360f3c6fb8e07161a2c2c58286d10bc225ea731ca07116e3cf456e8321108e109423a89ff127e0ff409c85f90c7e17b43448f630cce198c309860f072613f42e080df190e2bf44c7881b1ff9098608d809d04c222545eecf2b170128ae1f08df88e270cfc19e89d684c3211c19085f904c21c4c54a8a4f173e1a944b48b6f08ea10941d38869140227fc5038927127e22dc52d83531f060fec1fe8f3d097a07e409f8143060223c24b4c11b11360272478c0d911b6243444f8f8d052d20b623a88688a6b18cc5b043778dd6206c416873906ee092c40a8ead0be2010a130c11b0bf2027431f82610e2623c4781853491e3211c7de4713813a225408d45fb840a381c5b34261813a046c23a82608a6b226c5b74261913622545b7416d9e96198208dc11b179a046c1308ad11522292c5d48847064233dc0b68b9d1de21b2c6e68483090227bc6428b8f10ca178447a85fb0d9e37b45d9416d82360984588816d13fe32ac6e6866b085a28044938321202d05b631f811b1622098404e884f113a14d45d483ad19ee17e41c88ad1152210b4423832110d2219424184810e2637344fa89ef13ee249c49e899f202e1a1c3458ea3056a4064102835711e223344b4897500b205b2478c31710ca1ebc434846f0b4a34543da86cd17762f040db86eb09be0b243ca471382362c441308535072a2ea467b884710d22d0c335867d0cfe17b45ed8bb315a22a4452588471da61ea44528e631a2a2eec41086eb1f4514d65e68ad11522292c5d48b11085a211c1908535173a3bc435286cb1b9a27d44f7892712b63214630835314a221940fc80cb17663f942eb88f50c96193427b85ad0286228c731411b84c223c458483af023628ac732411b908e046c3894a2b8bf20ebc2f68a2a91e323c41d78ee891e3098431b8bdd1402249c4598c61104e07dc37e874311e22c0c6448b0a91e32f4c1308bdd13fe32ac6e6867111e12f765ee8eea9e0b33e45824bdd97a609845ee86a511e323c429ac5f9108e14d47e385f9108e14d48034bdd8bf210b44968847064221a429a8fb30ce237344fa8927116631841a981f701963ee2130c09d17ba280449388b304c22eac5848ba9075e209c3a1874b0e922e8c5d286e311323e1a130c26117a53bb62fa833f102909861308cf71e9a09847828fce84c32f7404e8eed1e362c445e38b9d200a3e145dd8261074e3f0a130c84715a22a445e385f9140e22dc4ff893f1402368449383211f0622645b68475084a3f4c7d883fd07f612f452d835300fe04fc0a181f904c2096c06c8d6b1f313eee2f08b8e9f0b2c445008927108e027444c8b6d084a0e9c6628a5b176607dc7df4f418ce63d027abcbc10da62eca79ec475084a3a5a78dcf4d1dd23c165ee8a011166281c45b8927013a0ebc4138631075e3c1479e84251f093bb67ab809d17ba3bb42fc863f16223f0c781c847074e3d8a776cee9140217b43448321075e36047dd4bdd97a63c0c5d58ba91fde3bdc5d58b090d1217b41d78bdd1e363bb27fec33d1ff31bcc40a4fef908e0274434847511322d927a0c13f0c993c0e423809d1e0621a423a8f41178e3f0e44c8b6c9f472054307833f067a14644e64f6b92e6194a7a0cf411e993d7e0d680c89e9706b433348f3918e23ca7a0c8471e0621a47a0809c9e8f05e405d80ec9e8318c479e4f039e0633da789c1790c2d3c0e3538bd31e062e42602c7490462209c6028ef49e071a9c04e8b050d42211c1d78f3d1dee0c843448f131a9e248c09c893d1e053cf623a8f049e370c844ef8cdf1dee3c4e2f686890c26032c6c083529e0b22645b0442b864210aa781cd8107f939965d48bcf16ed0b563d782d4885710ac7324d698b222292652c637166931c60fc83548f0f0c84782461b85aa0fea2d3c63716050b561448794813b0fc416a8eaf013a2cbc57d8b230b4e2c843388a730f0e28044ff89330c351e1e5918b210d4a31c22d3c09d05aa0fc47578b2f154a287c5918afb0c7e1e1c6528a0113fe281c499893f0c3619f433f8d69162e0c9c23f842f118223a42d383a11e060dba2d3c32708fe169c217c42f05720fea2d3cadf08fe19fc33e8aa5143e23044748f13064e0e441f0836f163602bc2d34f138cfa287c552867f118223a423f83271066))) (q (ReplayFast.packedGroup 6 0x2a64529895d0da21e743d3805b118a23044b888a70bc614bc31488d30b56405c2b58931107e25ea0decb9301f22f2c5b8843704b22efc368850d063e0e4456c8a9914a60d4449489231256337c61f8c0312fe239c4a9870106e23f6c1b787a90f4e1c5c11984771ac600dc0de88a511822fe408f80cd113e178c27c85ab0c51047e1c8811f03862eb20dec0d1037a047a6b1c437117a22fc452891b037a0c1426248bb977e1b4437b8b47063e2b6454c8b15046208143a38ee1134e26bc62d8c031216358c391837104ce14c473680fd01f222ea61dc81b168e0c7c40c8bbf105620a4404839118762f2c80f83e307c22c545b882311b2a10dc1a88929121226dc3838bb70da21d1c132872305fe3a2280cc17b08d930ee40d8819105620a4404839118762c546ca8bbf168e08c418f88590e0e108c5db83510e8e24a448489b704ce011e0238d629877206c5a38b9310522034405839107be0f8c61d8b709b2b07dc102902098770c7c1a38adb14aa2be407c901918762d746ca893106de11bc80e90238c5e2e0a6cacaf92032337c6ca4c3b863e11c4212836f187624c2810c70b176d407e4058af920322e4c40d8b4701f20c7c1a38819177e0e445e5901f124618bc6018b8306e20dbc30a8a93046211bc7a38b1507be40845b8847116b94086406841b08420b24236501f90362d1c18f882b10120e441aa835303ee10dc3858b71176e0f7c1028b14808f14b40238556a03b18543078f471c4e406e20d82c90841406606580d30c2a2e0a16ec2dd03b60a5280bc36f1fb611dc466501190060d42807c3c3078229da804c5890091401e439884d16a14016420900190e62d427fdcac3002e00544e74efd92e625ec326865109ee1dfc357858b1df93fde36b832311ed3eae3758faa9feb1b5c191897a9fe70f0c1c34ff1807a22947f24fef8dda1bbc4e14fe58b5e067c5fc4fdb86de0b8c1b84cbd8c2618540c48cbc98a33b946284fd3809a155a7e7c74b104d3f1e00b801900813f0e3b28c88925b0ebc4964fbd8f7e1ce27dcc02f006618626f3c5291bcd3ed64ef88269f670c5c3fa4c15982a0d4a15bc1d7056e0a5a7d8c1d904113e8e581862d16093e6606788a69f1b211c4a08a0107f61df44334f878c5a29d27c2c94313f13e0e36787089ef31b4c47b49cb8752272a46bc5d916051ade46b86b69ec708141334f4d9faa08145624f1f8da623d245dc8cd1176009261bc8bd12320dde012826b04ce0b5c183418f875e0e9c5b6411793e62e5a04ec09d031e2cbc5918f1f186e3fcc44d8b1b08ea211c5918afb022e21a212fc3b3157d045e44d8b1b13fe32ac65c8671164219ec58e85ed0cfa19ac42384271e96281c45b8a011b4224cc4d58475154a287c3b78bdb164a183c3ce87a90a1a2ca4452825f022e2c9c3a386d11dc21c8c12d825d0979045e3b787bf022d097e23a8aa514ca1ebc08b8b270f721eec7708bf9037612fc12f84c0822f288440c8df90dd61ce41c883770452045a7a5c67f0862214a78fc18f013a2cb444a8c369b0319ac6c04dc184623bd2633c6dd045a1c8a61bc18f14e50a2e23a828a838b1d4c633418f813a046c58a818f038a2f2461b83a711362dc263acdc10d9930de58a81c517922eb478f8bb7040a29444948c9519be226c61f89f912a62dc46e68ebb0cd63b6c33d8b830bda31d457c851508e22d1c307881b0a1a14647708fdb186e2efa63acedb175a19ec5c185ed0cd6295463a860f01be14347708bbf10321efc375881517ea1e540f88a6a9e3f2eb478f8c9513f237343358edb0cf62e0c7a4c5ed17b53c7e5d68f75162a07145e48c6103ee10b41908f0586a63b4e06585ea9cc722940dd830117f1332e4cf86cc98eb19ac2da8eda8bd71da42938d2f0e1507162168bad075e24b431b8bb7170617ac6e689f5124e22cc63081f7038917ae5d683af0c6e2e0c76d85ed0bd5063e08d809d179622540c74a5f8d12183a4cbc1c301b123ce09c84008d03032c30b45fb815204020c7c11b031e2f220e3c5ed0d12184a0c7cf4902370c8404e8847023609845408a3b15822c2444a8bab085a226c5b28475074e17ec5bb818f10d23334433900119961a044fa89ef13f2249c49e88b71f6a0ff425f819911e6071a340c84708ea28ec560818f10ce0e9c5408dcd0cea265c4f98c61174607dc7f8418f874e10b41908a0113fe281c4938cab127e22dc7da8dcd07fa12fc33a8681031e3c7a2fdc3a708ea211c2fc8a5f1e0617ea52fc5f9074e11d45608a3b108e21a46628a0113fe2e8c4938cab18c23e0c63a81f703f218fc52f4ccb885a0c841d68f4d1246325449e89f907fa37340cc86751fed077e0ef900e8bf7332c31f8ef685c3249c1a9426185c2398c1708261109e046c423809d07e217ec365889b08ce3c1444d8b01160e17b42fc8a1d154610b44238321140227fc7b18927195624fc1c883a9072637341fe83fb15ba2bf433581390512206c309860f106a032c07387eb06ae07dc168806f0b2a199a742ccab1261231e0c686c28bf7046c170809d08ea226c58042e184c210b408d8847064202742fd8f4b0d96226c463867b1b9a27bc49e8c8507fa21a467c8ccd10ce066417048c7908e1b2c5af83a71ec63a12170ca7915720c844f7893d07f60b841fe89f5124e3b4c04088c717f224544778ffb0bbe) (q (ReplayFast.packedGroup 6 0x163641d86750d5a163480b5015886e12f27f8c12f02223aa40d7888288ef0c7c1c9847701fa0dba7bec4351ef935661c984711ab13f6e20d898a9f731be44134d418346044265ac635004103de51e80130022003c07b4261801e004c00880210c6628f2032c0130022003c1308065149a350465a89d29a8300440078013109e350477ecd9513b1384e4298423098d36560318033005e019c30a8fb90bda1a6a6a0c065149a004c00780111472268c31c8a3c94f720244174a3987c21d0644d8a38816f1efc37580b70f2901961308a53005e00c40328a21088a0d9a05bc2ab0f7e093c39c4065944a019452a8261002600440078d95131e02dc3a08a40948b1ed44664741806600c43a0901514891d061cc8487104e27944db8033002600440078031046235ac5144487806600c43a187491a8102de0098011001e02dc4e9844b001e0044009894713a502de102874b07320c7c1f88a13004620ec41389df13ba27a44d48cdf190a300c3d4835506a210fc3d388c1118a23a44b2819d0e82034c0668145016e200438084f100910676243836f033a21a23a0c399040a0c7c3a5882713be337c1a8843f06aa0fc4474874114f602ac0a24a7b90760e6441389df0f52008c18f8cdf06a210fc50987a7118a237c4ee8c8513ca26dc0098011001e1e744e18ff108460d546018a53006600bc51e863713b2036405680a912f63bf41b786cf131211bc3c985ed0836196c30847418732081418f874b104e277c66f885106a103de3a08a7a816f0c7c505802312f63fd436a889f01ee033405b4d95947a18f450c87731b2928a67e089c2928f226442c48e5806600bc34488378bda185a263c6a5108a21a4326846f0272106a220c441115a251a130ca2500ca28a4263883711ca28640098011001e27344e98e8904c136561ee8d9484c300440078013206226941cc8a5508fe0c9c017802d13b228f413083dd1fb62954423893314023adc7818e1291cb004c008800f207e273241bc00f0022004c51e88370c66008241bca19005e00b400783e1026e04cc0e48110898f019452a8a29108e289423f80130022003c51e84c7134a1b2c4c487411b9a27bc6428cf900411d060098011001e19ec47285ed13b1131e529802f002600440078031205e0d944e683d3025b18f44d14065944a294c032802f002600440078031025a40cc81d89d3204a11bc43a84910932126c43d82af012a1d045108365098e0d9a3a0c00f0026004435c8989146a178453d85c10b8a28a442086a1106e10b43a0879713851d061938a131416008c788893311ee0db436786d904521d045225025912640926cccd99083540960078011002604b481e89cd1102202c812503f8c6a28d281ec8171122220281dc00f002600448108a35111a205c51e86331e662862819c12d206600440078013207240ec40b89cd204b409451a503ba06621fa81cc80b10fd20de1c88399072a293450e8817106d40ce008800f00262244810412d825a40ca6a0cd41148904b60088013001e04b481050378d761982812c033005e004c008800f0c5a4092096c49b0026004400788171122220c0d881a7147a28d40968633134504b6017802d07c204b2817ca53005e00c481750359b320d9a819c7cf0f9a0252818ca53005e00c422d8366a05f0f541b2502d908e120c7344119823212fa0b7c4c302de12f2815c40b055d40a612084930709409e2428e6d10cd3fc650980130022008c00787af0f7e219c43289a1090a3fc43a28d00a04b18544ec502385561e52472c0130022003c335867b11ca2762810ca7f1399407e4d1901d81f2008208cc1b701ea00bc0168119025e286280cc47906d937ae4238deaa02f20ec6a84fdb86de03d40994d95805a00c46ca4f7f836606b420e48bb916222ec0e74e898c5a00826cac319050d358e39b873d0f96093a62bc3e3106530ee3d486d50dae30225fdc1370266068c0e74a53946a204c709892b147926e62488891110524ae3158a3091cf23d44f748d38b82199a45dc1a5110522c60d381ce90570f6c414c0e906c51c5e3b7855a8a07140c2dc85408b5714bc2988bfa88c71184231806e823f216442b846108c6315a01bc81910362e4c415882910120e4456d8a551876143401b811f15f20f8c45d8bb70a4a06f642c88570e120624458411f806e30ec40c8bbf10362d1c5c98829072206f45b880f9063e047c8118bb70da22b6c52a8d61174217842d58b5d10b2114c7bf45ab88e23c741b7856b926e201a0decb93103630ec286881907220f7c45d8bb70a4e03465d68639170500de61d8b93006e2edc0688af9023f18bc2938b8281a3202401b8bb710561c240fb8bcb10362d1c18f834710322efc406839107c60f8458a89e316e208c421b83511246300c1b6846f08e22d742108419059e406201bcbcb0722206c40c8b931876143445d83df16e22d1c1f18af901f20c7c21b8bbf037a03441a9892318063f6c66f8953040e096456c8a530f4e358c1c8881b10322e4c61d850d1176096401b811e89f313ec2a0411f90362d1c1c88819172630ec28688bb07be2dc41f18af901f20c7c21b83531256239c08f40d1840e07fc07c86d1063e2b6454c8a5301a203342b5893513723f6c1b787a70dfa11dc46288a5114e2fe42f1852f0e4216b42d984f9130a18a22b5c0f915b2) (ReplayFast.packedGroup 6 0x42660ad8d4ea12f10ec341c68310a542568178cbea1270f3c41a4d3b903e34ea848c7511061423e2f98814a11b0f147104c418bea3102845ca0110c9422623c8c26a10f15f43305085990a300c43487ff184d420e2828540a1030afc25e507f982e1c0283ec15b083d41ee4ef89dd12e63214325877b10c941e64bb85cea0ef108c1ac507583aa12fa839c4ff0a5541c60ad8666a0df368c433506d90ae2b5a6c6c0a501461e746c6506b92f624c461350698146027c114823115460f7c3b88284a0cf17847868988a0cb17b440a4c71864631c2831c137026a02e4088473f90121cfa830c8211029417e0748612a0bb1c04401835489f3156427c855aa0b7122c82c817917fd41661de8362a0af109c598505588a20cd420c505396622d747008b5683bb0e2c0ee8388a0a30cd41b0904f889a113c037504d86820d0c4ea504b90121e52824c2ab08320bec3ca5047901a106c2108189059201ba822c3d907b6012a821c95f14093e7e2f38f9ea0830cd4414503588a62162791c6530c96065c0b58f22a05726ac49390110e01407e3ad901d84861ce27f8c53b0e793f6e5558017002a00644ea46c991320c643fc46c58d921b1442946c993f222dc36442db90ce33340c982db17f13f2650b8a9d11913f1e41087390e6e14ec12580449ec3019419488a6938f016c4e387aa9dfb1bec80848d38bda234c6a749a3953e005c00c801513453ace18f839306d93ac6409880b070e0e2c0d7810a8a07156c28185569d3f047c1b6836f046203e4578411f971637045a6400f801e047a628c00f18a1118e00784629c53003c7e34cb1801e32c20dec00f037932f60078cbc9c4f003c7e44d03801e340a045c00f0115022600780888083003c020408d801e0232021c00f00850116007804494d7003c5354d95801e389a6a6c00f1a99117e007845e996b003c74f4c2b801e30aa616c00f185901be007806e94ab06240be841c94a716542bf4a4d859240aa520c00f1d6128f636c88f6946b0b1c1574a3182fe1392516c183039928660be815e8d6b0e6418f8e29104d0b961b1836707b20882101c6b508fa21aa016c6d1005a07ec7c48bf904ca0afc45241fb845e0b94391402d840607ec6044023801e010c020831d063e0c844ea898b103e017a009c1ff06460d52008c3cd1cb1003e820800f002600444ec80130022003c53f8a35005a008c52645df9ec23182016c0130022003c53f85df1499008e0118a3d0c6628641e7802c94531bac3ea9022944b2134356869c9443222c4404a1d8352042a4e8c1a902bd270e3ad8cfa886710cc10383588d671acc68a40638f6237c2017c52d1c4500b6031802f005a2fea4c4c84511cb1ab443445df80463cdc44b8d94890f19842e48792832706440c9886885af221c3f0888283bb0bdc12841d59956254a08cc32512f503de41e88528153224c24b888080cf0b8c033409583ba07541a8406785ae12f2032c32b0bbe25ea019c0a9181100c611483728047003c0088013004628845128033064e262c01889d301ee0192018ca53005e00c4228836680cb004c008800f109e3bf451e800f0026004447280231442294c017803100ca27d44598487149a26241b2406580661ffc0118a2114a600bc01890348067008c5108065145a28945298063006600bc009801100ce003c018811908de11c423c898b14aa0d9c211845113a6365434f80f71386214c04a883d145229024e1c0231442003c0098011144a0194516811908e2262c529802f00620d9c2288d95146228f41b288e513ea22cc2438a4d13130f6c31c89a2812b108c52980130022003c429879d107e270c4c487c113a21aec35c809520620aac32e879693a3221c404880b0f2a103c331492b907a274208cc11911cb008c5108a5307223aca08cc023144201945168a53005e004c008800f00620464499893712aa27a42438a4d06ca0d9c1ed8423134612fc0e18a3c890f294c0178031004628841b280130022003c4138487143a0f5c65a89a2823328940098011001e0dbc08c8955116623944e680231442294c01780130022003c0188365125628641eb898f104e121e3a58487148124ae51280130022003c80e48e5944a0dbc0118a2114a600bc0098011001e00c41b283db203d22ee33a883f10a5098644a8ce6823328941b78023144201945168a53005e00c41b384230231008e0328a2d144a22ec52a84790046239450388b704c123965128a3500ca28b445d8a55147a004c008800f19a220ec42288e513a5008e51a8a3d117629540328a2d144a11e418f8393002600440078933004628044e98cd1108a23964c488e512550986512826114320c7c0328a2d0726018c017802d06de03d47ed812e9f0310cc7c042bb88660d4415d84bc9fb706dc0e781a503423f6a45dc00f0026004482089d9146a28f445d8631139922ee1308a1900ca018c017802d001e205c6ca888911763fc2820ca350c5628f281fc67b1b993f6e0328a2d144a0e4c52980130022003c25f8d5908463f6a81ec75b0e7140ee41f8d5094270aac2104a0b8b5e1c82011c83b086e284c5058023126224cc6558cdf12aa280480b8351202a12fc4348867199a0b042c8817105b6064c607503385f612ca818c2ab09461082817c43708f20c7c1c98a01140e40964938933116e0d441b6825b2029))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c589405d80ba4112823c05d208d414602e9050801f0174007446380ba118a714c05d1c5132c602e8cb0837b01740de4cbd80ba32f2681c05d1a05005e02e8016802b017400a401980ba00626cac05d1b2938ae02e8e2a9a9b01746a6445f80ba117a65ac05d196930ae02e8c2a809701740254c3d80ba30f2037c05d00dd286600d81e5083e06ac50c513986a20d5438081730b1e231289bc20705860d4289ac7590f9244ce29e8698a263017456380150032005c0228698a25f0174345868700dd44b640985ef0be20d941068040a2570f04894c0e918a1449e16782249227017400c89129b37017435c86bb1b35364e35086a31b26220a892c88121120e3a891cb3b04622e92890c80917c9413e02e904e98a30174414836518a20b3c851c18908d53a0602e80191d0139ce02e882107161cf48518738928b05f4861490b836639ca25cc39504621d1c36882050e02269c4d78c5b1806242c64a8dc90e4a0db41b881fb04ca0d441aa85b103360af425c8173119a251288fc80d10221cf475382f9049d3d863ff8f60a23b21ac88dcda31b9144663438666a22f11e44355115a22a2f2c41f8ba0a22b20ec4228b9ea2271e643c982f5055d444608681b4a21f18e4571510d80ba005c00a80191315441e3c991070f2d21e640488790f25442e4048880a2131f043c987971102441e379910585e60aba881c05d0d1a118c42c5101830e0d8a87fc05d1b3a06f2743c8191d0d39661ef889b1cb13d7e408880f03623d7a87ec5bf0a0215fa87dc01f0af20ac287cc8190ebe1ce287bc01d021543d63ee8886a18706a486150f383ee0b42878c7530e7143be1528794a13f1ec459448ff8ee6427a47cc8ff11f143b63e6887ea1d706bc06450e993fe14da873c47f064e0dd2872c1030111438e04e8b18a1c30b1418d50df8166051286ec23f0505436e4bd89ff10d943661678418a1af316441650d58f3a2c92869c79d1651434658c8327162d433e2cb8580a19b2d4c1028afe9c33386457e50cb87260e9c57e50c9835e12aa863c6690cc205f40ae50c580d21a7a861c0c102b943061ce84710a2942fe02e80151c5142f61e38b770cea2e5285dc5470a92167a85cc4690cd219840be859d0d3d42de2868e04a16b09041c350b3830a11b2858c3cd084207ac12850af85e61e52856c4a721571f6444050a980ba005c00c801513a5429e2a090a58aae15642cc852aa14706bc61e50a1809a0a1a84fc04d0509422617c8ac6a0db18e457050698c722ba2563c05d158d40a63ce87c11719299e3a38a66a03f0d1c80f411b868e046a39fc39d21111cee02e817900dd1a6639f873a8d2b1a5403586989ec3200c7b0501f84b202723c2c8470f0933164238cc48b5700f42d5442f908210ba365c8410d95046e430811a9ebb210c7ae4f8980763e227cbca431f2d3be61f88ef89c63211c718482d908e20b27c0c3a71f013d2e4208f4a9e8321347a050098b923b326bac6d91ae93fce3e5901e9fcb00f47f24ed58dde3b5275bc8471d6d38ce4238e32955f1bcc5574fef878a40a27f3c4ef201100de40b803683bf0ae40ef4fd985e23f9a526c1f1149928d60f28a349ed31bac7f74e7f8aae16e42ad4e2780ba005c00a80191341374e02e8017002a00644eb4d339a6633aa50ec0c1143933ae02e80150032005c5354c6f81be0322569c05d19d52b1e00b8e269587206c1e78e0690bb112c42e49f188fe3bd202ec05d158e2b0c6e98ad318de27c26fbc4371b7f0e4c6df4ddb868220526d6c32501b136363b18c6c9aa720ec66847198e32306a695c6a91a2931e607483d706c9317623c8eb295b707b41274ab391363da2041c81711223cca02ecddb00ba020c559906c8107376c041888f15b52b5e0f28220959703a41b34ab787ae03a473e4ab38106363456d42d9897e131416c830495571f044498aa38922220254fc31f06e102960658836814720743e38d2a814323343dd8e9b05c63722041c0831bb5027e4918350810f0c7c73f4085803a03b2041c083156e31e404f8ab319ce225c6a9408381062b2c6a9808304c22b2a041c09f1566020c56b88971fb1020e052809f15662b0c0428083010e19ec44d80a107220f541e483df07c206545558aa3153e0c7c10290690e8e36b462e8dc8814320ec05180a109ce13a423784231577370c43340a5813e2acc05280a30f5e226c3fa409f813e376c40d8ac3157618cc3158a9f156e0f3c6fb8c789c1f0afc16184c49be7206c6894dc98da21c8a6d8c3331fe5354e56b87571be52b3e0f1822094070ed47e749b590420f0c6fb409f9556027c551839b159e26ec56589b515a63f3c4ee8c851c1d26ee1cd84790da21d1c1188723137626dc49b8a031aa640624dac9b5014a028c6d84acf936a372444a8dda936b2aac04f8aa308f212dc43080a501462b5c41d879d159e26d43f987f50ede22724dac7af0f7e219c5658a010da21d1c11889b4813f0294051809f0f5e374c56987710fe53766143828503c6089267ec6a519f9027e561809f1bb1383e5558479213e2b0a04fcaab08f2017404f886710762b5c553c89510ad027e3b88aab08f22804707809f191a2a9a04fc9331576028c04f8393063e3acc6138229153e0f8c1424e0f9586206455d8c791c1d427e43586a71575374e6e98abaa13b10dc84dc31f06a5) (q (ReplayFast.packedGroup 6 0x2e2a304c5f10bde00841d583b5163e2c14106860897d71f3400b42a98552005a446c88d1961286614481f48c13204c5f545c79a9a2d842e38b890bda2e1404f8b4d109a17c42f780211026175c40786091b2a182c5c38a9b163e0eac2128a191726308c16482cf03ea2fa4190892d104e2c144ef823f1e1128664268475193e28645004a9b9026084423083668c1335345b085c7171217b45c2809f169a21342f885ef0042204c2eb8c1910be2e4c2118475170e327c5008a07124e22cc45b8a03160a182450c8b1f15362fae1c883b706ca03a45744a9b970e11d414584bf15d206dc55b4a199166249c19083ab1aae3ee447b460983ee08346ab8b1e8b8f027c5a685f10bde0084304820f042608546ca85c693a31f744404609901e2faa2e3cc190139027e2f68b85157229e4519880f013e277c4ee8cab12e632142e38b8913a22e4c422860908462864237840710ce3334434914b0f5e1ac45c888530b2219e43ca8b8d0f4a1edc6074a19813e277c4b989dd190a171c5c489d11726182421185ed170a21144f289b7195617c42f78021157228cc409880f1432058c22a817b1722108442982ad03ca16445c687091f7e1e943a187671716229458287b11ad635d40318865045e3f9250cc09f13be25cc4ee8c850b8e2e244e88b930c12108c2f68b85108a32ac2f885ef004228648a58e471721286640781e50542340a304c5ed170a2e4c422860908de3c0c43446098bda2e142f885ef0042204c20c81e50c122e445c388130bae19c426349d18b8e2e2404f89df12e617c42f780210bda2e14409880b0bae274460e915700de286420c841b054e0ab409c817d02962e3460c801710922e443e688870d422a6c3264a198b8e2e244e888130bda17c42f78021183a455c037809f13be337c4ee846f0942129424884a3166e005c5b087cd1bce07dc10a8a19163e30646df84371721379e60185f10bde00842f68b851026202c2eb880f1bce0ab40f58b8d10923b7458f831f11ea1b648788b8a9dbb204c07583669bcf107c0fa81790452456260ec5c71712274404f89dd1806277c66f85f10bde0084409880f0846413c58f8de708de12842038491166e2d846df8c1d1d65379e21185c71712274404f89e5136e277c65585f10bde17b45c288131016203c6f38455172220fc723ca9b10a5379e010806f22a6084c1648b8d0e123efc0fa84210e862e2c1148edd0db2391c39149d18be217bc01085ed1026202c407806b00da379c6818b8b03ee078c0f28215228e455458f84230d6a2cdc250838f13a210828acc3671d662c7a8abc0690542455620c841f094a057a8a9c2ad0f2a2abc3eb857ea2a31124223806e8c13203c38685290c12453e42f914d88aa38ae229806e9af7158460745c79c562e4c2f68b85108a171c04f89dd190a27944db89df1956204c407914b17220284211841908de219c3d78d7a8143211455c8a7914661e744298b8d0f521e9c33c879511821ebc3df886710ca2e2c0cf86af0e8a02828a5cb930bda2e1442285f10bde0084409880f1a9a2d845c38ef7197e327c4328b3708de1ebc20c84211d9e11545c6815f0f6206a42568b8a9c5738ac5c89041911630647f9c8591e47114c6ca4e2b8b8e40a46bdc80f0f3a1e545c645c78be217bc01082ad171a171c3ce8b908b8f171c5c985f10bde00841508d95183134761b08db706cd171e2f885ef00420ab45c686d30bda2e1442482a1013e277464289df12e60fc455c8a790bae218447a85c70f6a1edc68e8b911b2a2e1c77b8d11193e2c7c192877b1e4534762f885ef00420ab43ce8b8c8b8f21842f885ef00420ab45c685ed170a21247818864813f347441285f10bde00842f68b851026202c2eb880f20821d0c8a38b8b1af62cdc5f487390e7a38ac2e3914b17123f3c5828ff30f8e1efc00b8b93171a160c42286d3013e07d4150914d0836052c03785230baa156c0268a76a29b1e745c884551b2a215c03790bb0fca148c2ad409f83ee07941068419163e108c18f88f5013d452e8209149a28e07145c54be9a28e2e2c3a185f10bde008440781e3047e2c143a58be89c5711bc6bd8b372082451c5c587430be217bc01085ed170a204c405880f0e721cf43d78c3d091e12940d58b61172621144338a01124e38ac0fa82ad05422e348a48be997d22e228a4c5d70da623dc18f879d163e2e446ca8d109c5707dc0f2841f084636fc58f820d042a2c143a58b889af741048a38b8b0e8617c42f780211016203c1258d7b0e7238ac82087430be217bc0109147171635ec407824b10161ce42e388250bda204c256914903ca1064210817b13a14526409880f1dae42fc0838a76a28f1d0c2f885ef0042203c3a48745160a2e241078be8a083209c68ecd1d166e0e648208b1e9a3b0e442f885ef0042204c4058d1d163e0ebc1d58b0516c208f424583869a3b0e442f885ef0042204c4058d1d07160e1c758848b01d22d8489683b5160934761c881e3047a347458283b516c141061c8839f074a2d84574844520811ef64338ccd0f794206161908084570e6c194822b203145160af806f0356114c1508418a2870e441b28efea2831f0c3e28014a27f44fc37886f3131d44fe3c9879905ea1f0c7404c818c7e2a2c640513d81be184a89dd13b16161d245d7513b8e8a1d2c5865045976a) (ReplayFast.packedGroup 6 0x217c049850d0e8646e43ac8bd4a37b0f4c4144d8ba382234c204918f02a610542f687430cc215b42bd87590ee6362a686cca72376472478091bd176a2f0c6868bbca37b329c41389df13ba26a46428701238646f26c5c06f0a1a2f5642f834108de184c5ea848b062e208c6c582d097ab46ec65391c923963c045398bd5104e277c45989a90e0200a41028a6115422c040b88b12a39703a453b51c99782471e5d991c58f3a2f1a686c7011a1a018a809d0131781470e5d887b1175d463e46981530bda024400f918f0ada153c3b984a100de12440e786131b6e418c7a3821120a147063b78bd2a37f2e443188baaa37b469443351bb9d762f2a8c7c6b90f9a463a8dcc31b236f22743fa4381902a07d41c088228b8f0f642e351b587b20d828d9cbb5152a2b545de8b13168a2cb425cc31f097146c65e58b910d4e2eaa8ced19d171146be5d286a7171546b63778c48a35709540fa51a990861e12653cca717621b645d751a783ea09541c08814a34b20ec41e8bc4a3472e3c3538ba8a3432f545d9519f847a07d28cec6a71745466e33d8ba2a33320ec4345195a32a465c573863316ed465e315862f15d946565c3906916e5464e332840910bd464618f864099df2074677518f8cc217b429585990a8a172a8c6c06f0aea1e4a8c5c1af035210828c4c1a901820442641c7451b92320c41350878be6421a3d9c22f0f661c8a8a4c0172291461e18c875b050946162f688d3190e199a8c1c7c30f8a42fa8c0c06f057e23e286ec20d21b945fe1518798a2fb18c459b517b8fa2221a8bcc81106c945de10d87550e1145d610b8368a2e71b8c3aa87389e8704fc7a151719dbe2d128b7c88b112d45b66568b8ca2d704141f75169835a0cec210890b05920ac28b3c043071d459646088e9028928863e78a20a2c7070c21b82d8a2c309041c7515f894e12a400c515d8c2a2a4c076515b8cd6183a5f8c7610a762fc250cca1907f545665c091579c8a2de2899c30d04f91f6e3ed9132a2ab041c1c2503d8f8e40f28a9d0890e79452e245841aa11b39cc8465149802a00644e45147892a2b4c19983bd092642fc1c550398f921f2c85f502985fe1fd280ac8fb11893ee63ce8bae9e331f1c44988849e1315f48894edd8032005400b80209d6332e41fe866b1e31182621385150c12254a1dfc333077e42d2738c739049a34ca723c21506c937ee250888699db33b436641ed83da079c1404de78f2e1e4c0f982ae948b1edc5224d69893622026a3ce1511021f3485f48f981ca0d8a38dc24510420e2a22cc62d17110b6e3f582d0857f116422b806e84b7096c33142bb8bda353c12dc66102a615d40374239886e019c25e83510576096c11c88f9041100ce41d84790e361b6c0194171886e20ec4aa89f51402405425f8d51057e0b6c0b88d689a070f3c1e6804a993f114c7384c1d8eea0f3441a4beb97d62b941cf8ae097d70edc1d28b3297d3212c4248b4e97cf3ac411e8042935b1dbc45c489790b2215c3488462806710dc1c9831f10ce28044ff8a07124e24cc65588b706da0dbc6a882bb06a602540ba859100650ace16482b28f0b1ec46fd8d6a8c1332ac64045c7841a0d821bdc8971961028610a870c813f17b45c2809f169a171c5c889ad17262fa4050860917ce0dec5b08b3708de30743c28beb163d02865f489e9116e277464289e5136e277c65589ad1726171c5c8809f169a17c42f780210bda2e1455c8a791466204c4078de716c2351c0f581e3193e11fc59b823d160a407c58f83bd06c23b9421184570142340c5c44c9f8bda2e1404f8b4d135a2e4c5f489dd190a213464f4de7909a109c23a8cb9097e12f433b86792102229416d4d4797d227746018c8513be26b45c985ed170a027c5a6884d157229e4409880b0bae203c6a387af183a2cdc193847f033a0db4736897b0e362e2c3de87390da61d3c5c44c1d97d2277464289ad172617b45c2809f169a2134409880b183a11bc64f478593be32ac21683210f0a37326a3cb9310ce14dc2378b37183b0e1c6a383bd160a407c58f4be98b8e2e4460e882710161d0c8a38b8b101e2fa439c87bf171a4524656c79d171130761bd846f135a2e4c2f68b85013e2d344268c1d13de321464fcc9f170d30761bd846f135a2e4c2e38b91013e2d342f68b85183a2c7c3658b86983b2f9c59b85f10722171c5c885ed170a027c4098beb1d6220a42118c81170d2fae5f38b37072217c42f780211026078c11e8365160a03a41dc8ae886f72f9c59b83910be217bc010881310160e1c1c4823d160a0ebc1dc8b1f15d203a41bd49ad995a27d445989ad104e307444985f10bde0084409880b07222f9c59b84971a760e1c1c48881048e06c45f54be7872217c42f7802110260e641d283a3163e2ba458280e917cd32b66f38391183a171c5c8809f169a17c42f780210bda2e14409880b101e2e1c3388c811b9a108c58f8cad10520d8424b820d1dc5379e60e85c7172217b45c2809f169a21342f885ef0042202c2eb880f112626b45c38671190237342118b1f195a126424b849b166e005c19388270f9a277c81c897312f61a842e0864b0f261dfc5c64cad9126220c44085c90f9e40a400b8b89034e085427287e30e1130765b086090b8e2e4404f8b4d084e17b45c28b87190232b44d6c80b101e1d0c8a38be9135a))) (q (ReplayFast.packedGroup 6 0x5f40d5815c844f42542939217212a1c0c857921d044e47940d990710ed2146c11c51e5a42e48fc84a5199a09e0d9a84ad19923ca47dc90e9251212a41c41138519011a1b0a8ccd1e523ee4874928909520e2485c113887d0d722fd49295095a4a21a848f285ed243a0fc490b822708de143417d848d09460bcc24e90af1452495492b881102b615d420f913d209e184c070806f08a61dbc3a18773236646645e48b2b16222db45a1883b212946665f589dd190a46645c9863515f149468f291f7243a485c11390871882022c046876f24a2244a925c39f104d479690e9217044e11a48f28e892496495492b85c900321dbc11c52578f261e5c40784150ccd495617d8bf50115492e3308665101e10543cc521da43a149c90b921d0e0642bc113924b20121da40d98015003208e2925d217243a48fe38190af044e421c3b4922f047217d47488014a45f06ac04485f50cc5487691f8227242e492c8fb85ed249a48bc00a921d11a548be1139217249648bc1139217249647dc91f85ed1802006400a9253a4a21dbc4e652518032493e00a8a7ea49b17b490e8662a47f089c90b924b23ee17b404982fb24922fd42ba808b0c2647fc6a786c301c617b489e82ed05e6126443a8857247e088c3ba8a76a49711a48f2924914de481c33090090b9241cc036910694df11a453780190cce14ac407806d2225492617d8ef3220d491e620922d0cc141c600a85c11d1317d48384239939a3a244ec4095812a08e26dcc3391b71414e5aa905315fd47c65ae8b47064e47c290bc765242d047e59b811f1609491615f8366a4873c04413524196b22cac19083fca47f038c070846705a201ba91ec78715ed48ee190842507f948e65c19237972618b45e44379825e0de409b5235813a2d72919cb6b00c62da2918c0930955485e11391c10bda485c8c2815b245a19849188491245d48c68e085ed242e089c8c2815b245a1984204885f23ee48cc91884b30a32022a918c4a3241248c2919c4a1245d48c600c9204a45f1464520522d990e13f4046522b86660d92866d0cd1631427e84f8b26a4532d1c1cc8b2ea44f0ef44fe522591363cda911c61323fe46128f7d1ef105948867dc8bb8a43f17b4047921da3fe184a90dcbc30f622ef290cc3d706c5485e8e09185035647fc2da52158fd61dcc449822308ce0b42909c22305a1484640d833b1029483e02081dc97c33b9c4e94bd797ae2d0c1c98b6c97af2f5c5f0520da34a46ec4348a011166209c8e4520b866634da904c6b90cc2481e2f985f50119481677390a8a4071e744ca4a6f80320054537852aa403024c361484b9096211c4218b5690972d744258bc4a3ff02ec8ec51fda3962eca8f5c943100d479e7648b5b10962f0a8f0d1bb013a477c58c50f3813a3aee5a5910f16a1331e5c0862d17212f565ad8b2d16de27cc589445988b22de2382c06b00da11aa113cbd5044e47dc00b91e10e0a47ac66347058dd21c148f34cc7a3c22f5411391f7002e128c8c2840910be17b464386610d42054c1a083f1093a0bb4179846f0a1a331c8d690f30e861dc475d51fb96ce10dc5924ebba34a46cc75d886923d228044d5918ea1e7148c0378d0d84220b42663d1e1044e4614204885f0bda2f5464386610d42054c8fb8017093a128c24682ed05e611bc3a187592392331c82f87430a1a148c3b9806f21e63432663d1a52376331c5f551e197aa089c8fb91e1002d47de0d981ab1a9d47be7b8825ea38b47145e051e1a3c247ae37990aea3c3023c11385ed003647848c242278eca089a8f3c34105ee464e15381f498b7128c2528016844f479c5ea801f0a1a14ac234806d0a8a316c3ac876f0366005c24e84a3091a0a9c5698341232634448f581f50ee6089a8f6cb8f0c5e2bd25f5cbeb104d47ae407885f0812199a8c9c7730e8611bc55791c9234a1a841a091ed03ee07d44078667081246ec4348a011166472c413839106c1316e557834108de464c332866102b21054407880b002e2b4c17d848d094607d476a81f70ede316a8f4cb0b175e2ec459e80631b46380262dd1a50e861dcc62d51a5a34a47ba62dd1c9194e47ac38089a7187e321462d89e523ee21a48fc91e90c3a2df46ba8b7aa3f32c145018b60a3ef2c545018b70a3cf1d948f351f5813a472c5ac51f39d5e211c5ad50af85f642ba8f8cb1517922cbc1d78b15177e2f243208b46a3cf2f542a5801f0a5611a48f2806b0036057433291e70d8547be2668bcaa3db329c350874323d61c044d38c3f190a27944348b1516e2280c5e451eb96f22e248f4c62d2391479e00d815d0cca005c17682fb10ea1fd28f2c1b3035619928f1c4a9094e005a8f0d1d90c25477e08d8b5b23bb2d4c8edc79d16ad47660bc815ca3af02745ad4bd5a3822f54048801b11a605740bc85b49a2f0c8468b51d5902a07d440f825481e304cc09a817f01e1448e8918b08a3a70afc8e8c3bd06c1473e5a685d9169547365e58bc30f0a2ef28d3cfc51755466e8cd8b7897ab024c1a091c111a617b420a8bd50dd21c143b3874f234d2f563b78bd4a31f329c6c5c7010f3a2ca41028b0e97ab1dcc8e088d30812217c6c585c1155e1d0c8c791bb099a16ec2e486a1082a17b41a0846f17aa122c2658869140222cc8e48a771052472e77f8826899b20ec4218bc28997133426587f497ab) (q (ReplayFast.packedGroup 6 0x42e4291926b23c20afc1de926d0c1a0d8a939cb5b177a2f0c5a287b10a6d450e330926d08d1414e49f8cdf1c3249947194beb818a14343a190b90eb21dcc8298c052376208c8e48beb23c2417c074866b2286204493a5053a172148c3b980c524d64784939926c97d7212c7718beb13ca27744db8c851806414c2578ebf235e047c67c8063174d49ce8958a76a4e32d6c23a8b6ea4d3417c53b522396ae11d45b540c5818a17b46a18c1924d23d62510c205165903160628c1903e71a246a140c58a9628843b98061018a224c0f983eb0f9e47f618887f487d71ae435d925083e7224c3b9854f21720b5c4428523101a1f3c3e687e324da321c345860d0cd246240f98e3f0342139c09783ea9c7f00540ae41f3857e46f471f84e4818b1d643a192730d761ae48fe81f3018947f6602850d101a47f49389222a3fb49a460240c5980a479c28680c5244619ac70f881513ea26ac4599275231e47f293aca8f066e4082939cc050a1a1d0c85c82d7101a49b4938c66b0c1a450a602cb5b178e2c4c5a28b6f074611c46025143a3ce329c70f89f5135622cc8d0879d0e022f0458781f722863f3a936c661249a02446434a2180c21d6440f82d70d761ae40f9926d144249be6cd87eb802e493a0f9c6f503e6005c0f787cf11021fac17e526d903e2054935d259067a0cfc0458089240903166a1852b08d240dc333806b018949a6934879d08b22eca934d21d17813cde2388b669c3f3cdc429879d1c3d49561ea8362880b494c20240618ede0182929c33524d5492617982ed05a112d627f84fd0be61e648578bf5082a19a40d984b4a47f2cf41cc8b2480c32f4c28c80609fd30a943cc40618ee601821d2c4b3070306cc92942279fd22e22030d2490a4e089c9248689070244bc030846f0a1a1d0c3ac923f091a123c2458447062e0e9419a91e9a37a29da1d2c3f1236647a415283a5242547a68e491bb239647a44ef89a9231d48fe113859d0eb2152c2a78381249244bc344860d0d1617b4030889d1b96495491f8823096606bc0ac81b324a6498440a926924d70d04111526190221bcc9305269854a20543ca87e3080948fe24f923ea4cf42fc8c1857b0f2d49568978335209e0d8c8cc82c7083e056480784b28703089c924806109221a2c25281cf094244bc306859d0a9e495416782c70ee60e0419a8363083e0fb48c4812ea4ab466492a4e838d721f5c7415255892212841c0c77307ce0e028ccc3352331492611387651a85485e20a8668a06b40d461544058822101416851f198362d328f6c82323a521f632b887d0f25479600a89a30c5e2762839c5f320e5474e40a86c106720222842c81f1b1141ce00e857d23c940261ed91949d1f0d9c1b083c101dd37060c3818906cd21d65a680f915c501863b2806090e30ccc8e944cf8c7618b457444cba3da2dfa096c3c124550186113887100c206cc32b9249025a2fd425ac5c9003104b6438822700c2195c92481b3099644bc306868b0cb219542a7854b03660e943b7812d0d8612d452092590192041453b412d836621d443e86b91f6604b425544cb8b3a350c83990090031018643882270a8a153c2a592170c1a14646e08060874b0a8c00b86f31d1d018689786890bda11bc3a1876f0eb21dcc030882309961f1425a81af034a06ac09786690f16499c04e91f123ea2d345a88b3115c62d644ee86a7074a4212265c38d225e3ecc26584cf070304dc53b406180c21f143e18381092a443400b809d244f0ccc9134381a4aa0694934837905460cf43798381042202745a88ae30c7a2d62030ce83085249a492a84931f66132c88684c900c20272934c1af0356022419f80c8a4cf2a3c3608088a4cb10b42138b1aa4c303240444dc1844e21c42a5854f0b3a1514335850d0f822fd4295868b0c1a1a248978e831b82496e4498fb29b831f04614812d1b8212ac8649260a0b33c047528b6c9b831dcc3ac87c108de1d0c17982ed215e1fd436788110de6022c90a8a0d072237044fa8c0520b21ffc4208b3116aa2d643208afe980b2d6c5a28bbd178e3014589505990a6108c1b381f71e6e1c0461f89e5104e2d6465c8b6c9e6f2d4c65c8b669b8324cc459882716b22c445dd8dc1168504b625484a723c6073c00a8ffb12260de40964871844e4704306868910e241640d9925b0d86024c25884b507923cdc26485190eea49641b191e0a4c70afc1b1525ba0b206cc4388227238244bc30686c3012616ec2e48a77096212d42a78fb3099e0de292ac4b1113a372e17d8dcaa0b31dbc8e085190a9e21c411385ed0d12496c306877324c6478482c9253096941662ce82bf24aa496482c5263896206bc930c1a524bf04bc53b525b844e47042a58871225e1a242a7876f05f6023c92d838d1f66132c267925da0c629da92dc2ed05f6124c8db4871844e470434488710a961ae443e88750366372c928d0a91dcf006400b80151dcd21c68e085ed24a6089c897860d0d16153c2a5887124aa1dbc92840c5818a057292cc33d067e0232928d25124af224c3e68fb2a4a349442555255a4a6321c00a91e4a4a702440d58c870cd149462548497247f073c1bc8a7690e3089c8e0854b0d1617b4049808f05f60bb4643866902ba21c43ac80c490e321c43fa521788d2485a90ecb7d0c5a2e3290bcd430be600748f2c669212b) (ReplayFast.packedGroup 6 0x14ac234806d0cc205b436240ed9c520314030850d0e8604dc07683ef0b3a350c306912f0ee60c5c3ac9053057e28b453787e109ca34f427081a124c20ef48f64a6fa0a60afc2148089067247a2516c59d057e1d646a1912f062e1dcc062806114de1f8427284e107a628b2537c59d057e350c897860d085229bc2bd8d0d0f2a20448f44d0d857e0a7c16380152292389c886924506d221c44e6898f063a0e4475e89d494df3bcc3cb8dd7146a49121f7c0ed026e0314286874314de05b42ba84690ee61d641f787e30f1e414c30980eb01c60afc0378d0d01110fbe0628a6f02da1d642ba877308d204dc28687430c26414c07580e307dd414e04e8b5916a62bfc8668b1916aa0ebc8ef4a6f8ee629ba6dbc42d080129be09b80c500c21d0c6db87af0f8a45043e190892306005c8a4898f139a29bc8f9924d0d4224bc1c883a3070a3f6a6dbc0c5026e47746db4ebd88fe1902741c6f305521e526dbc52b08d201b433086c58f261e5c3799201055d03b609b80c50a1a1d0c076859d1a86183489787730a961d64362808f1b6e1ebc741865b0f161e3c8f091d306fa203404480c913fa042408183ec86fb0cdc10881f506ca0df412a4e839c3202240ab86690d4206c490a833901913866379917e9b6f1b1444e870508521fd404482c505960b343ca881124c20d9c07a8109013a301470c8b588d8b22746db87c522821f0c00b89c913a6275c4c7898b139a273c74191f3084e0ed423a86c49b6f10a43fa82c505960c2c16687950f2e20442bd836722cd03b63b980ec9b1f15143094beb82da15d404787051a9e06c40648beb23711c160a6815707df2fac0374253871e0e1c8b5804081db04dc06287590a9e1d0c1f782530e0a1ebc0b684690f16184c6db80ed0d4247b490a40ed8cc605e405d90c3034204d441191d301d91c1612980c50eb2152c09b87050a4647d43094705811e14ac03691b884a70fbc062875904a61ebc3e291410f86005c7408e271226374c7ed8995076a08c46414253818a1d6409b83ef180a153c03087430e0a148c309924d0a8a1a842bd8ebd22861bcc3c890d10e26094c037830b05f91c166028eaf0a5611a403586610cce15143c986a10272363c86186cf0de61c1491c83e71dc612bc0998a0113fe416447b9053239d0fbe09b80c50eb201841f785230c2647d43d7920ca42b02745ac8b5b16ba3c04757892ea41b1d0c934809d16b22d345ad8b5116ba3c0475786a7125d35ce5b88b6116ca47cc6b951f58a1a1d0c89586a11d7a478604e8b5916a62bfc8668b551e02477e4138c17982e3b828eec6130a8a15ec361924c9d071f148a091491d0244344898e831ba5450e3ca8ebd0552450c14f91678e2642a28a1c06f055e03840454ebd81d6038c03784291392275c4c7898b139a3a0e8f9869c8a8b1984506866687df14ac234806b00da198433381ad1d7a363c861801b2282444c3cb88091fb20e3a09bc0c50f820fbc6a1912f0a96496c06283ef0a8a152c74180610eb21f046a1912f08521dcc3068137180a450c35d8a150cae20443cb8ef3058e0b241b38712a28703142a2854b1d0601843e08d43225e10a43b9860d05ae2214404880d1c061e5432d829f058e0b241b38713011203240818a768e270054740910d122606544ca9265125904de3e0881f0e260b5c35d86571de604da1f7c0c50f820184600854b07de224c44288811f661fd435d880906221e5400b82ae9c333b8c77f91cb13be27744d48cdf180638645a98aff219a3b845aa4e199c320dbc2388b671602294458d43ef8ee6152c06287c107de20243c987950aea11a4309912b10de1fd417490e0a257198c926873b01762fae214808887df0fbc3b98061018a1d643e088812256204418e8e030f2a11a40f88613017a26844eb898f131627344ea839f17d544ae03080c505ae1aec3b9875907de153c40a86f321a222c489583e724b944ae93487058a5611a403687050cce08848ff8366a1a301ac295861301ce03ac07090591dc626844eb898f131627344ea8beb88e219021f7c0c50ee61f0440f80a907de1c4e199833d067e1c4c4d289d3131e26544c58427125a27321f7c061018a207c16b86bb0f82220405487731802205437983ef17d6148c309806f23fe199c86887912429434682f80e31d56459a5f5c46914de1e5c33382f121860e3a1f7c06b0a56184c07380eb01c20fbc5f54ee39b8a4342062c0c51c5317b45e94c51971a2e9c9118cf897d70e241c38041048e42fa062c0c503e6450c0f98bd3230a071c506c1ad23fd04de00a8e29158e0e3a062c1370d42031442580610e86153c2a587590ee644ac77191dd0a4646ec8e48beb23ea209c82f80e9072231445068133066e01028eec6a11dc6212c6a1852b08d246ec035866723922fac75e90c3104e02ec1c88132a2571a84939852323764774906926b23c244ac82f51dda392477c8ee520da4d647845068a411d560e140f183650c1a03ac75e9184a3bb212c1c8920d104e277464288652386427c1de91dd244549ce6a1852b08d2199c035806d1d7a430c0d6801b0d86024c2e4825123720e141de91e09dc746ec42591c917d63b8c41351dd8f6235063ce8bbc97d72774642927310d23b7c23f91dc826f03145f587730a9e42e493a926d0c1a478453b83d3026e28346a08132a4eb)))) (q (q (ReplayFast.packedGroup 6 0x4ac480d8343255e0faa958c341054210821f5c08b07d62902957c703068240826a1c40d00c2031432b8d4310221e64152912f17a5350e2ce8659208e19542108703054a44bc6a152ada33a4aae3ce8ba69b63206c6d852a5866a2052950cb3b0cf62cd294ad295174d0c268a8830900dd10363b7840ca52f21943d88beaa5271e748ce52918f3a49c24e8c81d13a13cde79b8b52a47319ec86b513f963a08145814e2b90be14747154309853a0c22206d13f081947f65a1847916d947365b38cbf167946de12082fca27f14645e94e29840a2c425efcbdf073e0e8c5804dcf8f3a466a61ac5bb0b921fd25f5cb6b197e2d02243c5f302da121c8a180188e071c0c40a4a2d902e223c70a465da34a4732207d0d3164910363b78773186a01840628a2d081a19743b287591c522f843a1854b081d1976557865d1c95103e211840f101220442348e89139a26940218041131e26541c782050d6a2752234c8110cba373a207c50d081e1654234914d17d61f046da8795182e0a94224806e97d7103c32e86a10816108415282ab0f1e01bc2248185182e2fac8384c35945a03140308e410ee630d2720c3411c8130d651680c500c230d4408841908360a940a98c32986b1d643b2840d145a38a40628be100c21d0c42f850d227e1f046da8793182e19744498c34a27f1a8489f865d08360d0c520513f9d1205b43c9913f139a26944e489d30f5e4a82845c1850191102e1a1833b081627344e489d31dfe1e5441d92969daf0614309440f8cce103c3cc4e4b8682392a6dac6bb0686056c8189070881b1dcc3b28be1145a0314714825b054a198c0ac86610af61d64030850d0e86103420c890324a636d2206cc41081a111c1678c170de63b3c76b8016982f27344d289951342263c9218205182d36d63f182d0945b1dcc8fe80c51c5246dc7d7866702a61d64516876517c21d0c42f86a10a1a108c229844b00de148c91c8db516562f045888bb321162eea6dacca72486277c4d4929110862ec45948db5161d4a4692189df1352329c9539293213e1c041028b0d0f622c3a8fec773145a1d945f080c51c5246dc7d7866702a61d64952834100c21d0c8fe8419054230ca8fed1bb234a1a8428691fd2526464c8e251fd9f5e199c0a98447186546de51680c5254a0d0471480610cc24aa42a580ed0542106422982cd088e46da8c9d24313be26a465392931b1638f65108700945b1dcc0628e29254a1d943ac8be100c2152c5168c191c7a054c1a083eb0f9e0a9c20c903708da0c2c17e87f503de4a4286ccc03153d40de3e7889323f928b606283411c52018451692a910120a8486c9036986730cc0375037818a38a41a08815206e4aac35c886f0a96464a955c3410cc24aa464382a101264752954c6610cc616540a9806ea54f3c0449752a59c5203149238faf1d124082951c15908414a8641d83af125d4a7e5e08bb116522c3c5a082050d6934a61d78c3f8e0230fc694529d854207d2714c76f1c51422e102818f0f62210c815908a9443288458951c196d211e459f4e4b855a10825f0c0c500c20cd48e08be10b3a1834897904f1c96466294dc335088a46f276fcedf08f24a665b3879d16d54a5e3d7892e97c303148e085ed00c2344430980eb01c6149c2918335209e01bc20c82a1054a2f8294ac67b16f94a3e5e38b13177a2dbc3d8928ea5272ecc5858b6723864a3a8c9c01723263b5c17587f4a52321bc40a5193a326005a947c3b5125d4a363e0918ca51718ac5c54eb581263ad2126c24d070d4a262f68136a50f36941ba45458bda15148c28c87250b02448ff4d8f8bda363a941cbab25032e443198af6a4ff2ebc5868b6913e62c9a93ece1d24f73a1465c527986660f0c915881503d227f2062c76f018945ee8bd8b7a9dd33ba45c8517ba2f62ef293bc3cf071149d61b3836107b603ba939cb031c3a2cd286bd0d7197149b67578852a4d732e462c8deaa4d33abc429926516ba2c6480b8b48a4bb209c1da8fa29c3b08c470e525b90a6499458c8d511691478693291e11631493607c8c06a4470e1c092838ea42b0304020520d813a2d427eecfdd16b948065ad8b510cf62d2a8facb5508ea2da28f8c4791691468e8d18bc89fc33f845c14d739ae637ac5ad91f116a1121e2bd848686130c241684e3d8cc6199c35c8c86899f065c0a344cb8996133c71e42df88020ff416f82969b6f21046db51ed969a3ba46e650378d76024403082d7101640dc3318595190e1f0438251e99a1a01ba8f0c4371691477e3e08884a3bb31cc50f44e382f6138a8e9cb4d166e2d84238811e818b1d940624a31830a28c28e7c1cb025d3ba67748b8690ef21dc3305183990e03b435c8884a2ff24cc4a0517da2fa2cd276ac327168533ae6758ed514d5305660a8826817302e4020517d88e22d7a8bdc67b174945ae8958b1f0c6a2b7a8a1c79305ea1e62895c39907622b82868c20b04f9416600b8a7ea0a71f647794ebd967a2c941cc83529c0745f459d4dd7841607d269ec12f02660f740e74d0d8fb20a7c3ca4a6f903a45ea516c88701da1982362c21706c104de9369185141a184a076c5c3190d031606280ed03e604dc40785ed10ae11a47014137818a03b40f98c1910ae32d442f87e1026e148c0e384632256061423284291482037c53b43ef969211e4598413783e6) (q (ReplayFast.packedGroup 6 0x7ec11bc19f0b5e26fc118822f00760204468894d12d612241fb823712f5046631f81fb033e16bc4df803b10863f94468896b07ee25ec08c800b8f3e002a1fbc5af0c4613d42994237865e0fdc7c484f3184907ee3ce8ad482330fc4948400b92de243c00540d58eca2c2c3d88843005a1d0c22c80d507722bbc0308be281ab4674497402d8eca329c3a18605109e08dc5668a8d148e2ec45dc8b29161e08141d78827182e277c4d48cdf0e021ecc2c78b7d0a2200b45b5889901aa0ad47d38c2b10ba2d5a06ac3af0f5a27044e288c901aa31c44508354805b08141d7882713be26a438085110b1e27944db890903f627a445b89dd190a337c08c87b9005a11f484086810f5a1ffc4e28f7d119100b61d788cd13821eb402b9137064a00b2340d0810f5a27044e288cd1192064c21a84be823308141d7882713be26a4380851113ca26dc48481fb19be319c08c87ff1f0244e47cc835482330ebc41389e5136e319c390872313ba32144ef892f10ce16bc0cf8fe51f123fac08c42378eca18143a18237161a2c9c5d78205075e1e844138c1713be337c3d98b7b196a2c9c58683af175e081434047b38d1220dc42f80cb20ed1a065b4882713ba32144ef8cdf14862a2456488430f661ed4340886908fa3d5406a843506b11a063da87b70c7e2404316868092031aac5d247b3908646bc497468195122b2497042378c0a32d430287650e8608dc2f685678d120cc660b860e846f490c4f289b71ad62774642806305c61ec442192a71aea16bc01d890913be26fc66f89a91e02329c31f845918fe08dc5528afb16362c747f28e0118ce11d43cf890f12de3fac4bd800b8662002c2b387890f420b7211bc2e3033e16bc01d87a10d022a845808b03119a020423c879f1182240406a8013046d1a063d082e30b5e210c7a6901f040a1a02302c7650e86469430284b70f662a5456a8bbd176a2f0c589921b165a0ebc413892f190627944ee822f046226dc64292e31ae91ece30284b70eca1d0c3d992c292c7259c0244307904e277464289e5136e24bc3908e9b1fca13b44b1804884d72324462891f117e0c1c135863d00491ece7dc928f06d64694653879d0f622b145428b0b164a0ebc413892f13ca27744db8c851aea1ecc971c0630b5e067c80f894aa5bf4b7c90e52e18c6e1ada7cec7b91f394b7e3ce8458a51f3ee48e589e5136e329c3d8879d213f2c2c6d58b3c8c0b46943b28ca70e8618fc84f924313be27944d489bf136e181456a8bbd176a2f0c9388b6f251e486c6b58d7514420fc423d87a10b5e1a067f287010f3e243c4b784ed05ba159c61246058e861d9492189df19be32ac4d48f01194e18142f692df17622dac5948b0f0472362c21b82050cd614343408358a5bf1d0c3b292de8c0b1d0c3b28f012486277c4d48cab19be181496fcfb9234a1ec494992a68c0b329c5d88b6b16522c3c5be82391b1610dc102860506b14b768a38388a5b7038c41b52d9a5b20b3c372821508c615d488952d9843a30ac42f52d78bda183a96ac10500814b4e5e992d194ee2f8e2f68be297df083c386494199be2fbc63042d5928228041fd82d510cd4b3e216832107f54b368a8914b8676452a8fed1fd17914b2e8978d4e9227129425084a3002a244a904c23106e541c60a9846ca04341c4620491388de128c25289128aef15dc90449139fb6389c4898e8120420652876c6b921d940d681a8856a593127c24e8016a58f0d0421082fd02b2005a83ec34320f94b16688821d1855464e19a815b23263102961cba70c622e32960c5f30cc619840a9857100dd4afe0ad8c412036106c334912f0312165c34f4ee78e1a278c773821ea3030f4c8c052bd802a244a95dc33b2099408e3e29022a57315ec3e18792a56f0ee457b52b5887a214a959d01b225d4abe4668917060d495e167912e8aef15dc04652538aee0062862c06d218948ce35389ce9d1f3704747509f9e02490c4ee88b3190a427a8c9c6690b2e413c6e3cdc7083e0bcc15851919f6601ba84fd23310ce427c8c8806315922a245218171177946465668a8d148e05c45e149d5859e11b24d0c9a513aa26844e6898f20430e8c8c84ee7859e107271ec66902b24942702c5f3003205643344d43a05e354a60bc75900c12f8659b862d166901863b7806117a5152e5dd8b1117663814595440d96da10dc595440b9d7e3f72184cb0304622cd211ccbc51652405c5b540618ede146403040c5a5562e8a030c30900c208e416b881f101210342ce85270d1244bc306868b0a1a03145f0877307e2411c2a7854b2366196c0ac91891fd2102c0e7925e881740dc92b8ee686131464184840d0d12149c030850d0e8603145f087730816329c8dd91a52392464c921919d13be26a48c78e3c881744bc152840b10221bcc80d815b182d0c2628c8527081a1a24897868b0b3a018428680c517c21dcc8a887030612106c20c815b05424082184c3f124a60d0419d8343061202348d980891dcd1c0e8a882a51c82088c381440b8d1244bc3cc865b2562406c20e8343081600844e786a713911c0e18b915105a119568a8841c8a573d148ca42398ede08e21f5cbab16a2435c5b2423997a6146420686590caa167403080c5208e350c1f581f318561a2438192b1068608e21f5c59d07d61d9429543eb8b3a19648238655225e) (ReplayFast.packedGroup 6 0x12dc11687ff23e6211c41d8a4f15aa2c4c12e8b2d14420ebc41389df1352337c770913706aa0d442c78173088109765f192b709e508b63a1876500162f4c0fd8119182e015c1168b0904ba027457f915104d6280445991cb09160cec3c2426b90ca21a43d7846f080909765f1863d15b908b63a1876500162f4c08c8c1707ee08b441383af14e508b604e81fb00ae12dc4ef89e513ba337c4848c8504ba219443487af08de10cc20290cd1632475c1d789e5136e08bc36883b713be26a463f890919561e9c3d4826b1cde044c464822d118910160fd91510f0a10143818e4110220d0c15d87930afa2902219cb2316a208141d791510f0a101418e8c47106d0fde60b92d284d71904487405787ee015c50d8a6115422c4c5848b010c7a2b745f192431e024a9c57d89df11661ee43dd817119561e9c23e87a91cde303a02bc3f70da217e4244809d24863c0495389df13ca27744f389e90f721eec4d48cab121226dc642899f116e31fc12e83b700ae2d9458d8b6f040a39bc3d387a904d508b648f88bf004a3e5202bc86908de337c4d48777197e11f45fc88cd11ba261c4ba822d17562d6c5968a21168a3b844a4833b0b1e0c943c287ad0846015c181843313d60362116ccdf19561e9c3d488a5045a10ec5918853040a05d41ac448987ee2f8c2448a030a662d92244c6d113be27944ee89a9195626dc6428c7f076e3454434846f0c0a0c1c3d387a909122d9455884f51691122634e890f16a10fde3bb87ff10761a0c5278ad516262dbc1fb8b2d144225221fbcbe31f890cbe335912f10a60a942118902860f0cd482787848233002c5e981fb023246ba0fdc5750baa148c343859e8233046441d91b08233046460b874303f628044598827075e4b4c53941fb982e1d940058bd30e860c1c501882707220ebc0fd832f25a6438a197d15108861ebc3f087e310ce11bc2704307982e1b443b2800b17a61d0c31f89df13ca27744d48cab136e31fc1db822f060e12dc35486ab10c6319c3908dab23621ea43d3832f15821a9c55c432f8b5e067c04088d1129a25ac24483f709ea23d435b832f0b551aae36889e5136e0edc4ef89a918fe242465588670dbe02748eb825d16322d443d48e6f0d563e7236fc8670f5e27944db822f0da20edc4ef89a918fe1a845f18e8f0cd644bc15a91b10dbe2b0431e8a9c8dbf333465587a710a61b7c3558bf9114a3d2c487c63d15c51b7e5a88431114a1b7c5fc46a98d42454422187af10ce36ac23787850676377c8264443a2a21a84221840505760c5c1528429242510168a8912f121e1c0c18b8404860f1d0c4f289b7045e1b441db89df135231fc6558c1717a60c1c5b78b6515621ea43d386a90d562fe44528e6f16362f8c299c63d15c90c1e60b800b17a61d0c183853310c635ca299c3b50da227944db83b713be26a463f89e9116e22cc43385330f5e3d54638809d23ae05c458c4c718d422f8c747866b18e13d5604c809b09853a3e6a7908725b620dc38291d898e327944db822f0da20edc4ef89a918fe469c65587a71972188c5a84307876a27a445b89e51212002c3b28743060e026404d825d0986413c19a846f0f090c1e1da874313ca26dc11786d1076e277c4d48c7f195622cc4ee800b17a617e4612846f10c6067c39085af11a225ac1fb88f5063a1e1482791b10f521e9c18386231dc208145914c2580162f4c35088670f5e110c612908721320aec21489a502e2274a612c66b225e0a943ca8811121e108c42991b088871a848278335121e421c84c82bb085248cc221490f921e44ba56bc09d16a5270600a8e8092930ed450189df1352337c1a88f811dc210d42c78f9a921f0a943cb865b083d24062ea859e9143118c42f46419076277c4ee8cab0f4e32143d48f4b1a2a3d4c43444f59e963d4a279c4f309ea11bc3208b4490bb25d42e744f3857e0cd42798bfe8f0b106c279c41902a613ca341c84720011a0655a86371581188e41d86a90d562fe4452867f0876214a117c22f0f763722302c46f24e20cd482784191c82106c15282210e760d9a299c9e9116e420227ac2bf0666122c82d841909e70a940374443854a10a46068020876f00f401d872484bb2a941d78f4c846f15d42cf402d887e1a0a005c02d001648740308be315e618f45d3422d914a173c33f81c10d9903561638ad68017210c016876500162c345d791af0f3a2ef406a8cb510d22da450088b31405035665a846f238247d4199845120aa330c0ad8d1118561a241638e8e8017210c01687650e861ec406a800b023221944978a0111661e745898cb516020edc56e925d0bda1a2482f4119960a1a9c584400b8f62210c653800b076a0ee408c8cb515ca07ec4328785140209744d5870116c214343168be316bd07ee5b086a716c90466653811907721ec442188650f0a280412e89ab0f3a1c0457b850d17c6331a08cc79d2361002e3d88843068e18fc4138c83125e277c4f289dd13d208c44d48909136e321445b8c7f1aea04644278cb50016014c028809900aa026c5548ab11faa13141998deb03ee108c221836112920f04560863d1f91002e031819f0b5e26fc1168231045e00ec3d888431fca234411b896b1bd60fdc005897a8233209c4ee8c8500c627944db8d7513be26a463f87b1190608b4118822f108624bc1a38119096e))) (q (ReplayFast.packedGroup 6 0x49943ce86ff14b62ca2663d1e71c3e466c3ce929487ef0fdc005888b182e008c74089df19563df496b8cc723ce387c900919b0f3a2ca45d3903f16f93df666f8cab23ce19ac70f8bb516de2d6c59689f30ee62c4a740c7430ee6490a518c5ed1462184a43bc3dd09cd1c4e202808a8a97207c856402380161f0460b8bd30046224c2a58713092221dc96b454b80462f4c2f68c1707ee152c307498f802a44340ca8e81132a10b449646118bda198c8ff86168a97002c4498e8f0f823a6c302868b225e46443b985d30a96195c50a90530de2493a2a5ce9b1a762214237849920e63df2011cbd30a96358401186108e27097443f82a52095184600583f717a6152c4c78f95090e1aec30286b9182e1dcc8b386050446121c2f6808b0e261844700471388ce1f04389924911013e5635d86050f821a243b98f80931f002c2a58e8f0f822f4c2f6887f110a2024406881f215e21e43ca84ab219215f46e48705225e10a40448c6f1505152e005888b07ee263c2338bd3182e1f043b9854b0d721aec30282231f02121c8b382db83f617b404582db00de1846070861085b70a7c16d4f818d761ae48978657142a414c37891668a972f4c0fd898f0bda305c00587c10a96421c331898b8e0a47fc41b454b8e860fdc3b9924313ba300c4ef8cab1e02263c005888b0cd6262c16b881f180a474c318854a93172f4c897800b11160fdc4c784670ee61f04214822305b60a7c33587432486277460189df19563c0423790731316269400a84a9180a152c08fc631023d26962f68c170af619a405d8614931f002c44580238ee6008a43bd12f0cb20a9443b46418c623b72011cbd30bda0fdc005874324863c047c089df225e096c66f8db5090e300435d86410c0a26944ca898f13a610dc0114e8f80d601b470044878de215f42434e09901e056c704907c8047008c4f648778f2a204421047138f8210a403688091016207c43b92b90f2a3434602857d1b923a3c3894f8180161f0421482a5181a1e543cb857b1e6a11bc25184a1094a3df600a89a09e6b202423482d69e130294037498b9316274a779c80d06c53a8640f888121da478a700d28d1c0201ba74dc49b1d1f1aec4424e8397223ba45b089d799722d324c5c98b1972275a6e4c80b10f6207c6e486629c87129462d80191c1f00544ec4e01901215d48844de196ca32e45a84dc98e0a10542554dad81ce16d26c3c2f103d6095a645c15b011931fe4238f348d1b1a3442b4c718aea4532623c84708ea109419082d4984b378442b4be7a206215a5e6cba50c622e2a56bc23b226529862f985f517cd09f6027827c94bf0ab40fa4a4f82fe06041b14a1b815a0362005c00b1e9d27ae1a0929c93cf0d0420f49878e02322c6df496b83663f2a2ffc31f10861b4410283951c0217fc4d9496785e6106a4a6c29d0831252600c8ffa925f1f1477945ff9352337c2ff897a921f17b419848639086390a3f1c453054a3fa4408841e8f5b2d441908b2280171dcc0054703963220b458d46df87ae2bd2363c1ff05bd13d63d484f485c73724171886680af015c33446ab889a085c19a83608d5302342c046058de64ae430280168d3b007c3788f088c83275c6e986058f8a3a0a2b3c6f10afa361c285454b96a23734591453384160a8c16844f396aa32e45b444f18aea2aba270c9d90cf6273a244c343257e43ac00a44338de215f495c90231c090cbe880806e8577113418a82a5042e0b420c8c1910d99002e60b800b17a609ae2f68a5e823325dc08c400b80161d945d98bc71da2002c15d826b013a2d62135c32f0eca002c15d8bb316562f4c8d181fb0bf22f1c41d8bbb0da22b445259151175209ac50089ff135632ac2a587a91cde1e9c02d8967009213c447b831d063e1e142458b42865f1d9400582bb16222ecc595820517a6468c5e38c1716da10340c78cc5065e2d6419d84331d6a122436181b302b2242c80d912f08da061441b4489913a15ec3e185d3186a1e5c16291b888670cec2f68433076e110c3e187c5257a056480d92ca888710144e684418de23642219c49f093a4af42bd87c3242e1e5a202c6f31d9d0ede1a192be865f2db45688a9114962d0c8fe8dbf124e05c215dcc1725a20aea181c7b90a621c8215dc00b179908b695c80188403127c24e92bc82332fe42e781bb0d99015e557815b1399002e02b876500162f4c0fd81190d1222848a78ad682331d9402b8b0b175e2a145628bd30bf2002c3bb8743176a20ec5d18119164a02741d78b53104e277c4ee89e91956337c64288b71cde08b4497826b1a2a21a43dd8b6708fa2fe421b901711ba261c33e87ab04020c0c7c0835913d636b2116c7650e86015c5858119164a0ebc41389dd190a002c5e9809d16a62ed40fd86a1045a110c3d78e9b08de1c0c12ed12f057508b63b2874300ae2c2c08c8b25075e209c4f488b713ba32144ef8cab1166002c5e9809d16a62e8c5da883b150a2b1451f81fb16ce309480b847b0d8e19f470786228233015c3b28bd3182e2f8c750405797a617b42b38056814b44bc2f680eb0c25015e08c876500162f4c3a18c1700ae2c345de883b045a02745938b55040a0ebc413892f13be27743d78cab19be3214434826b08de2da41978437014a0d62116cba5182e2f8c31e8af080af002c5e98c1702321d940fd874300ae) (q (ReplayFast.packedGroup 6 0x226c82940ef817605e4077427b89d2226c3358f9b0c7e440c13d8bab15022b045d18b7716a22eb48028b6507d63784368842708ea49ac2d989f513de1eec49e86b70f5a0c9c6f98b3a8d6f0ff447b81990bb21ada881c66b1f01438e1f18834a1733c94834427ba32a13a444d866b20d209ec79247179036424a13dc27b07b60f8c04e427b89d2226c8628f9b106a202c85c827b013a013438b85570ba61fb42a08287003e089213dc80d1016202486290a31f363bcc1b081870d3e165c2cd89450cd247fc048808f034228d409a87990fbe1fcc13d831a9f2b2c7c5968f95163541a684c8b4a9e572f2c5b7927124793a1692d89f511ee176483444e98cd63e6c2748e851071015e5c08b8322fa2c0c5738b5f00ae278412f4e85a1c63ca47c090eb1e562eac5848b65167637847428e1ca1d70f8c8ca4f2b813a0f6c79550e387860f34856c09d1e5142065e58b71176e2d1c7f08eaf2101427e3158b36a1332e045c18b7316be3e5635390d69f032d545de8bbf235e435c5b44f2b9f023cac7578f9516e22edc5a38fe1210332e4368832711cd3e563158f949f032e045c18b0316e62b9c7c08b5e8bff2e8c5bb8bad16462c245d38b3b0e8e17fa839cf9b107113a67cd907306320f7c8408189030613a2840c69f20ef166c3fc50739f36414c41c83e121e5416e82d809d221d416e04e8b4aa0a73e6c1ea88389a1b00742fa8d0d0cd11e1e5b38b53164a2edc5bc8ba315de11d43c3504d969a18ac5a8504b96f64a2c5d250018c562d926d4c847064e08c41cd8da897cf22545f34ffb88de021a7f5c395075a2b827f2cedd002e47924edc9db1d653f2e10283a70bbd0bde17b82569f932d6c5c08bcb17562bdc5b78b2d24e21e1a7e2cb83172618bc57c4fc1811202340458d789f7301046324fa785960b341b34f9b8ede002a7cacb87160a2d8459b8ae904be278470e4f818d4e47ba7becda506e53cd640d8ed09e13078c02148d791ae2c12768c3c30d820ccc93c881503ba1bc405c4d7398a21ec46b94e8f8b7e2512700cb930f622e326fad1c3176d35065be87b117052ee66a08bb89b934aac5d54db5872a2caa4a2c661128a19a26a3c2130e1934362e18580984b02449184a63903e129c4434a31967641b459a49cd964a1b4459340c1818237d433485970cc51a7684390c50d3926968978fc1058e1e52235c795059211aa4c5c1a5035e04d24a1c3d124c5243e18984de8fd315d438242db85b62eea30dc88b1ac111663e784991109002e3b2800a8887129404483b78bea0eda219c795054a09721fbc6e525710c260d081771c7d08de2cb866880af2d2c1848ef51669008e42092ce8017002c11b83f70046002c11b80571b36472415587cf0946408c79a87968663366c3e784a3088636d416bc3431f39015e011800b046e2f1c5d9805705ae202c1db83310fc2110c76840578016008c11b84a3094a4af45e38bb31da24ae4407857b0866015a11bc2370016222c612423797a6008c005823717662f1c44984590662366c768800b11261f3c4408809062228545188d0d1c0111660118bc7176608dc005849b09324af444990ed10124ae47684331910a1f04768423797a6008c5e38bb30f3a08da16dce1d168508de0118b6d178e2d645dd800b17821f0411b82db08b22204404881f168611c419383310acf109c420893f0c351166011800b1b362db45dd84a716861164198c9310661116601185ed178e32ac030915b19710b6e3e08b59178e2db42138841110a21fc2378809103e1e543c990af16863a3c144857d1b920c9c1fd866b128627e442942378016008c5e085ed17762ecc3688743182e11644d982370d76366c302877303f60b6c784856720a6022c32b92da85b71aec3028c170f82119c1118f81090e0b6a11bc00b004611644988b5916da2eec11b82d7103e2d0c198ce1d0ee62c4211bc02316da2f0400584591262305c3f487c116b22eec11b912f20e610a44e687731622269470e8b430952129c95e4237890e08dc198445996b22f1c5b68cab197219ac48743319316353a011ca6308b20cc465a802294c7298c8d044538676114a054c81f0151298e005833111263584011d1bf0f3a008c9614779875e2942229c4a1103e351c892433188a60cc22d5c0fd0b55114e03092d286630cc45e943f7983230ac2298c228663002c53186bb0d721d0c3b9924313ba300c4f289b713be3e6c6b083f700460cc45da90a90ef2207c70a43318e86008c3b9924313be0cc49614a638e861dcc92189e5136e002c7cd8d6107ee008c6538a630f5e1f3448982d7103e3df47ca909f175d0cc665585ed107a1e745b38b251aa219ac1984f9d8cb24aca7cdc00b1116008c7cd92c28ef3329c3bc92c29f3746847ccc79d237d298e37f8f7d2486277460189e5136e277c7808ca71f2a2ebc5858bb517122c9459e883d063e298a7cacca72486277460189e5136e277c3bccf010f3a2ef45968b91168a2c4c18f8dab0ef2299a7becbc316523a065b58437253d37ee94a8bc28dff207c6fd43f787ee309437f4d8b983e207c04880930f9a12ac4424d799c7e00646bc46ff8dfe2f4a541c4a711011bfe8df8d8b0bda008c8f389df1956387c37f866b20be2a0a6c5c0610e862a0c3b98be324851bfe65387430ee6490c78089df2342337c4d48d8b23b6) (ReplayFast.packedGroup 6 0x2d845c489f5124e27cc74e88d69397210419088f511ce248c5b28949174627cc1768b090ee21fc22a5c8410642213c1a3854b0bb23ba47428b868a970d1c9328841064223d44738923139512ae44788170f8222042a584ab0bff0bb46b6454b8f82152c750915f1c1d13a64208321109e0d1c2748a3d198e02743b1919507c617fc6b9881b1c9917fe4278841064228f4663834724b637ec335809d0d422d7c5c18d411eba17fc72685d7027220243338faf0e0d13a6274910f8ec622e2274c8410642213c2748cc6a2130c4c10c8deaa20704a45e94f2588fe3c92461c7b7118534f60268d3c8c130fc4304416180360582833c84520cd43c60d990f0a2031d9487f50ad8de242b26bec8211af93c461d491629d932124788448982b612221bec80906f900ce01d803293b70e4c4ed4e1f9d92387a0b0d14502c143ee37b918ea1eb218480f45ff908e17fa879c09b255d371e19a8dc6a1e3023c8b449a58dca26926c5c88b1b1508be3a3822e8a8b18342a250eb836648ba856c80f24c1428600f911e9b5b1a2c6d647138fb21c4a052c06901490936410824c9b6f0c846db4d179082345a2e3c3370b8d40f640e903ca13f17c489e4d7d8dde35f282dc6e321e131be2f88c6e9fcb17b488c4fa9903a43d2205c3f108151a7625b869c88b3224c22c4d478dd2351a5ebc34717ad3d9e1de920a9c8f0cdc7234f279036307275dc09321f5294e27e8a5291cf0c8433d884111ce37326f5c3dd214130ae04c809b098928c623d87bb10d51a3e18284c08d1b02ac16f45ff88ea37ac7d4923a85172d845c38b3715d20e7414542d597262d7457c8b711fc22d1c193856b1ac909ee2df855882533f9413d8f9b112a2f9c2ff812901e6004485641298dca1a32079c89510b2215c61582c9181a0b3474585410fe21f1416781f301e63a7412a882f1072155c404880b101a04a4095879903ea196c064803e81e7225442b885918560b2460681f317ce3b8c1668e8b0a820b3c211868f196a03cc75d840b105e20243cc865b013a20344058809181a20e41c8855704ee07d401f80c901ea3f1442382d512660dbc51845ff84f622547cd8f6704f62f9c44a8fe51f36416c41788090d1a3a742ff8f2721033a7404e45ff8bfe2e9282dc27b17ce3b8c7f2884b196a22547cd8ebb0816416c839ca7b0d19416e5f38895154e02747b8ccb51ee2329c615831510b21fc47458423059e1ebc3ef82f904fe0e4482d8b1f164641a63198adea0b73f144338a01124e23dc1a985d901a62ba27f2c27b1f36205c444882e8d1b1a340de4abf9b4a301a0eaccb903aa2afa10dc71d04360a1c141830d04ad362659d8e1d1611272e5b289cb15d9359e2f28d6699471b946c4471d842a33221f5c71d06e909ee13d83eb19453e3640d83c9106937c63d8892b13fe37c2741c62b1749328e13d8f9b19462acc72c90f29947226c40b8f2f08b220c4876849b07c200647f246b7991a202464c469d98fe0e7456f427b9e5a09ec82544f3a28628d43cc427b84f63e6c279869d194641347cd827b09e61a74651919507b620d4404880b101a206c64c86b702723a0c5b28bad16762c242138e3322fe3872741cfd70cf6109c65c89ef127a18ac7bd8e33166d1ade35b866299473abc5a58b7716e62d7c5c1847519f22804499919507b620d4404881b193249ca34ecf2909e609ec7cd809d232a0f8c0268e9d106a2024405881b194635cc34e83f70e12150410c85590fca1fb43ca8fd911fd35ce77192651d5e28f492d8e830cf64a8494a85d916ca2eb423886d911ee3e3251ec9f513de32146b98fe1147a2f12651cb7716e642643358ca29ee32ddc5b98b5f17062c7457384751e7a3dc467c505387b6381a804c3c31c0d3f461f18e069f5b45f459a8b5f15ce0e745bb8b7316be2cd4573851513c235927c2c81b10693c9649983271c6623dc1fd80af03be08d48734d65864e0e746b24c7f87260e5c57246b78cd243142cb90a322021a7a13dc27b09e73e6c45c44e993ea23dc8ab85d922d9015e1c883c307b20f6c02b867b09d22dc45a3927d162913a633d8f6f197227d44fc8933116e2afc5708e1d15b909ee279839109d209ec79286b7175628ec5408ac117462ddc5a88bad200a2d945c386d108ea176463f8b230f5a3e0647b817098ff0f0c1ed8b3b1f0a2bb235bc6b716b62e045da8bcb172246c45b786d123e617644168a0113fe23dc63f8327165a0f0c5a246b7a0121adc33d90eb013a42e2170c2e102e113ce13d84f316a22eb45d59005174a2e8c36884e916ca109c5bb8b870bb23e04405881b0cc62cec09c832723d638ca7c2c32712f624c439f4f819f3620d2792d17b1f012f762ec882d18fe27fa35bc6b71d5e2d2c5bc8b7316be2c74190842708ea1b4467c8a0113fe23dc49f85d71fa11ade7578b5d17062dc45db8fe1165e0c8433d8d510da2239a279c4e90d6e2ef45df917b23ea13cc75789ef190a33e45c546b797ba13a413d8f9b0d6e480477488351016206c651c663027216ca03fc07f06091ade274827b1f3620d4834880b1036198c09c86b721022d7235bcf25213e3f5c2138cb91f0a38ca2d9ceaf0cf64a845c18b5f22fa0c9c6a984271f5913a61f584e907220f7c1e483e120b62eac5d18b51175a2c8c5848b3b2246294423f8ca31de913a644d907287d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb744fa8a01202e354c60d866b166a3504243881b0dca3cac77684e085bb324c2ff8b81086e1d8c49382dd0f5e350437283f720461c243c9879505aa07dc4e68dbf0bea484459a42dd96ee324c5c185ff1702306c16e8b03205e2cd433ecac323290b762ff8b8119262e0c60d89ff1956405c33e866b107639bc4938763156a28bc37b882504b20b744ec88a5137a1d324ecc43705821e946df8b7d166a1b94243881b1dda1c2410789d885bb17fc5c08c931706306c4ff8cab202e19f441d8e6f137e368449386a7086e2ad451786f707e218fc16e82c10f4a36fc5be8b350dca0f345618a6124210b76464805b122a27144b887ab0db246a46ba830305ba14bc6ad4c93902e28b444790ed19260b5435d8f2e9b0b206c19d8d849d0b129472247138e260d0c0ad90309c8b0564725808f0d7634e42214e438eea438a69cc57d1c091c4e3ec82ab0e261bc4669c57d0f35324e2518e428163015c05886b7912a40d2058cf211e5a26b47bd883b0d6e28cc55c8a791dd202c45b946b7935a3dec74286b690fb15ec3e18da91896023235bc9ad1ef620ec35b805716f62ddc5af8b790da2391443e857b0f86206c19d8c4b1b520234744815b0cd63a546a8841b13de11bc66946b79e42015c4d68c931d6a1b0c0d681b103661a8435b8f2c97bb0d0c485901b2166032253ac81b06760e24858838e8d6f3dec41d86b71dd22dcc5c38b611aa227bc6428639197e2ba459b881b067649da35bc6b71e623a0c2ec86d117ba392c3158a3b15022b045b28e2514ea2cea35bcb7b16f21b4435b8e4b10fa29d640d833b07120e3c1e6825090fb2d7c21b8b7714ea2ad45178b3510fa0c7c6a984791c4a031c33f8a010bc61794493828a99273c8479689ad1ef620ec6498f3f14662ae453c8ee901632e2c5c38b611712354436889f513de24cc642863915d202c478d8b36816320ec18f847907263894735836f10ce33340588d389e7f324c4d68f7b1d0b3cc474185d90da218ac51d8a8115822d947128e8516753cae4328f0f8f5e1012742c81b0c5e3c5c5764e2590760c7c23c83931f01324e4d68f7b1076015c5b98b7b16ee2d7c5bc86d11c8a324c40d833b1b5238944ff8cab1aa219ac62084e10c0a0ab424f92a29c4b20ec67c8c1b08de1ebc1db840513b136a6378908e99272dcc5bb8b5f10762cd443e831f1aa619ac5008c41210e23dc27085d70c0a0d0459446b78d6e39145eec62b25551ade5b3919d23362ec435b886291af235c16a4b29811e056433186690b2e3a54862869f083e061c24489cd0b02007c15849cd8afa0ab4044487d96e62ddc5af8b81166a2e0c6a986b798b2405a2b3c76b0d6d152e42088471795015e02b8bd283b7211c1938f0e81e70a1c14182eb04ad015e07981db00ad13a63b1883883b73c84094c3d50e81015e8258f2903b603cc36886cf02521a842748eb51c4a159c5f3805710fa1d8c2a589cd1b621c7464c82508a97152c5c849cda0021b4443e87630d9e32643158bad167636a4584487d976a2edc5b392391745159e58e8e850bfe2732274c6d902521ae435d887d09d2324c44788171afe443c36888030d9e329c5da8b3d16162d9c79b87c11c3a159c49844e98d9e2ca45ee819483b7412c79480f309d2076a651cca31e691c0e8608ae889d304a435089ad09d22f9c44a8b2f163e211c38185d9013a28040088ee311ed13a674284e91e4b206c750c3c31a5913a6350919509d23a845e58b6f168a2c4c77c8da51c393a862058ea10a96176442088f7140221a47bd4ea1864e2ccc5a392a121ad3a165978b23165a19ec7ca4c938b6642fc5638c648b67205c253885a83b703cc58e89ad17ce015e094805716f21d8c6f98b8116be2e0c350882d140224cc7d68b3507b638745818c931c99015e5af8b81170604a43508b73105a27fc49f8cab140228bc5bb8ab50c7e1ea402b90991e96164446488c1122a34c44748b5f084e24cc5c18475108e29d45178b77166a16cc1938f25015e0fec6b381db21cd0efe1df8f3481e703cc5e94033806640626b6c82f006e20e2079d10301e6412c7948d6d068e0274707c4e9232935ce31589489adb1aec35c888f102e1b446b687cf10b60bb47d086cf215e329a6b6c88f102e005400c801719d2265243ec88f102e1b3c2ff8ca70f8221f25eec817215e216a079c0f3209528f64ff882c90fb220443e885681e7239c07949cb893242aa473ca392329235e4a488c78c563b7216ac01500320b5242dc88f0f9e2202274c04d0eea3bbc36181b1034e38d2255c39307522b8216ac01713b10a2e1c98dbf06a607fc79f40f39e52440c27484ab0d420d1c4d6809d01e60a2c44a8e9c85172dbc5c88bdd179503ce1908347118e17fc04e88950022102c3b880f310963dc416a885b095e108c5008a0711ee22dc2ec828a918f3cac5d544e989562e044d684e9232917fe44a876320e513a644a8347210112ae42784ab16a2480485c88170d721aec447910d0f9e17fc44044ab8d420c8442084ab09d2152c2ec88f711ce28045b2882d1759152e4278ee91726435c5b044e990820c84350863f16be2e0c55a8b7316ee28bc86b882d08ea19ac2c8867f140227fc47b893f0bae179468b842f0272230433388e90b82231c0a344ab89d21ae435d84ab111e205c3e0888119d2152c4e585d923da) (q (ReplayFast.packedGroup 6 0x46b2774ce3523293b46592831f167933ae1db8d391452006400b804522a633aa763c53b21413a0e39c824903d64a8c8984e758e7a422439b4dc98b8616fc39b46658cca39d46b844b5896a42fc6e444b5879a12d2722c5bf0aa103c602683e301e138961a092c70832108416690709c1f259c83e83410115382618f8f0c9c031b9c374808a9a1f0d0c6874dfb85d61fc255dc83b1575376e18d82c5059a10626e7c3d9107100de01b8b2e9b930cec40d83cd1b0a2b4c1c44da7863e0e4c1164d399a7205641db8e4b011134e604780911a71362624888828cbb2ef45898b45046219726bfc79d1ae7291c5468acd181d357651f8a85158a303a635c3df18d5350612b8284999b024404781590112381415885970ca932ee1878cad84820a12649cda5095d2f9e5a88d8916c908e633d8238937b1ba46ed496792ce107a4b4cb5f160640bc58e42ef8ff21fbc177831a9197214c6e78dfa847308e43ce88cb16cd25661a08ff89197405c86a82388d1f2bcc3ce8aee8cfb4a5c8e088688cbf10dc06345dd968a354458b451f86de301c8f845118562107227fc669219e198a278c1ef071d13a62ab84ff214912d619d849d216912261c9839b15f50fde1c98d5c877f2da45808b6b046246a21aec85f0ae2453216ec4fb0e0d0aee02080430715096e6d38866845b25a4429405791ce015a080c89b09d102c62bd92070ccd01961f08e0680af015c11682dd045a01945c680b1172219f465640b197ce02c2032c22d17262d845c38b8b16e629e455c8a330162015c5f38ee9172220ec12d8b89065e0d7459b8065160a1ea44dd839b0f4e1ee43dd810113fe2814655899f212e188c4528118820311e441d8e6b197e2fe431188a513f2070421d895880cb2cdc5c58b8916e61ddc5c38a79157228cc19a83f104b20f6415d86d110761e9c3d483bf140227fc4be8cab00ca214c84b8423118a23041728361121a032c0fb81010c0e23dc2888f608203238c4998479100a1774453823306ea4064465839d053201ec08043bf88f220ec4338ccd1cd632fc3dd862317f202044fc88a5123e22dc0e0843b0d1d0d7602b832f066a26f440783bf1e69096e116805701622f9c19a86e50cbe1d8c1fb89d9065e408c38e87091dba056425a80210bea096c722835d091112d628f84b5060d08b633e80b117ce08b4278915898cb205c4478d7e89e302c45f3822d0cfa18ac6e48ba2845b015c058832f045a205c3898c93111e34d487686bb1ae50cbe19a86f3055a408c3ca87c3002e056420f84f1209d08b60588057066a08b44048e01065e3ad402b80b1066a19f41168809101e31947688e0119764504197815b0966005480d85bb06361dbc3f94cbb82b6203c19a8ec6865f056c4078e09065e19a2632c0b1045a2024667487d90ca20ec71243bf8de2203c4048057066a21f4632849d077d31966a0914107b21bc419a80150af631948da917901721e5c2038cba98cb350400a815b101e15ec33485bb22821dc41ec86f1066a383c1b180b90fe609b46324e0f9a8200540ad857b0cd216ec8a08771066a0d7c06492670fe6101c1368db09a83127c0848cba845b02c402b822d066a408c741422d9c1e015c0589023066a26f45f3867d1c023504405857d045a05b486282211b8246343d78eed16f62d7c5bc8b83166a26ec5814eed8c563dec5d28b6517462cec4dd8b089c1f015c0589023066a383c741c5f502b63a0c763ce4523293a0e95c801484b7056c2fa833501223914244835f20fa242c12d448982b617d40648ec70911391606e81030191383e02b90231a8215f402b822d0122383c7024e2596de38945a24d41811602346a04e019b5221f643e808b1a83022446b4a618e26005c62d8e44939b035411082cf20f90cbe2ba904e84b7056c2fa833504b60edc33484070aea0cba4dec81b1dda36a40218fb888871aec221467d8cfa46523d8c3352326056c7638dc706b6032238ec21d0e1119f602b80b10cfa1d8c1ed8d9d101220d233ec3db066a413c8288363043a0394037465f8dca0f0c40d8eed1b521d8c38e8c99241d17fe37292c504071c3460b87088163015c10180b105bb205c516888f21da1d3476e40b184062dcc58f8b61170e2e2c0588b930bfe3ba45c89017086e27d4493863915d20b7470086e50ec61c240fb8ac31b7e2cda16ecb911dd2405c4f78c851076219c23c82dc8bff17fc05842dd8cfa2cda101c2031d060b72101c0b100ae080c3d785ff14c2197c5d68817145a223c61490ed0d76252232fc7af0ec61ec47f68ba707ee1c2481187930f2a25241638159139a46342fa83431652242c0d8908a80bf2b1c00c90bf1fb64aec02f420385ba40044de8a0113ea0b740588a611646015c1018bad102e3502101cac1150228ec02b88730406219443386b30d4211bc23c847b16762fe440d833b0bfe2eac1db9017212e19ac2c888a5056a1e949608ba7139e3494557865f1c95393680d82b09c4b2f2c8d89116937b0b744de90009aeb2b0c5a34d5b90360f347264d41945a223c876874d129126f616e8f77135a26f2530c62b05b927663b18dfc937b02c449982dd0bb246543158a3b15022b045d685ff175600cc5618b3a80670c7c1c980331c491d3635d84a51105138618f88f685bb02c402b8b7b163a2d7c5bb85ff1702324c5c1883b0d4e) (ReplayFast.packedGroup 6 0x2caa825c4a722c140d634488a0a06316fc28084fe9c9f0f74727494d89462532647cc8f104d408625281592035381632d81591c0a416280ecb2d0d6a2d12800c9ad25a535c62508d709ff3413c62d4fed866a3e727dcc659225e4ac416b4fad8c622c227d4cf951e6d3e865e186d317693cde29d850a85d72cf479b82ea9f2b1bb4377808a89ab135426d9062991727cc58847e9a10e1fa2625c7d70af6312c6454f819ace25ea3f4c6610fd2198a267c4cf08013dde40283fc9ee31e5c16287f28dbf2d0c16d8d650dbe2c4202fc4a100bd3cfe18a8217050d3cd634491e70d0e44bc345866b0bda387c429871d043a1ba437384231b723f02686c15b030e343433485b70fe60b14166907c80bf0dac40f833b0dfe406c3e787cd02b2017a428ccdf1dc630145ea88511e690da607483689e6b2f6474a835321a5316e1a08017054e316c20c4cc984263322790c15709fd370640e80911b8109be18984df04de0b4278ac6ed0dde022224cc89309312f5666f8cab1c3e2f545da4ee99676386c5b24e819d02434a16bc4a305ae022a6e4c6e30a4226f46e488149d031e747404ebd862a1fca2bbc81d0aed37261a180428aef372437785769b0707246c14e95976a47ec75e4e93886e3052741d1850c1d39d64a2858109fe01ac8614a118dc620543a88eed06862842739c2430d3139360e084be9b870cd48cc844d058e107a6e0c887035613fc33485011d4d369e40b888f1e29364666690629423284402146a9a18e494c6be86a89ae30cec7ce4d338d721aec00c4d0f886e369a645c5ed0d721f5c2bd8e8d0cd21bc46454ceb802a006401f4ccd839e05fc0c18612985f037c30a4c2787b62f8c60b883497fb2b9429a8b64945b2d344e8c63315c51aae1ec86aa9373005c9024515984e278428a4873a4fe2d523eacc2f07ca20ca24cc49913a11d3619c8c488a231f5480e4443848a0f347398e20876f1f543cd410d80ae2064078887301221aec25281590e9a26e45378889076e110c1a0841b08423a4c0f5844f1b621adc086444382b2129435d808f0122110c2b685f3066a198c74990c50a2121ce078805710321d5c4478a2d21da1f1c89846b787b637e22e2c53b1d4d08e62518fa881e3015c07882390dda1bbc37585c502b206cc34f45c580ae1d5c4398f8d10e61adc02b875704721bbc37680f10d863ad452085c50b7617248108699218a091418d87f290e7015c3ab881910e6226c41748738d6e015c11c86eb0dde20440788ccd02b63ad44394bdd92660fda439c4b30ad908e602b8e0b04711a7e0478089068615b2332c83b1b86219229fca2b232908e607886a100ae20643ab86b70d3e08e41a08bfd002e05640d981b1121610847258e83095a108c0f287af1ef6469443e89ff19563cb47df88ca8473015c40c80f10eae1a7c35b8d331e1a08e43df8fab21de46340a9853f0cca364402145dd96de11e45a2453f987a14fc898423980ae20643ab8d331e1a1adc0788873011e05643328043047214040b690c51d2a0ac47bf423980ae03c44398159036643c435b88190eae34cc7868665234a1a7c35087370e7a3c843d782290cce3ebc79a91bb10fa28044ff8933195617745ee9157119608e495591fa97bb2cb462e8b6e90e720643ab86c30d3f17142e487368ccb06c40d98bdc8adb3934210453f8faa0aac3cd8d0f0afa011217ac2f105ea1ce2175cb89167a021c577423797262cbc5a3808715f103c602b86b701e2203c37786eb199a056c62081870cd24314049856d1ce9061e0ad8237188103c602b8757103203c45fe8187012233aa0c3c87300ae20643ab80f117fa1adc175846f187a123c0ac853f1dd2333c0c38665209e11342ea831b0d3e25a639987f28d3f108c40c87390f5e25a2332c3410036107c0f2927500d637046b841879b3a199410a869f030e4662774c3410eae206439b873d0f5e078c0f5841f08461c244b4d1bb234a219c4ff8cab11963cb229fc0f105d64b2435b834100ae20643ab8c3d091e06940d7815910e646942378e93083e07940f587390f5e3ba47b691bb0a7e219c4ff8cab0bba3cb411c89689d273a546b88b2980d63a4a439c0f100ae1efc202453f90e62d9459d8b0917562c8c817886681e3015c3ab88191a6603c43e48dc90e6e19a429f8c8a81e31adc175805710321d5c61e848f035e127c0ac8f0d165219a41a180890a02428407891949e6b1d5c3834e758d3e0ac40c4907c9afb170c2df8d7c9bc70a8420f4237846e378a2eecb33168a4a842ee4b2980ae3c345944d338be617d40214c3d9cea2b4c61e873885d71adc1db80570eae206466682eb0122024c675c7c91a65333637686ef0dc63da490189d285d71adc1db80570eae2064175889b199a0d045fe801702b2106c63b883107c2134c8884ccd91361adc1db80570eae206467580430be63cd48628ccd00320c443e587f085d71adc1db80570eae2064175834117fa3a0c00b87bf02b2406c20d842103d63cfc03581891ae13cfe2368db11a5a0f6c086c10d03a206d2175c6b7076e015c3ab881919d6010c2f98f351e42140470286690f96054c39c869f05d6166c3f940438086011439e4f358cc2198c0ac8e751e6314040224f218d6e431402b875710321cf439b80430f9642242f982b102b23c3474a841c9e1b0cd46244eed8682))) (q (ReplayFast.packedGroup 6 0x17b414e88870702073c12484a706f235e42a3854d009a49642e5829b0cb61f6c354837f18dd09262f68c251cea092214ec0c10d1619ac0ae85450a32149c12389ad0932186c2f6881d103e0a6c026829d0122174c1248e8f0ab10a762f684ff1cea09240d0812e84270304944815d8182146429382470c3617b40ae80ed0f9e1f34334818702b226e20aec0c10a4626b412384990dfe0574345912f0c1a0a9c14e86ff0bda3434088415d848e1bfc1f880c10a4e14344d6861b093217b433086631882321c2df857702b2054c2e9918914ee09242ac80cb009a46cc8e48bd92276209c4ef89a919be43ec74a40c1848e26b424c861b0bda0304109815d112634ec1a287c70f9a4b5c335868b225e1a1c18b8d790936220c40487070bda29dc77181c90c2a139c27280cb07220f742118e23239244ec7cc929e868b224c2f68e9b0c221a2c8978687062e1fdc6bc42d79e4235e20aec15d047326b453b415da5ae1a1c897868b0426091c4d684990bda05746648707185e1b9c7e0415da5ae1a1c345866b0426030412389ad0932186c2f6815d103e08e46bc84a9110e220c3e387e521120a6a11cc5d30ab61544026853d0535057696b866b042626b424c861b02ba1f1c3e6823882bb4b5c343868b0cd6084c0608247135a126430d85ed02ba02446e0823985363f4c02692d7225e26b430d866b04260a6c18a8ee3018212642f68541003e185412b80cb050a0a048e4839103ee46fc70f89f5124e0d54539415d8bda35e40ae8c2f218d084e0608247135a126410982391126124416b888511061f3440692d7225e111c8108c5b003233ac0228556842726b424c85ed25ae07143878be5225e1a1c1638219059e084c40886e700be343420c846f134108e64d6823914ed0b5e2f683448473030412389ad093217b411c8687068a0b5c0ac84a5054e19a4823888320621f942a84345830e056c0ae866885af091c4d68499018208e4897805f0c3617b416b85d30ab615448d0804d0a7a47248df913b1d010b5e00c92bd1c0a13fa153c159094a411c44342398bda19843318c4102b2494c0ae80170b02011467585d50aa505762e98e44818326b412385ed0126023c3e7845925ae1a2c11c8a6302ba007406084ff23fe0a7653b8249839e21420aec23925ae1a1c0478093048e26b424c85ed218e16042848707135a12643e7809325ae1a1c04782470bda08e486385810d16057481882490cd6116430d829b1fa629da14dcd3d2391092640e8ea684734b5c897830b048e11643e789ad0932186c2f6823909461bfc14e888705fa202440682290e0e25342118a770c2a032c8e48bd91da201348d085570a5a2ee2123c9ad09321ae435d8247002a1f3c14d8faf054e44bc124830b0cb109264d6824914ed0a9e7448d8e8493091c1248339135a186c14d85270a461ae435d80150bda417c666866b054e2adc8948391234247148df8e1f13ea22cc70042498d721aec12380150f9e26b424c8249225e0c2c32c89ad14ee092434588b10c36091c00d86b90d76005400e82d7225e0c2c14d860d0cd6149c3e789ad093217b45ea86f5068a030c40a886f0fe12f368d0874517992f567548bd516222cac5ac8bb3178e3f2c5b64bd59e022f548d04ea98616090c712c54f0d312f565ea89df1c033f3c7d691f89ae30134140454f8a861fca24cc75900150d16291806f061604bc2a783118a9a1fca124c6b90d76091c00a829b04920d1214dc247135a17b483e4249803a186c0ad8e890686128c20d85810baa40dc59442478d761ae430d83110a4e494418885230a32092435d86b9135a1f3c04583371ff2151424c868b225e0c2c108829b248a091c60b87f311623aa42a6925e89331ae435d85230a32022c7fc83459f5e363a188d00104910a9e2518fec84931aec35c861b0492149c92882490a3226b43e7808b054e1a2c897860d06160a6c12383110932224c1f3431191620d1453b4247894e091c17e42a78f9e26b4153849911260c441f3c00b0fe10a9e4d68a770492461428c808b1f5e0a9c6c743459d5204c6098812f009a0f9a153c7cf0d761ae430d89ad0946316c0a982a708da22c47128c170616091c11d87f307ce153483142498d761ae44d682491b3634cc82c424984921d947008be484931f3c4d685ed25ae44bc32b830b0492002c1a2865991261fc21a2c5ed25ae195c12489ad001644bc345861b0d7222c432c91c904920c2c33587cf1a7a0d1440f84a710f609048458eab009e0a6c825828101161fcc40885490a150d161a28a769a7b44ec9218bd513bd21ee1e5804d19750d16335834490a334f41f38130868b2f647718615019635c4428804d0aae14b476190831772007c114834505022054027887b05f935c65da91fb1c4509267ca82488cb34b5c897830b0cae196433587cf0c3626b42f684a31ae20a747ce8fb91d52107417e8811063a3ea428584230452002c29687f30a92457430a813501960e447118bb92391388e5d88b25176a20f41164bb99c462ee2428c8512276277c9214ed1a276490c4ef8cdf253e3a543ce8a2120393a567688e949e9b2a947a68aa084933cdc05182490115422e18791b6a113013427c42eb85d62c92840c6bb0d721bcc00b87d9142941f66178a76a0e7312c742801487d30fa413f50718a821542828cbd717b2) (q (ReplayFast.packedGroup 6 0x41c0e4821b156e048400f90a682430f7408281c91cfa040c083804d035e03cc1af8d1a820b040c1ee804d024239f413687eb0396333c18690bf0a7216e426b855b00360414079821718650c363f5810307ba01341868deb050a083412087348243040c1ee804d01ba0394090838301720dfc2ab8539217e04441868cac86ff02e428b82bf00de0c4c1bf410387ba01343b090dd0fee040c85f853d0fd615642ab80e901ba02e42de851b09d233ec08841038ec20f7402690dd020606bc0e480891cfa14ec07285590aae166415f890f00dd1fde121830d05090dfe3fb828509be0dfc12b47f78126023c186828515a6137a3f5c3dd009a39f42ac85570396166415f917500dd1cd612b8093011e1faa26bc04107070444106823d050509b61ee804d1de609b414284d71cf909b61ee8e7d07ba20341b2826d041a3bcc4a1804d0392136c099804d0706090c39a8ac70ba215621c1c38304ae0be43f847eb8a82007408847e98206072472947dd81d6149c2f58a93042a17bc2f889c88fb71da4890471388b6325a37ac6f50e0b3a1c02b46f587c63f1236fc63315f11aee597823715f224cc4aa8e968d7312bc62c92688d5310dc23c901702e240944fc4659875211e439f8641926605c230dc60f0a46453a308ca870fe1172e40e8d5e8b7f051c16f45778fb2298a2a9c7a30f4a23122a4c81f0942220a14ec81d0fba21fa11cc1c910ed047e3e7823880bf047c40b805f00ae0a742a487c710fd1526447811e89e3056427f44e797ce2e9224cc14703ae100222cc89323bd0fb60f5824e86fb0a943cb43799bd60dbe0f18256868b051c2004331903a1f1c449887e86231bbc4fe430b8e520db42978f60861309148b942d78dc645da16acb5708e22d02168c4271d610ace5a88b3b08e22d9214ec29d0d721aec4a486bb0d72017c46382d481ff00e407f429d80be1f3c08f8057102e216c44787571bb9091e33d925a8473207c54141fb8a921fca0aec425125904de35b919482633ba45a8411f80be2f4a060c7611ce5017e06087c1135a126411c912f00be224c0ae405f847244bc06087c10d1610a4220811f026e07ec30d85ed0262017c15980890e0a0ce407180c9035e221c404846b0f2a28d46dc405f826203043e089ad093208e4897868b053a10a4220811f026e07ec30d8e8520e6017c67580450c1a155a098c239225e03043e084290882047c09b89ad093207ec12382b301121c141688887034a12a48648a7701be04c2168c80d14ee040c63742b3818226b424c811f04721f048978213053b174c2bd8f70848f44bc3e0868b0852186c4d68c4b08663a141529131101220445638ceb0f2e221c32d8913083e0c544ea8280847317b40608c01135a047c09b87c10fd2084e95e86411291047e09b89ad093203040fd87c10c3617b4047871308b2298c10982390cd61a2c89781cf23d21104497829f0616181440488110dca196c045888708de091c07180c9021e2adc8948c050722047c5ac8b8f16da49ec36f411f853a277c4ee8cab1806047c6f0424788ce0b440fb822314ee037c6378e7d01ea0e44123829d16562d642ef8bc6853b2f3441342479dc6277c4ee8cab18060dbc5a28b171b9a2cc211cc5ed026e198c0608713243d084e0478093103a29bc3758c3c82bb0c5c3f841378d761ae44d681371b3634cc3f541378182084c2f6813720be08e209bc0c1026e0574109d12f0cae24ba09bc1370a3226b435d86b924dd057609b85190d7603044d68a77213e057209bc6bb0d7226b424c80c10f82186c09b92d7225e42044d28657088224bc3cb8d9b158e42a46758a35058a0a044c7415d8c0a022a09bc6b9135a030430d83310e2629848398d3314fd03b61a98afa818326b42f68499048e030407684591126057428c852304260afc14e86610cd21a2c89783170fee0b5c184909509c903b60608247135a12642f681370d1644bc343815d0a4e1464306805f0566207c19990851f4e0c443e380ed0f9a1bd44a291e309e10c4640f85ed14c6221c3f983810ba635e2159c9ad14ee091c06081370d1644bc343815d0a32183402f89ad0c36149c24c85ed05661f1c07687cf0f9a19a44a283091a3e2adc1c88c051e6a27d449988b323a60c4489d882686232d6436f8b6c8567091c06081370d1644bc343815d0a32183402f89ad09320acc2e98c25110e20347d387f28567091c06081370d1644bc343815d0a32183402f89ad093217b427f8311011e0e046e08157034202244438ab7066e08441be82b306cd0c462f685191cea1834343912f0d16073c6bc812f06160c4202fc9ad066a413c02f91991b8640841b182170422056c0e783ed007e0104097415d935a4b4406041378bda4b5c09b89ad0bda0304123866125ae321c2e980ed0a46126419a924725521bfc82782111d7a3472060c247135a12642f680c10a32148c0ae84591126084c14e86610cd21a2c89783170fee38fc18482d7070202242738f1911061394404880d05660b3c8ea83dd14ed0a9e4988a9e853b224c0768c870537174c3f7421391261164293861b0bda124444291830f9a38f20aec0c10a4e091c30d89ad0bda05742a282130f8e03b43e787cd0cc219a44a283090cd60a6c11c8249809a04ba109c2390182084c345866b02ba151429185190a4e091c4d684990c36) (ReplayFast.packedGroup 6 0x2a1e20f8419035612ca541c3e31d0d29fe74e919494df1294251801494d71a2c02b40e181c20222527d087188202220e6ca4f0399279e15689e694c71b6c7c54a618be217bc044880f0a4e2fba01fc20b007e375a520c53b0a3215424e9c1c50995273e3528b769383123c20c42f3a20a0bcc2f9c48f0029135e2fa85f301110f461e88ee5057e135a4d1c7bf0dd61fcc2c98792829b0534333404f809e0a02272d151091e13924cac821048a1d6c46b494f8f961f2400a45cb8dd61f244498ecd0b95252629e8eca91af1bac7de43e99ae20fa2393c1e3049d1c8e897905e8cb3417c30a859d03121a6a009c1ff0012004c1a881731e7516be5b8805f16c516664ad89ee897300e401d8a9f14d10b9e43282e710d112c63b68be4895337142cc8ca906a10aee2548014822f2d8c08b8b0684c336543058a9a811b225464d408b812612ca044c08d0116022400a42138d4a20b20cacd150f7216bc393417f90060c8c19288a71f1223443dd8722808b07fc7cf897a807f0b1414040358ede390c40c836e80330c7c32c4017863e23d44f78d50802b42fc00c8017158e005410989cf134600d440d8f45079e0aec1c2888f11360cec2584035842600fc01a89ad229100fe4e789a31472084a01ac015002e006410988d71dba3f6c4e789a3008a00fc6e9817f07b60f8c0ca89c112921a9c3b785570a1a149c4ca8cc51a86084c00c8017002a253c01a89d309720984713417f939e268c00c8017002a00fc85f8135026605fc0e749cf9dba18cc4a442e188f20e4c18f82e0939b1f6c70347ed87b237e21b7c04d1c863a741f1880b1b22024404784f90fda23fc1b78286939344548d2912f0dd61efc87749a5970619ec5e5498f813e184a4a6ccaf104d250e55e805f15b11ec641f87b091631a9c35187b1968e017c59c45c580de165c30745358b3a1a6a010c757004214d445c8bac8a2b2d1c5ae83270a2914d601085351c2e2e4a29ac0211bf20f6c3ab863311722be2010cdf907b61d340218757103231b409b85c5004214d4458402190c20f6c1ec83c307223c0c35286a716c22e1457481d5169a0cd478691ad0dd61bb4010894d089a1ec229ac5c51bf20f0c1ed853515c221463198b368a6b21846fc83c30b8a213c09b883b07b60e443a68757103231b429a88530f3a108c4d28a011266263c37587bf0e7208a44a183ef10a1250e6fc83db07b2010c3ab881912860cd400d80e30be2253430a861305ca16744dcc0690d35250e7b48943131d269643284af17d61ebc19a86eb080a3ab45478a6a8a6b27bc6428cbf0a6a2b924d0c4230cc9263e5c689698c662bca4a6c9cd1b71251635290d692873eac3df84051e621e4a496cb6516762bb46b28b508a2b0fbc5d68b71168e2f2c5c98af916ba3a9428a474d8eae2064689874c92273b6c5e5490f970e2e443388b848e9b1d5c40c8c8d0e99231e9508b448e9b1d5c45c866b154e37e41ed85c5250219ac09b85c50ce21d32458caef0c662e223a6c5c51bf20f6c3ab881910ee17b4309860f1162038c27d874d1482491c2a244fb8dda13ea458c5ed066e46b243bcb850c662baa2e2c7570086171227dc4fb1ac51d363ab88191f561bac360874d008921d67f0805f020921be59990571689216e20f8419035640ca3fbc46f08320fba082c7f7020a2dca1f7cfdd08160fba428cef510ea0dca3f4cb97173e1e745cd42dd967211e45b14043808608547df40438dc61d5c02187e905ba3d423f4c7e900851fde0828e3680871d5c371881900862a3c40c87eba0a646523f4c6e30eae1c1c3e58c99103213ec39e8d13049d17163f588190b8a1fa23f5c81904c22eac41a83db0fee1fac5d147f78dc61c1c29391948fd32064130883507aa2d9468988b907b60e448ca8bab17461fac3f48bab200a2cec5768b8701f22eb423c88190e7208a41b98933140232fc781874d18920cdc4e747eb8f7e4aaa3f4cba317561bac9554735a03642cc20d470b85ea0fb2361ccbf08f22f7450046bf96761a9459c466d96e22cbc5a3909d179515562aa8b3a8b7b259c25945999c620fbc4334555962e2b845998f3d166114e65918b65167611e41fb44e9908621145cd44dd8682378a26bc6c500dd135610e806e888718542ad880f0be21f947e385028707149c5ed8619101e032c38581f706b10dfe44d8cda86f342f45cf8bab0cda2e02170c43705c10c36291861884df1bac3af8442844b06c413640db809a0f743fb8319230e37ac56381c901b60b1c167898b04dd036e02680f306320f748c38deb047e0c34037822501b63c2428d8de881b70f7406d87e8861b01b42ea82250a4a25a42aa42d79022204c285421b863223fa081c3dd009a0de414240f382060f740268133043603a41bf80f3061a03cc1bf81031c9e072402683dd026603a43b082d70fee0064852430d9cae13e42ab85991e7e01ba079c103009a0f7409980e91cae040c727804d07ba04cc06e821b06fe072418680450a7600647f784f901e6085c2ea806e86ff0dfc10d804d0ec214f42ac85d100de085c1898dea86ff024c0818e4f03920f74026837f0eea3c9c74e84d509ba171c6a0437f820601341ee813301d22f4a186c20d15ae005a136c6bf00be1b0a10dc3dd01ca04860e58e7c82071dcc08141058bb617645c2410382060f7402681050122)))) (q (q (ReplayFast.packedGroup 6 0x5240644a7f82be205239ec0270e790b4642082d08d733abc35c4641872619021b7ca3906dd232e421907a899b1334465487d90c221f2129c0e304a529ee2fc919489f7007c27d49c99392152a34fc1550d3d290626b92468e4717b43914a139bbe0d0a4fdc33b142527b63e88d9e8be317bc7ef433f97e2038a0afc5ef067d038e19e815e8113038c044414f829e02220a4c149011105560aa808881bf037c04440dd81ba02220adc15b0111030e0618088817f02fc044433f8be2022205dc0bb0111057e19f8088814f029c044401d803a057a00dc01b02bd042e00d810a8223006c08845778126023c1368576939f01345f949cb868634920bbc18102ee279a2eec5dd17951f5e4488817139621fc44187d7187926260a58e4a8c1311c4304496b9d4a2b9458083a11665246e5478ead011122c63568b3708f22d8244ac9a5175905460a880888a97152c7578b5a874b017c4b389e707490d0e1a083428fdb03a409642659fd244ba0cec31f0da20e543a38f92832b1d1c1188905126226cc4ff8265033a08bc0ca90f28fcf08c41ca87471ec51f2e48d82d88cdb0e6c33644bd8da208c41cd885313ea27e46d088b70f5236ac67f84bf097a16c40e08e628c83190475945ab8da226248338a0106520cac4998da106e616ac67f470587360c7c382473d8c9a192c0b384ef18111cee4ff88688c3f187c43447378026359a382c2050a9d1a7640c90908cdb10dc18f89fa8beb341c1a8454f82e210dc73d45478bda44bc3078613230a148c39d440b81d22fea1c6cba51eca2eb2187c77105fb226c71d427b87b217b461380e920be203490c925706c909de64385b7009a09ea139caed072e2cea0abc69d15c22c5c1d48b32817b2cec4588b36809f03c402780bd0f961f240ab41bd8bda17d4334922d22b902f6027875f103220bc74387e5017a09dc3998558817b1d7c078804f103220bc3f28a410fce253c54187ed0e7a02f42f688150bea02248ae854703d902f63af80f1009e2064417800f00be3a1c1ef87e51482253c1e68a8325061ebc3f685ed10da1a840d981ad017a19ac0de8eed0d3d06f61f78b8124d102f62f68e82809f03c4743875f1032013c0de81570e721cdc11f82730a76153c04485ed0c2a02f440a42eb871a06d20dec53d0d3209dc0c3c5d30ab1055e0ab8014809f03c43af8e87079a0f7c1c887ed150617b4007805f10da024c12180c121f2204444a92831d6a0c3c0c3838d037a0bf42a3804e837b183c30a866b01963d1c39a926913ea27bc4938933190a19b44e782ea82af22543778811001e017c40c8e8707be0f3454192830fda17b443681570bea1a840d981bd0ada1514307866b0d72102c5ae40f181e20f8c38240f180ae206463580f08f0f206463540f1801e25ac37a805f01e221b43c38fc9198e27bc64289cf8f3a31422fac5f5003a0244790496b8fda015a37ac05f0de9225637686ef011121b6436805f001e4692436c00f0fb10a767978cef053a129400a47d99d821f645e14849911220c67f9885689d313a45e2884917411aa618f83a70d511b2e23f86ca8ff30c5c164896a8fbf2a2c92d47d990922e7a39fcb5f1ede2d92389c7d70fb2005234ec69d18fe2c6a123cb6f1d5e2d7c1238b648d2f158c6bd456b813a2bfa2a6c3211241147e238856a89a3273c5ba400f8ede003a177cb370bc22ce213ccb930bc22e82064c0c9011106f67af8f148213005413687cf18510106084804081db2fa45ab884d173500de1ec8362801f06f444a885710b2108c0c48a7b04f2205c40c881b01da003c2ce806f08be453416482cf059a3b8c1f787f90fe23a2c3d782ef1ac2183477b8a530e7e20e43cc8391006e153442587df10da0a040478a0107ca073c4938933025e27b407a851e85df167402b869681db225442b885901da01b483b86910b3613443898dcf05dd134644a883109a220e2418c18905de29fc23240ed84f2225442b88590312108c037846308be453416680ec8e7f310412b87df003e37ba076c8950fe21ebc40d8ee3102e0fbc40c880b037a20c434b8ef7107218541c8803701963bec4368a01140e249c49988b701da00d42aa835315be2c6c39f8b1e81db3b8c43989ed182203b24f6cb17167a27b457e4831903222546b0805684f3225441741bd912a1d8c0de8c49101220c442b885903120b34268806f0b3a166c708827905dd31263b1889521fd29ee44a8a7a837b22543b18a7b112a1d8c3fc8d4b0379310617c8dfa9547205c4488aa2987b126c00a4c338eca3672587cb0f0f3a2c2a617cf79161d3016375906098033fa487785c314a50ce658f8f070d4e017c59740e581ca3f3219bc337067202225f7c5c904d923e61ed88f88d771b947b641f19c1e259c0f8834386860222205cc6b16e2102c3f68b2f084a2a0c5d686bb16e12fae710871b035e40e4122875b0d3244d400a830f03f632ea5f3c3cb22a92f7652985c30f292f6637289591a4a1c1c1a1852101112f563e187c50029022e048808a8a1f228c28788a4979b1dcc1f44bb9866a107a2b5c3270ad63bd25c0c9f513de24cc642886d046d2d064078af38f2a170c3cc4ad79c1232fa569c87f110238540d98014958f203c827835b156f184c553c59d0c29284e24e8a129537039c0c486128dc32be43708bac94ff043434a889514fd) (q (ReplayFast.packedGroup 6 0x4a648b8875710322a0c41a8b0f07b6103c8178d5322d9179642784c919ce47222a9c021081d021e42784c923921d5c40c805f111e1fa43f780c5053a1acc043840f1b4e342c2a9868e853b223c40c829d0b762b4a2a9c391109e13248e4875710320bf48b88087081e31b4304929889930314318916c871b05645ff430b8f4e1e8c5d842fd85aa45b45f480c5109e18c48e442ed821a17b427f42d58d1e07ee8b68633018903061229135067e1d64710871b035e00544a782ed197607ec06040878ede22e404380ed868e0272043c84f01da46ec043916c81db205c0768c6b253103b64478771085a0c841f8916d109e017c3f48c8113de256c4fa867101da178435188f70c961b3c653877f0f8e40f43f889c304520bfc8b882d513b5021e3b8842d0642213c1c682fd0ce219ec33f87e9009e329c793917108fe076c75b85e50bc628044938933010e1a3c2648ab30f3a4a645468a4705150bf63b8842d0cca435c3d782fd253108ae673888f013905be4128f1b04560f8c062816f0603455c315916c84572c3c42791c9175e45c4115823107c20f6c2078301135a46ea180cb67109e45c45628a3f150a3b7c320422b909e472411591bb111e1cf2115c84f239228e48e18baf161e213c8b88231239205bc8ab80570fd219d4653824d158a28fc5428bb116ce3b7c0318abb140227fc21d89331b42154c185916c82df34b48b68df9102e37d442791bb1036031460d8a01140e24cc6d088b702de396401a416fa2da213c8b88baf158a28fc5428bb1049a2c3c118874119b22d9c76f85310a5e406411583730656228c07e88a717f2154c180816e8fdb027435944c9909e017c8dd8ac5147e2a14347866b233617b4307861320be305c065840f15662d9c170917114923e1224ac94f0fe50ee63d2879d1ab90e3635392ac849b0e441dc8a6d092a2c3c5458ae323920e8c8b88333071a20846a4894f099232741268387002a092c96a86ed129113261c683b9092a2c3c57191c9074645c45368a8b066620846a4894f228e0a6c5368495161e2b8c8e483a322e22a2c1dc8333072213244148bd2871b12548b68391077229b424a8a8b15c6472458783a322e22adc199862d0c62455c3f6882901d2108c22b82bf159e148c1c3861908de125c33591bb071a2aea55bc33310164b7c41480e9156e0afa571ca6d14720ee2545c49514da2c3c20783af2392226c1c883951a3245c224acb1314da0ee45459171074628e48e444938926125400a4a8f86664b72545c3b914da2a2c8df91c89517226c7a24a6d87222a2c5898a6d16dd2a2e1c88b0f151629b45b34a8b961e0e443ce8b6b14db0ed41cd91c91a6245c21dcca8b161e1a3c1d9929914da45c4545868f161e0ee491291c8951729b48b88b1315ee0eb41d983b9165a2dbc8e4889b19c929b65368b1307422bda536cb0f07421a3a14dc7590535124644987c7092239da393c81d0f8e1d3c7df889320b631043934a2b945606a400d4a2ba42a06a400e4a0b9a2a1ee45054a278ec2002a3aac7550015212e0ff87008e9b235c3088fd88d631ac423e88688d671d343598819144e2ab45368757001e2d6c5f88b491516010c58c88b914562d74571884b1fa21aa457f4a8b801e2d6c3598a8b00422c62545cbf10d6628ac571884b16a62d240078a8b16b61d343368a8e94572d445158639169528ae5158b8097e3382c3594a2b8d6628ac5f4c3cf1bf128ae3598a8315fe2fa458c874d16623b8c1ca8a2b1692003c5ad8a8b0cda343c8f08b53019617d42f5c1f70bd52fa635986b71701042e0d7810a951f2a0c57f49d18d8202223a6c9d116622d440078b5b0ce22d3c02f8b5d209a2d2c2f686b30e9a2c643ab866b1032289c5568a6d105e184c44d80cb05c22d224e8c6b30eae2d345a88819106a0f3c4e84a2d89fa183a137c33f04dd1ace7948a2d151e1acc5618ba18a4e1da402585b98ab6155c2dc908317c92d562fa8d0f03ee3b4a516c6b30ec622e45aa8b1916a21acc4e683db14592d560078b5b0d662d545478aff166208c45d0889b1cb92e865ae8b31144e2ab45368b4907de1902547cb4d151e2e841ec8b1907c60f7c5988ae31692289c5568a6d001e2d6c00c89ad16b92e864e686b2951f356c35949b18dce022239ec81710651ace4d68b510d662cc45a68b53001e2a2c5aa8b5d1e521a9c39e8aff0e8e08c44d88da119fe18cc3108ae314722e824d8cf2916ba1acc39e8aff169a1a9c598800f15162d6c5aa8b5314da280466884af06fe1d04405839107aa2c6477190cd033a1ea40ca473d8ede2d341b789d08d67206c1bf881b17d22d345ae8b5516a21a9c007881b16b62d4c3a387a90d662d3c750873c8d672d547948b5d169a2d440078a8b16b617b43598f9b1be51ace5a48b530f521d1c12c8a27155a29b458c90cd23c20e9c3d386b3124e40ac4d883588d671a9c4fa8a011cde1acc54782e7181d2fa660e8afe8e7b09645ad8b510ce22d245a98a8b155a29b458c90cd23c2496c1d385f513ea27bc3d38805064a0c8c493902b12b61cf41ac4ba196aa2cc41188b5d16920fbc257839b1ef92e065168b5090973c6c59840ed909603b2545cb5b0a96017c545438f848a208419f838e96af032c0644a8f88fa38b2425c05f109505260a4806e833f06640cf92408293332406f40418082) (ReplayFast.packedGroup 6 0x2f245d686370c7a2e0c57c8527116128d602f89e11bda2e0c02b923693c3017c7a7805f008e1b8c3b58a3513c11e1e3c3804694830b1c0ad8343083d28d673c912e93c3017c7bd49cd89ae29047d78666935f0564605498786664742494c16d04da19823a9c66b0c31002e3a9800a9227445448988531795053626b8189030a05342be80c89163037c30a4875803e1bcc54547dd89ae056c3338c710e190a7e3e28795053e463226ac86509aa219a2a5c22f0f7611ec8374525a22a04342a540d18ed2034226ac8b105b909e64f08e1a81a31b9469089e30e0e2f743cc405d8dca3484279870714a6149428d8093146a2a2a023c0470ed203445978f7b0a4e27343ee805d0ab638442ea84d481a3034407bcb6b16e103460078bcb008e09e40688af91aea0c7c43a80f684f3003c5e587690a4e37f44368279168e0c7c5234279939a149c3b48d03038a155c2ad85d321063d6a023cb15176e09e45978b49177e3dec5c08b71001e1dbc5e580471036424c02591bb246a1dbc40d9093165e2dc40078bcb086e35b41d38747040a110c2868ee1205626bc4fa8c9506a21ffc429866b08d2244a221c33b0886156c7a385d30e6a27ec24f8014808f10dc5db8bbf0da22c543a38205168e37dc4c389290a1a24244db80470fcd2e0613c8b2f16d71dbc44d8d6c96933dec00791bb1692003c5e58b710eba206413c8b2f176e2c5446b8b6b0bda057c4899115049619b45a34b6b8eba20647d5853b0dd609e491a8b5d8686205213cc2790d6e1b8228ac3331d8e0cda13ccb4904f22034199833516aa003c28a4b5587b634b213ccb4916e22c547928b4707362efc1188bb70da21b845a9827916aa02343598f1d0a3d2d5613c83db16e20e6c5db86d11a5a202c88a81fb0d663dec07488290c2a148c8274b5387b6015c39180e919e220a25a5cddb0fe52d2651c86e08b3f15bc2cf4b0f8bde184c30780e71c550876074821c95c708c41ca8205033a3f8a569c0df0c2529b640d921106763ab40af82ad15162d045364acf85921e5a563c1ab00352ade19a86f3158e02241b3491b866a3b3c48d4a8b8f2a1e642e1857e94db2ca44d24a498d5a19924d2c419093e127400a40f794721da445c8b71175a03dc59790530fb63dd207bc76911722eb40078393086e03dc4ec86bb0a4e07dc4d285df0bea1acc086911481ef10dc1c98bad001e1da44368bc5148e269407b85f513ea07dc7c188f6948f291c3358f491225291e21b839316a9290e296862893872e1c59d8b951646270c57649db87c220d24e1c5e1072e0c7c83549b196c619c45b7446990360cec6d4846891872da45448ac914862cfc8e0870488d317b440d92111ffa293c0ad89fb0cce234c00a90eb08d122d63df87948fef24fc655842719721914200470d8e1a259c33186670b820052386c15918851a36409860e8b573d1c39a421d8b56087465e861506c6148419b45ab8b560d922d7c6a30d4e16ba1d2c0d900121a32183c7e50d310a86086881920c900de01b8f25166500de1b582a1140200dc5b042a1801e017c5b8805716de20ec183403780ae00dc5b28be3014b18cc572403793560dac5b4805f16e2015c28680a50cd618343448b6516de1a9c41d85270a322d9c19b830713fe32ac4298423006e0d9c58081f71dc102965b480570bda417c052893306d617b402f8b7115ca03e4291851900de184c19b8089054208445a4870d249a439c1b0896b04520b3460b827e85430cd41b585ed00be148c82782a102a60e9420d42a1866a0dac827806f1056171c1508ae5160225ac3fb80f924110c1e2f6867d095e21a4795846f060e15d43438667090e056a386c39107b6493457244bd85ea43843f944619b2a118425e468f8dd226c225ecd95043a12f41b385ab90222fb419b44bd9b2a0874306870d1a8e26c2256c6712569103e3a38231045e16aa1d0c1ed047e00fa185c67911890c067f58adf07422c5a17ecaeb01a62dd20fdc2310a3d05be375833b242228a40af8aaf055a35f49648015231612b2063c9f5140239ac4614087909e13248e481fb0d1e270c42784c923920c0417e91bb010e07ec347816f0f3a2b345468553253222d41b58479018e103c3828035161d031e2a99299109e0bf48dd847906d613248e48301018e021c0fd868f02de1e745668a8d0ede21b445a830b01d20f6c41a803510163bcc587905f084603143a3866b0979270e3b7871722e1131681484c488170f5c20548e588fa39a23f4c3c110511e8e83a88528eff154c76f88e48aa71dfc207884f09924724180855310da031c043876f147226b41bf8f8d0d1e46ec4058e5922da45c4587824d01f208c454f8931126606745008df510c91dfe42784c902524722304ca3914f50c0618080c48aa7154c06245e5863e08140ca897b0bae06722a9c84f05fa46ec353916c85fb213c26489ad23910b5606f8132818f4884043c2d5109e13248e48757010e2acc94c4087909e0bf48b880870f8e46ec3d784c9239221b423c88670aa6103c21b902f018e2c3c541868e8aa7213c26480212391021e42784c9239221b417e9171010e46ec2f2889b2532031430487e90ce233f44ff8cab1aa2154a304c84f099247243ab88190bca226c17e8609106a013c01083e48e7b056c0644609909e13248e485e5018a021c8dd82fd1136))) (q (ReplayFast.packedGroup 6 0x202461083fa808b017c37b801105d6337c6558841085a0c841f888530f52320404385911de219e45408a3b0f821de44628b09008a2d94449804e808b337c420842d06420eac0228d56809f28ec5408cdf015238ec59d874307321ad4022cefd008900460088247010e24fc02741d1858240540e8406180c221fa027c817111e34d43e0888108de06cc01182890f2e17040844011809e0044655842d109e244a07bc04f09550186440846f0366008c13682890b821e5a027c01100be011c37a801100be011c030875f1032013c66f842d064217b425c40618022017c0278cdf085a0c8402b85ed0c26183c065806106a612e440d8b47072603da14bc28903d637941fd424799be32ac420842d109e0c841238763106a0e444298c6106a619ac0fb80cb0e12203c371861304e7015c1bc42478022337c6558841085a213c19088091016205c023876b10a619ac38481f706ae032c3098894822f0d1c1808afd072e2b72008c11719be10b414b8b651136091c5d186df14b61c3c584877100222acc139470f875a0e545768f4516751b7e10285119cb22c22123c117052e2d9444d8e5d048d0a5e123811705d624fc6558841085a213c1908e6f10a6164433582970dee14440fb80290582384435d88c911fa046c12c8e59041226c40eb88f32309144614b87631956210421688530cd60fc46408247022e218466f832106ae032c2da8b63170a3bdc288900d156631342b58aea8a232d8c8068b38852f32ac420842d10a619ac2c88e6f07e23204123811705d624fc66f8321010e1ddc14b8b67172e28fc44d89c7058210bc1ab847f01962cf441b8c1718ed0a5e65580870eee210421688530b2239bc1f88c81048e045c17587a9052e28dc5b188c9115a226c48a88e10a22081472c8b068a2317e449f8cdf108210b41908a5b06ae0e941cb83ad1672004458342979956021c420842d10a619ac1238cdf064217b47db8cab108210b4429866b090e091c2f687a90eee164473783f11902045c175893f064200a410281ff0df62324456891511de0b7c09c86630d42144434e881b1ffa029c0a3807b09060a5c011451188fe076c01180b50a211a765998e5915f915ae1cb8abf1d6d144615b84cd80f6051a123ccdf195610b419083470956015c40c82470a22133481f8ba30dc6080c0fb835700ca304a266c247113632ac37b84ab00ae10b4427856b0dd613322b5c4ab00ae32ac3ab86f7103210b442783f1099a1efc2b54511848e12ac02b8819195610b442783f10a221bdc26686eb0f7e226c3ab856b8e9a1e52288c42d00ae337c5bc87510dc61c240fb8a5b0722226c34e4247822e2184655884f068e0fc412344ab9956213c1bc8dcc822f24fc6558841064211d480b80231a2e0a2428886f7010e1b7c2a2811716f6015c368870f16e9045e2888cdf13e621841a383f10ad611d449f8cab0a221bdc0438117064217b480b866b00460a242a28cdf085a1dc425584b9906a184c1c88e5a89571dc42f6842d0642206c30980cb06de12aa08bccab202e24fc23a80230512144437b80870a8a19ac68b84b7022e12e4404880b0f2a1e643e1875394a6183a255c4ab06a5045e37b8cdf10820c841a383f1022e1d4c43944b98ee232ac80b8861109e3bdc4878c1d105a280449985111956405c49f84751a2e05ac2c88023064210bc1758cdf108210b441a839118e6318477e84b91182075c7c046df995610b42fc903f11762e5402b85458dd622d2288ccab064224fc23a842f202e16441758d1702d6337c2888c731192318401188fd03ae43d4104451187220e9c28890cb1ffe2c2a288ccab202e14441c983910cd60c8466f842d07e21dc47c28b35167a2cec41a8ea31016151459c451187520e4c655884f0bf240fc5768ba31586231a175ccab05d6250c7518ac085d70bac558809b013221042168475098225446428ab919f22b02175c2eb156a14445688cdf11361b7c6308e591542081472e8ac48f0f202c30946df8dbe2b6472c811a8dbf205c0418c6b153a0eb4550451199be10b419086df01960d4c1d88a9d07562ac41cc8aa900aa0144039807500a601c42888d5d06ae07fc0fb83910ef22a8441282eb156a295c507893f19562104429879d09921bec335897b06321e1c55e86451f3e244416f4787890e289c06f823d04fd1d4e368870f8c8a25ea36fccdf00aa0144039807500a601c42888d5d0ef22a8442083210e1e2af436f839915522ae42f0897b0da21b4c564899515991b7e3878abd19be0154028807300ea014c03885111aba21041908c610df61b7c4bd470f85d62ad46558841085a17b44c988528a2320941758ab519be32ac420842d06420fc42888abd128617b4429866b02361d542a2c61301960d5c0fb82030e1e1b942a245118a221b7e2f08ab88a232104190897b0d9e0bac55a851105d62ad431bc527128114461d784b115410bae6558dcd0cf62b020e8c6fb1f61030e3a98d50809f017c02386f500be011c3b88a470c6e17b4897868b0dbe013c3df87871506206421486eb0f263a3450a844103a2144440a90ef0cb6005406182ea8dbf291c36f4af98a32021430a46df80be011c5d6877117260dbc36f4a4780be3c9c0234a35884e25324f0c15b083d18de4f0805f0c6e011c02b912f0432149c708463780be28d437486e7101e) (q (ReplayFast.packedGroup 6 0xc8423f90f503a20eec1a9897b0bfa286a057c0110cfe2ea203bc02d004e07dc0088cab108210b442980770cfe19e487a8eeb06322e545138dea80ef32ac420842d10a6164401382c100520bac49f8321115a231446488ef11f6245408d825903a225ec03b8061015a00240eb83fb0802120c0a340ad804e32ac1608841085a214c2c882eb0052232448a88c511f622b4477893f064208243ce82df016a051c03d8197056d01de42083f1000601dc0028a81041232043ce85be805b32ac21683f1005a046c12c80ad015e32045408060815f2bac31e8b94815b00b408d8cab108210b4429802703ee18fc05780c1051202b2057c63f005a32ac420842d10a602bc05680c18cf618ec57640ad815a2b9a057ccab010e1ddc31f802d108210b44298591004e0b0401482eb127e337c19085f9015e44ac1a9842b115a23244708915015a0e92057c5f919560044420842d10a619ac0438487005a046c513863f0632164401382c1005207dc1758321078a09fc11e80a7015a29745768aef1cde07fc37d88c5114e25ec2f18ae8815b32ac420842d10a6164401382c100520bac66f83210762399c31e8684805b32ac008884f108210b442985910cd6009c160802903ee0114175893f06422bd47788ba90c7e00b481f8e6f16fe232448a901f1622074418c897b015a2d0c1e2827f047a32245d991c903fe1e7424382df014e077a056c027005232ac420842d10a6164416082eb115a23bc008893f068e0fc471980b5028e02bc0cf856a80c3009c65582c1108210b4429859100520bac123830a805b002c5138e291765009e66f8321085a0d5c0138a5b05d624fc655884110a616440ba802d0dee02b406788ad138e23bc4708061076225ec3c083fb0802065c0558297028d01861758cab108210b4429859119be0c841ab8027005a1bdc0ba80cf138e02b40228011127e2f240308b4312f611fc10740618642004405682eb1956210421688530b22337c1ab8027005a1bdc0ba80cf138e018406082b915ea034c0e28b7e818301140088bc905d632ac420842d10a6164466f832106ae009c01686f702ea033c4e380ad14b60e4423a83a71be22c440608bba8573044c1b5804500222f246558841085a214c2c88cdf06420d5c013817505d6033c452893914b643d41dd420f8f02008a067ccdf064210b41ab8cab1082214c30080ce823b0e6459d40cf99be0c842168357108224fc65582b9080202ac09c842f032e02b4016885302ea032c52d8391109e0fc408e83af07320ec44bd8eeb01b21b3c46d88e9028e18fc6408b3b06f21d9c06787090e0e083c29080e301924b54576411d80222dfc01680110f4a2f04066c6e51bd902b666f8321085a0d5c655884110a605d433580cb14b60044175893f0bfa02b406682b9085e10040cb8645028e23b446f80d9076223545ce40cd815a17f42eb81750cd616440658027115a238406c83b10c262dfa016ccdf064210b41ab8cab1082214c0ba802714b600b42fe80ad019a047406c41df915a23bc5bf85d70cd604e43228147173a063433188d304d903366558841085a214c2c8804505d624fc19088db11c223a445687a9057210bc5db8401090619140a3402d99be0c8421683571956210442981750b22009c52d801105d625ec01683b1019a2a4461d8bb2805b2104190897b1956021c3bb8cdf085a0d5c42981750b22009c52d804500220bac49f8347005a2ecc5428bb7138e0ebc91f82b9085e3bac4ca8401175e02ac36e86db115222ac47788e1122a077c14bc8bb01b100b66558841085a214c0ba8591004e0bac49f83210f523fd445688c911de238448a83a505be19d401640cf901e202c409815f041e0a5c8cf402d99562104016842d10a624fc19085fd019e25ec0a381970955077e240848303be0d12255c0231a2e13340ef42479956210421688530cf21644175893f0642091c25542b7856e008a255c1d112f5125e0af860e878f3eec5ce43018da22e22144c767191101864958bba808b011402f801119be32ac420842d109e0c84429866b06f23954778806105122e5418083c718c20d4c0fb8fbf173224ac027c0cb009d0f1e02f83af07320eac1d88eeb167226c457587670632125c71d8e8b04721f3c79c4301808a017c6558841085a214c72a828917361b940088ef1109e0de431b805f17361b944278379075e12c4775428980be00446558841085a214c77880451caa213c1bc832105120ebc775890f0bc225ec36784b0851310b41f88cab190228ec540884110a619e42c882eb127e337c1908c6105822314123897b0d9e18da123c6451f3e075c6db406180be32ac420842d10a6011472a859105d6337c19083f100c2320433c8a811476091c63081f7058223144e38fbf11262e945b2892b0fee0a4c7cf4247885a0fc4655806119022104429805f00223bc41d5889316c90186427805f19562104216885300223bc45ca8631121d013e2eb8612808b017c00882eb127e337c6558841085a213c1908045173a28dc5ca87791cde214c3d4879d0b2219ec45288c9118a246448a88df009e224c4d883ab1aae0d4c37e83a5104e3354788404f80be1bdc6558045172a021c3e08841085a214c1e3866b127e0c84027824708de008c144879510120182123c05f1102221440585c10ea5013e3cb87930512) (ReplayFast.packedGroup 6 0x21a202ecc79041a057a02ac313047a4342029c0e30a321a32028c20904fe025c558809b154a226c038807300a601d4028805500ba3e5c9128aa9072a08c451c837f153a2ae4405862f01f22ad454f8e5d126206746ae409b812e04a45584097812e0e441cd8d311551025e05a8aa500ba096404b8c2b1eaa108c213846f155a0cd404d8aa908f22b6440b888f110622044858bee81370cd46b78db103c6094404982f11349025e05a8aa500e201cc029807500a2015402e8f970136025c4aa8951120e32140a387430e8e2b1445c8ad902d637cc0fb8aa90462098a0b5c07100e6014c03a805100aa01747cb86bb1ae637cc3128aa8828f241c552807100e6014c03a805100aa01747cb809b012e09a41188f25155102d6038807300a601d4028805500ba3e5c12c8347074e10dc6158955120e02d46ae87471e9902d60a38acd086e0e9c615895319562554493884f00ba1aec0fb83510ffe02d20a3c437074e30ac4a98cab12aa249c427807100e601d4028805500ba20f41dc80b59aa219ac3b1838304e5017603a807300e20154028805300ba35cc05a831d028e05ac55281751562033c568800f15aa10dc61581eb12aa07dc73d417582d62a9405a82591c162b440ba828903ce088a0bac16b154a02d440882590e9e1c1c28d834301c62ab4393811b15b105ae0cf81df016a0ccc5548335155a051c04d809902ea05ac558847119ba130a0b5c16b03a22b520b5c17500ba051c029807500aa01cc02880711ae605ac0fb8fbf0771074622d8946833f07441238ad5033e02d419a8aad06662aa41238ad5001e2b440a3809b013211c426189551166280c4e98ac4852f146430741d183a2091c56a88970995091e05a805d00a601d402a807300a201c46b982590a2a1d3c1dc4175816a09643a18514828f02d40a38ad1072237e20a3c3af07462a941998aa8816b014c02a807100e601d402882471aba0a5c568874b028e07dc0ba82a115aa091c14b8ad1028e07dc029805500e201cc03a80511aba1d2c0b583a3076a2aa455880b51ecd0a86029805500e201cc03a8051048e357402e8d7e852f0174029805500e201cc03a8051048e3574029807500aa01cc02880711ae61e7413f424795722b040e280d2828f091c5688147154a0a261d7805300ea0154039805100e23efc6ae82050e9605aa123c24704ff003c56a424780a601d402a807300a201c402e8d7303d701d4039807100aa01446ea83b8828f051c56881eb028e083e0078ad083d7008456a41df8d6e2b420a3c147072202d41b24147816a051c3a1874b1ba22b120a3c05d028e2b541b3842308b62ac466e8c2a828f014c03a805500e601440388d730f3a077a02ec75900ba051c0f58209819e2b420f5c81918d9051e37581eb15a2051c5628ded0d01051e04d8ab103d62b441da80970e961d6450189e5121209a411488d7028e207456c41eb80ba074656086b7153a18cc55c405d83a201740efcfbf158901761048545154a096437b805d10322b443a583af041e31f47a6405d80ba2b543ac86eb04b2235c17a822903d6093c0ef827f156210dc123427f80ba2b543ac88d70452077c48282eb155a0cec48489e50dd6122c8a5820f15a20a841e4889b198209ee2718a2a848f24244ab83a7185508262a281d1154a1d64375807500e601c402a805100a6108c7df8d5d0412091c17a8a4c848f0b2421187590dd6096410488d705ea3f640f5824f0eb2017456a84230412235c11481df121227944828cab0dd6083c56882a1157a22ec0b78ab4841f0ebc7e74209840a20644108ad115521d2c35a41df840a026c04b8263074e0ebc1d68ab115a228e454e41d184b2278c2a2419f91322ac20bacaa5075e05ae4138c7d1fa901760b58ac50eb2003c568817500ba3444230868080bb348402e85ff25b105d612c875902d62b143758d2113c622d20b5c75904b2003c568874b01da222c44c8ad91562051e1da87590136025c04c882713ca27a448488b704d2130c114847911ae208455440ed8dd61efc3ca87930fe21fbc30882e90b260c6c22f894681a718ac55a40cfa0162b02060c5190c2902d655c862d0c6a2ad40748a9c815f15bc3cb40ad80460ebc7da407780523d3a030c33707a1011e02386790cee2322023c85308761e9c464402980523dea022c3e301d220a482f827b0c2a2a6c29a40298dc2011c3b88a8307c638e440d836e804f16dc5294023868e011404e806104b20114016802700520bac49f8cab108210b419083f1175a320442982c10b2222b40e888ef12f6008c056800903ae133a030c045005a32ac7a58bac805b046c03b8cab108210b4016885319be0964030867f08560eac5b24061995600b4420842d10a6164401382c100520bac49f8321115a0744477897b0046120c23a8a7100c202b40048498804732ac420842d10a6009c49f80231a2e075c32280ac80ef32ac008802d108210b44298591004e0b0401482eb127e0c845b684750046345c0eb816b1192271403b897b0c8a43d4056407785821bec3c087aa805b01dc013893f195621042168853015e00b401181d7016a096402280ec816b32ac420842d10a6164401382c100520bac462801115220c840e88247015a25ea016c027005232ac420842d10a6164416082eb005a01dc05788ad1276238408984b719be))))) (q (q (q (ReplayFast.packedGroup 6 0xf543c983610f5e268203cc07510360b0415c8087102e00a459d883b109e2cdc405880900f21ebc60d89ff1956054449487990cd644bc42982a510de1acc44d8c690e820f5404e415185720b0403c808717aa20343c7815123ee079c95186b283cf206c03c8b370f5e2cec40b8029183627fc40c880d00462c5c5a9863315c1054640d82c1010e01e43c78b370f5e2cec40b8029183627fc655883b109e2034335865b10a6108c20f86b310de008c3a083d5162d01e640d82c10572021c40b8029017a203440487950f2615d42be807900de10a416382c9054a1acc0a8878706ce19ac04e830f0d71054635980290112037c58b809d00220c3c4a9855480f30114001881b05720b0404388090f2615f43ca80751cca2cf43688817005220ec59b8a2302c61a2c03c86b30f4e1ea4460815103a6359c3c380eb162e3b8c04e88f704b2311c34e41518d1601a415781511d6a353a03cc80d101210cc156822501c2079a03ac2c1010e202495c82c1010e1f0c40487930006011440d8b3b167219c417782c1010e1f0c2d08b3d102e00a405e883b166e288c40688090aba15e42b7864b12e6257c3d389ff13ee33e4429846f09ea108c35990ef00f201d2160c7db0573206c15bcb37166a18ac59d42a1808a000c5198b1f160a2d845c886a9166d0a265938b0d11862ef2134c4451381085610a808703d307a40f28c5310e9091e557859710e9088e3fa8dcb0635042e1c5810b070d086e0d68bee841f3b545ac406b97922d645dd8bb316861b440ed403d80d62a2a01cc20f0072088c5e8805f07a603a494d80c106ca086c69b82bf0a46185430c880f0b2e13cc3ec80e907a6030469b821b057e148c30a815f1c8e186440783652536165c279866b0bae108c01e827f13be32ac1348327048d09fe4128fcf234109a6655897b10a63e82111c22317a21c8c22b821a848f108c222885316b5088e4128ef717a600e410780f307a603a494d80c104360d9469b8423057e445429186150c32203c04f866b0b2e30cc2798223048e2f2c76c894c848f3adc5a7877f16b5088e50089ff116632ac413926d2089086e06091bc8073088c5a28b3b007219ac33888c720be17b459c40399676088c5a28263041e00e44a684230436091a131c83b0f6100e60798afd0e861d243a580388447116c1118247a37a2f82111c0c117c1086e0608ca480732cf401c8b3e841f083c1d18e02841f03cc1078b090b4e030619b881301d20302107c0f315fa3e8c01ec0f307a603a494d91bd160a34dc1b28aff08460b3c15f8b1310820c9c3918523160e185430c85e1101e057c3358597042a214c2798b0b185e27d2001ca8114f2000c801403b904235244a78e7080731b8c28a8c330e3a4602001c20f12fe29e401c803d00062a6402f8a7d0bc209a4314400380062a246fc83911502083c4bf8c030eba29e401d8039007a1a9c3148633100a29741b8871714d1083e1078a7114f22a040018a890eba20644ed8262841f27bc53c8003151200ec01c803d041e29a4540863314ba1adc532831f07260dc449a893312ba2804673821b15321a9c66887fd0c51086e02f888914fa2a54338903a841f000c544875d14f220648498a5d0c662a02001c00314f101e63e18404800f1e54156846a8007000c54c8247111e091c0018a99102e086c4174005991208646ca4003841e088c53e85e1007600e401e86ad0c5226144db8cd9151a000c5488745150a1b946f68f86800700f401d822314fa178401c86ad0c5226144db8cd9130225cc655884500f2001c002800314122a040078a950ce2192c326827f10a61ea43d38169001909fe1118a7d0bc200e401e86ad0c5226144db8a81001e2a5401d8cd9130225cc6558a0904e5083e1118a7d0bc200ec01c8a09007a083c54a82690c5226044c28cab12e626dc67f87250db22a04139c045107e19c4429864b0c9a0b0c2c58169138d09a63518a80841f083c0078a908447088c123c20f1521088e02f8a9904362a0411189831402091c131c63314b9091e0078a950e2e29a45598d5314e1088e02f8a9915021a9c10d8039007a18a43fe88050c66297438b8a6914722a6401d803914e232fc23c92868437083c3b78a90841f18c4540420d901e082637486e7116107ae3158b7483cf135c0a880c883a30ce45914175855a0a940aa814b0ae601ba0b5c08f0122269454340ed801e22646318b2b10b2117c44c800f0baa05d45d980ed177605ac58887730d9103b63df80ec82eb1b94880416b801e117c2ea81d11792112c5ac8cb5028e213444c8cb116fe176c190816b040a1d1c0ba81df91ea34120e8c45d08be112c44c87c1206e313c6f3417582d6003c44c8cb10896108c5c7800f16b2211c102832116fe176447a89230c060d5a076c89901d905ae44c800f19221b443698bbb178203b63ac8e3b01d9051e0078b9c81a714dc05e8864819f2e543198b848133214459d40518c662eaa022c045028e2ae2022cac115722a7406980cf15a20144550804515b2205c7214045819e2b440288aa107c605ac3b88e59106a2ac4405880d103601145548aa502d62b5421b883b01320e4c23c8175033f23c43d1417582d62b5421b83931856338c84e416b819e083a0a3c633158102d637788b0813729845ed409787ba086a03ac41b00e7053c03740719086) (q (ReplayFast.packedGroup 6 0xa44068cab12e6214c32684230272131c20d8a0108de24cc4c183ea87e70ff440b80371dee0eec03a831f0052045c2f08f5d081e0d1c0079115101a10bc36586b3086632ac66f897312f639bc42984ad23ba1934325858b0846052c09c84c70836280423783f2886724c44c089ff06e218a438f8c1a885f0ff440b8037077601d418f81170bc2239c00791151036206421786d112f63964498912306e110be3ed8ba2881f0a9c1dd88e707fa045c2f08075063e205c01b800f222a202c404866b1d7219c4309860f15da039c286840f174617c42948a8b01be10ae151806e881f1b4447a8e590dbe269c7708b088803067449842a787fa01d41cb80f90776239c08b85e1063e205c01b800f222a206c40c86330fb62e8c72c86d1224625ec15343bb90322e9431988190775045e01b8b9503d60ff40078037173e205c0148819173212dc88a807510361f6c5cb86d11472396408b8b070f52000a1fec129164628e483443f3930624cc36e86db055e03ec1f5c3eb0c510bae27b82eb11dd0f5621a8e4c86030c045c543bb94722bc20b8c39302e224cc01943b9855e052a1dac25b02950a261448bae822b003c40b8037222a01d40148b8917222c7c5748397076a2d8423c83b11c1a10dc08a87a2876b01d41cb86d1001e205c01b9115005212dc72c800316090ec65198b9105c22c7a023cbbd176a2e7c59686d10bc21382022c045008d0eb6022840e8007000c2f240c78006011406343a5808a000c34b4195800606521d1c003008a252a1cdc04500061c121c5c003008a19021c1c0450006153a1bac003008a1aa21b9c0450006143a009c045002505fe022800302fd0b86001804505c100660228003003103fe02280fe86df000c6b3428b80060a2a019c003008a00ca1b2c045000613d208cc003008a04621a2c0450006188a189c04500061ef2185c003008a3d0a0b8c045000605c217ac003008a2912179c0031f3d0bbe02280031ea50bae00188a885bf000c45142c1808a000c76442b98006229a157c003113d0a7e001804517f10a36001804511a1096e02280031199085e0018045115d020600180450101079e02288ac83ab0114464405b808a016a0cfc0451189055e02288a48297011446040d380060114146407997aa1e4a01bc81900ae206c406880b1012052c157815701a600dc335860f0c261464075808900de0a8c108829f235500de40c82b902ae00dc40b802900ea015c3ed880d16a6052c15790351036034c4b59283033e2e1c5c58b8915d22c140ea80791375067e40c82b902ae00dc40b802900ea015c3ed880d16a6052c157903501a64a0c0cf8aed15de2bc456e86a71376435c03cc7af00f21aca01bc151006d067e03a80f91032205c01480570fb60ae4406815716a6052c15790351036034c4b5928308f218cc5d28ba31612448c4dd83730f5e24c403c8cab1bc1034e40c805702960abc0ab903505722034404877507b220e40698a6b225e4ae435586c5042e11ac16483650fca3034306907081a7206402b8157102e0ae40a582af206a00a440d880d16a64a0c41d87db00ea202c404860f0c261464075808900de0a8c19785c70852375c35983ef08461ebc114832701a6096c50089ff1266368449f837507fa04e46a786a1006e0e745748aef15e21b44394862703b5055e00788191036015c15c81e705821dd41b7928302ae2ff4001804500ea205c014819f14762e1c00c8aec833f0114001843700ea205c014847910761f6c2fc881910160b7c5198ae905c2070c0cf42df808a000c41d831f19a218cc50089ff142e2bbc5788927126632ac3d387a9006639bc39b88c085831dd458f8b2306de41a20f3c81900ae0b04897814b102e1a2404e86b3054a29ac33582b90052206c406880b101243bc0f39023181a1ebc5ea885b0cae196c12a918b0846275469c89eb08de032406f8abb25050b06405881900ae184c15c814b102e2034007809d0d6601e45ea815923ee1cd215cc81900ae0abc40b880d101604a472c809d0d66454415c86130e1a28e47a342b98296206402b82af0252205c72c809d0d66454440689af0f0a123400a857b10120992157c80b0d0e335a0a9c0d50f29052e40c80570fb6021c0a5415196ca16bc5b0414b8ede003c436881900ae1f6c03a88170052206c406880b177a46c45da921b10ca27fc0a58b2d033a2c4c1b7928282972d4c94140799032015c406880b101210cc8778a15231a054c38681850f0d01d640d8075001e2d1203ac81b166e399440b80291016202441d82b9167602f41608b3d010e1b4403a807916720bbc338814b0aba294c325898d12e6257c47b89ff13ee33e460d885307e61ebc35990ef152617120a5c04510362cec03c8b390ce20bbc03a8e6505822cf43688087102e00a405e883b166e288c40481510d66079c15282ab002a06340a5879300de1ebc2c28c1b0cca28044ff88f712e619343d480b302d245920a5c07510360ae4160808702a21acc0f382ab002a0ab41528b3b00f22ce43388817005220ec406814b055e214c211841b05e62ccc21b8b1701d60b92157c81b167601e459c867105de205c01482b9101a202c4f78c8512b6131c0c48ed683cf20243cc415190362cec03c8b390ce20b040438817005202f440490d7166639643cc881700522034404809d01aa) (ReplayFast.packedGroup 6 0x111c32a82c509ca137c03f8adb07be360c53b407f834e06c4350807f0eb23fc203fc89b00be17b457c8e4f0aa62f1c822865c80eb123c02881590bda15f40b68fe5225e0a9432a405182b201d4965805f0686406c2478051054a05ac167849f00fe035c404879501fa07d4398882281fb01440ac807525960a946a7805f0686406c247816b01ae20243ca87af00fe1a2421181af08de19ac2f680c901be017c9418abb1e9d035e0ac80751a9e1a241a192cb2036123c02f807f113a0144152816b059a17b433488150dd61e2c1f3407f82b201d46a786892596017c1a1901b091e0144152816b089a108c24f81af08de19ac2f680370052256406480cb01be4a0c41d885313de321443480bd02a20ec46878cd1164501d602883430bda06cc0d88f9d01ae05b2028c5ed0686024427881b31f3a0564741400b82b217b4028800b00ea0d0c03f901b0842202489792cb02da06c406b869f03ca080a06bc1590836406c2ba8e4b029a01ba03ac075181a121c152912e80eb1484373801f00a2002c0ac808f0ada0cd438387551dcd01460ac808f0bda00dc4de8051225e4b2c0b681b300ea185c03f85710afa01bc15881851efd01fe4de89cb0d3d01d62f6852113964612028c03702b217b402885210686272c1c0901a80a317b401b89bd02b2014480d8811066a1c1c3b58ee680a317b40d9876900a1002e2f6800b0c2a05640d992cb035e17b460b852106863324064400b82b206cc6a785ed0c1a002c028c0910e0e37f437384f0808f1b9c37489e0808b135c0ad8666806b0cbc82782a502b62ee2018cba9171e468c351805f173900ae329864f05e619cc0cf40199dfe2c446da8b42801b003c0068f2d001e003440c8bab008a00dc40b802900a2445403a8b6f19a2280401587db008d00360228051006e01d440b80291032006451d8b95174a2d942f08479001a00ac0b88b22801b205c01b8ef7001e4454028802900ea00645b28cbf13fe25cc6558a01126601145ca85e110322e9451d800d10362034405880906f21a540198de110a619343258b23084604e42ae83db11f2106c4b3841f1de60d8425982c703ca03744c5806f0a2e42ec2854019808a014400c80310c562d7a018c03700a2003c00c89b110322da40068817222a01d4014881b101600ac58d831f0fb600d45b38b01040a0e543a38ae3033a065415e85f4803300340228817001e014401b911500ea00a440d881908f2354c50089ff1b4232ac00c802b006219c46a88a1f164e1f6c01a8b2515f612241d640318056205c0078037222a01d4014880b146e2c846a888f105c100ae006800f006e20344058114803301d440b8029008a354c4ff8cab001e00dc88a8ef706f2435c4298d51087210ec0f58817001e014401b911513fe32ac1bc885308461acc0828973140225f400681131dee206c406864d0c9604e42c5841b12ce12cc0c68019028a23b447788df03ce035c0158ce0803300dc0078379020a27fc0228817222a01d440c832b01f625ec31583eb16f500368ca881700a2003c941804500ea00a4018800d0c6628ec591801916c900c640b8051001e4a0c0228037222a3bdc03a8029103220245758ae515e22bb450b85e108f2354c33889ff195625cc3ed864d0c962bbc2ae86d10f521e7483390d710a625a43d3832b08761e4c0a58bd511d206340a2400d808a205c03a803700a201fc2f080f9001e445477b80291032202c40487db01fa003433586710c26183c5d28b6501d6146429186d108f232fc1ce808900de076c50082110d6624cc01889ea81fb18cc5d1407f8c662e52006c0f90bc218cc51d8ba516ca2e8c23c8cbf0da21e743d387a9140227fc8338983195625cc194832b0c52214c32585310a5e10ec0064045902e003c0288037222a3bdc03a8029103228cc5c38b851716243c5b08b9108f232fc4ff8a05140e32ac4cf88b701fa2ba41ce81c31d8a465426184bf0b9a0bfc15e843b0fb61dbc5c480450f4e247c0ab87f312ee1ebc2e789bb00fd03f60078b91102e00dc88a805116c2243c77b802900ea32fc4ff8cab1aa22c7c406880b01fa045641580e90cb103f60078b91102e00dc88a805116c2243c77b802900ea32fc4ff8cab1aa22c7c1ed8973140225f45c2881b101a04145b98cb910a6193435984230272106c4b3841f1de60d8425980cb058e07940d781a50c0e371c71a850d13b20352028ca3900a203f40948b1e81fb0144574800f1722205c5c38037121e20645c58b85222a01d41a3839701fa32ac31c84ad16e61f6c08a40fd9cb2014440c8b8b102e00a401b800f222a2e4477b89ff10ca01d43d7880910c62e343ca831f068e243c25b8b0513c61aec5c482050bea10f40ca4051801e03f40288a3915ed0146007805081fb0ff440b80371dee0eec03a831f0052045c2f08f5d054e239c0079115104a103c1f9827101fa03ec217886505ce34543d7828d117e0c3c01287db00ea202c51c8add15de1f9c0ce8904885f28044ff88f7195625cc53186dd10a6192c15c843f087a162c0cf43f387fa205c01b8ef7077601d418f8029022e17847ae840f07e60e5428885e100ea0c7c40b8037001e4454014880d0d961acc1f5897b124223dc4ff895f13ea384a1f5c5e1102e00dc77b802907d626044ff87190c510fae2f08817006e003c88a8ef700ea))) (q (ReplayFast.packedGroup 6 0xd1c05a828507ba2d8418a828103ee0b1c10591270a8a2e3471287af0f8e253c5c990e508f2210c0978867034a0684500841d124e355c5a640b58a320e6404f8243047e08a43b0804d030e036c00a8b6121ca04bc0db81a101920d0c5a682791ab100fe59b820917160c7c1cc8773009a1464291809f016a01bc18a81f30c26037c0f6823f0dde00fa0f9c523166e0c7c1cc80b500de0c541048b8b170e048c3b9804d0a32027c13381f3170a0ca45b083610a860c1c1a98923190a33f45c98381911632da183c31f0846308c5c980fd10b208a4183436196c22cdc1cc8347104a1fcc2ac87af0e5e1f1c3df872d0e6620545c984e907d20d0c0fb8b4d084a12a20c3c53d030d0ca606d85d30d91099e3358315063e0d1c5c881db00be2e4c4e483b1045a2d84211842d012e37ac5a6823f148102d66d680e7170a263c335869303062e4473e883f045a10dc05a4209863e0e6409187730a462e243a2820900de039c4c7869303062e4473e8e93016b0f745b04025966e0c7c1cc81231712027c30a80cb035200943b9804d1fa639fc28280b52105009659b831f0732048c5c4809f0c2a032c0d4804d0c1e2a4c0128fd30ab6166c037831504121d145c5853b074222c2104c315009a0e6418f8827182a277c4ee842319be300c1aa81f71bd60a045b08229086e31745c88c23172506a6582819d8e9608146474025813e18540658b37063e0e640918b8902261d0c3b98759160a2e2c1808231040a06745718c5f120a24c44d98e5f04ce304454f8dab004a066c2d88328825706840d481348247027c061c527041237b2017c82517a6027c53b8113005e090453980c30a4e07143b2861522422f9413088110dd204ac09181dc81872c145c480c31a9a2d848fc89df19be27cc5a690410676277464289df12e6337c4d48b89040a1d2c1d7809f170e2e4c1b08831180a2e2c1808ee11f1e1434402860f0f6619ac42a8373898e2e121b0cb9313be337c4d48b89040a1d2c1d7809f171a089c3808f8f0a1a201430787b30cd62e1477b88ca81872e24102874b075e027c5198b87172202b44138b4d13be279419d89a91956337c484879d01862e346028b8b06021ea47708f8f0ffe0c8c1928e6f06e630da061c43706b240441a880cb0e021ffc28680c28483417c807816d018203a4414812d13fa18540c482110a4601ba017c773005d01561e5813317f6015496a402f86c220945e9809f14ee00bc1204361904a29dc5e980e7067a060c4c74241809a0f2c165801504820a1403785230ab6166c307402f904a29dc02683cb17a6262c083838f17ce04d40998b8b04c208a411e81c901d22e2406f8b6114e614641d5802f0aad0b5608389ce859701341e5836100de39fc28c8285047a4b5416a428585060b2c14243618a4617442ad435d9dde089413681a702690cf61e58e7c800f1bcc003421b912200346508d8904362a8a021c76f1172010a197c00d105d0b76102831f072a0d4466f87a9032909ee00683c91982122c13d914a828f0cd41b1836101aa2ee40b580ef02f2006c00e80dc80872e5402180cf801a0dfa021c029104a051c5cf832f16420cf45b18043172e033c5838a3716720b741cd433d801a34b41e78876865f003469683db10ed033e0678aeb06570f8c17e4329917e0a32187c00d21c50bf60068e3885af321466842bba236219a021c2bb0086226c5b140438576010c4478028857b00343b48e071a060982021c4b7001a28dc430800f222a2e7c15e8b0705fa1d8c18782d700862c84194871716710ca6817838b10ce08a43d7905a85af2e64785876305fa0af4583800f173e003410e909305ae2c82187c71705b90c263b4826085fb033c57542d7896e28dc59c82dd04620e2a15ec00f173e12dc0068a371c862bac2b38b210752356c59c82dd063e0b841c180cb0bd60bf20d8c4a1119e17242d98453036206b453a42bb801a33a2158c2d706850a9e049808f04d909962fb86c082170cf408542618a4e16e210ec3db02d9080e567910683eb11cc1d240058eda00120c2c0e91b2a21540c241eb84c2057a0f2c23101f9076e03689b8837b0ccc3f4418587ae45d20b6c0e9043a391c0af414da0d22c7a07ccaed170e2cec07c8538825303a41eb804d20be44b409941258dda3cda08bc6910a46240202ec81300b901d63d78074822b3b142c385a302ae046207eccfd1b4a406206bc4a7057501d64108308806f0cec07e80148017023c0ac800b00a2007c08a8037066a15b40d98d4f25961a243438dc301d2049201bc0510bda00dc344835d02d900de08a807500a2007c0058159011e17b402f80d7006e045c0d990f10ada0c74043851900e104960439282822f056408a80d700be00dc03a800b00a2007c04885ed0cd2321c284921114fe0c74043807180522f0c8d88b2d250617745b78b45176a01c41c98a010c2a249c06583551c86288206bc0d7022b01442f6857d0de209940b640fd893e15b206bc00b2392021c8df407f901a204429d8eca80eb014400f8159091e0e3403a807f01ae07240de40d7891e0e340ac807f1a9e1a1c32a92cb058a01d404885ed0cd2321c2238051003e06d426f81bd024a185203fc07500a2007c0ac85ed00fe2734307407f80a2007c03a90f1034e123c0ac808f0ada2034408838d00161a24897868b0d0e) (q (ReplayFast.packedGroup 6 0x1d84060c5d50ab502b605685d10b3d02b6388801f0a821dcc7e94051804e0094318882517a62c24002802f14e629dc291806f01ce0144056804d018204cc09791cf079606dc0bb8b6516762d4401189531ab1030642780c1036e072c093817716ca47841d58b5111fe008c17f8cf481830cf473e918902220f740c581af1312119a056c0e7014101464128a7717a6009c291806f01ce058c01286311612001404d8ba3005e29cc02880a182be184a02ac2571b0e1f143ca4051845218c48028a3b03a608fc11e8ba516761d14368831f07321ea43d3814b06de201c46c8937136e0dc43108cfe804f00943188b0900aa46fc4128bd3000a026c264877300a201b44128a77009a028487e8fd3004e1562050c82517a6028470c815e814320945e98005052e209453b8bd31c32037c4128bd3000a184a028c06d000a209453b804d17a617b451380a100a23bbc7484051904a2f4c53b800500da289c05080550bda00bc494857d062a16d406f820b0a6618146f5805108cd02862f680a11252160464385011fa502860268e7f1dde09dc3304055904a2f4c0028a77009a01542f68a2704d6071c28c80df014209dc4948eef0cc1028637982a30852215c95c88b50fca13e204fc47520cd015641280250c6201545b28bd3000a026c5d18a770142027c5d340a180da217c164887502be183c309851901bd027e01780250c622e5480385e10da6027c500882500da00943188c1910be3d3c77b914d105a2d4204fc06d11ee453c3d64055800a117442f4005804a18c44128bd314ee01541ee83cb1676027c0508689172a401c2f08005174600bc539831f16ca02b447a89dd24961d0c3a28ba5062a0e0405acf4f1dee2b5a056c06d0d9e1b443698ba5174e1d8402681870f7e1e4c52990fd1fa50286012863116ca19ac412802f14e646fc0ed900500be35447a789ef08f23834642861e813f20940178a73004a18c453b805507962cec18f83dd16ca0e443358bd3225e36545ca91bf0bc2401c21b8d51129a17d44fa874311ee1b3c37c8be5174501564128a77009a2f4c01f805500de148c2cd87730ab5015604f882514ee01343b98055030e036a02ac0250c62027c4128a770ee644245d1804d015a0b1c0fb809704522f4c01f802f14e62e9436887451a9a46fc0ed80a10a1a1464306870100aa04cc4d38b3b023a03d486c40a1809a3f4c73f8541181a031204fc82517a629dc01f804d005e29cc012863116ca0eac5fd80cb0c16183404f80a1026a073c0d2812b0ee602b47e98219058e082c1678ba3083a22c43d68b510a7610945d28745182902864128a77009a2f4c01f8bfb0c1a027c06580250c622d9433580a1015b1dcc18a8286814303d4412802f14e60eac012863114ee2f4c0fb82c7059e02848df8d23145602b41aa831d083e1eb2056cd23172a1784491897f0ee6308c7e98ef7148502861d590051a11027e412802f14e600943188b65075619ac5e9912f1b2a01bc5ca91bf0b36401c21b894d0e86156a01fc0e7030639f2017c0250c62209453b8bd3005e2c2401cc04d07ae03cc05a8128805f20945e98a7701d20304012863104b200bc807812d048205b44fe85ed007218640f581e9018a46fa01cc0250c6220945e98a7704b200bc12085ed201e05b42f7880f01d204b406a80c10fd2148c231809f237d00be4128bd314ee03a406080250c6200e4017905f0b6a1864407815f0bde149c291803f114246fa01fcb95200e09645ef827f007e035404fca8b018900fe4ee8c0313be24fc59d83672332108c09882b316a208a41938a18805f209453b803917a603a406080250c6200bc5f18615101e07ac0af91bf007e02845d1403f972a401c335825917be1d2c4a68423042a0d9a017c66b004a18c44128a77007209645ef8bd301d2030428685270a4614645d1874b005e46fc23181c71b2a0d9c16381f7187e1b3c3698a8b174d00be5d1874b04b2401413f894d13be108c06289a906ce07dc06a87011dc21b3c45a8ba4804b209453b8bd3013e00bc0128a7320be030401c80e90c2a19ac5b0850d0a4e148c28c8b89007e2e440728b0523f202b44ef81f7195646644eb40e5809a0f5c05ac0e5081502b65c48b3716c20e7c12c874b04fe277c4d48cab0e0232e43678301044e2d3461c904f2092466406a8a86807f2e2404f80e90c2a143482f8463038e36541b3921903ee0b1c58291f90e96277c4d487010d9e2a2c1134025966e027c1a3831f0732048c5c4803f160a06a43a5820501961ad40568b91038e00944c78f911b2a1b3c1138c01169a0274212888d16c102b60898b37170e0c7c1cc8123007e2c145c481a9016a09fc4ee8c8513be25cc3a582050d6a108c065809f015a1e7421b8b4d171a2d8437587bf092200944c78f9121de2e4c28c866b225e20041a18372816b2e245c583010462066a01fc025016a032c01f40b58ee6143459b839902462e2408980b517160c043a2882713be26a438081f7007e263c1a7866b033608a46b883151b2a44bc5c88b85107e25320cdc3990e8a209c4ee8c0313ca26dc18f872519060db454f8e6d0b62066c2fd88e3051902d604f86130ec219ac0268523166e02d40378d95225e060c5c88b851cfa092441f83dd01ea2d847068dff1726061c237881d0f8e089444340b58ec2013428c8b370246) (ReplayFast.packedGroup 6 0x17c01480350d663c9c0258111008e017c04e80570bda0034651404b82a2017c01480350d6611d4006804b235e018c4ff80230f3a0744804919c80973c9c02f8029006a1acc023c9b50236074201ac05f005220ec0738151001a1a84086800b0bda00d408881232422011c3f0909300d2012c6c284b503de170c334815b0dce4a4a025c00d02a2039c02f80291076043401a804702461f84849800b129e012c0954069821a17b40058a1d21ee19a42e182ec808f0434006815100be00a441d80350186017c0068151005220ec08680350246011c2f686a12126012c09383c30a8e01a457c812b1dda061c0ad84fe825709840434127801a20d2023c10d0bda484419d81110016017c014800d0d421dc41e6830f096a049c50e8389081210540239292824f17b433492cb0b6e3af2091c00d02a2017c014883b021a00d42f68123235e1d5c00680871b9231ea091c05f0052054405e8479001a20ec0868035022217b400580630f3a46743b189bd0246087419a92a5021e1b9c347873c824702f40a8800d03a2048c817883507c6047201ac5ed00161a8412e8bd512b201b41528441149e284c3cb803502b619ac2bd81d12036354400a846f13ea27ec49980bd07ee343c07a8b56824702f40a88479140224cc07c80c50672197c574411d961203145824111974e03145c640e78ede0cba062c6a70d4600a402f804281871d8c04340c189ce0f8c49640b5893608e2053c7c108b221e443f409b87a60da2028c0e7022100be1e2833f048a4232013c2c71b290096412802f14e600140128631147629dc5e78bd3004e13ac28c85ef00a62e8c30a80cb040a1d2c1d7827f0136277c4018323064a26a438082af0b1e25840244027804e19ac412802f14e600141d780250c6229dc5e980510ffe0c7440187ad00a62e8c3a58205016a1a4c053815f116209fc286907e816b0014412802f14e600943188ba3040a1d2c1d78a3b14ee044c8df894d04fe10fc21e84370f4e27940ea81571212247c45e8376814f1a446ca8689229a058426e40538a4e08346f64051804e0014412802f14e600943188bd300a601445d380a7237e1e745d185271a5e37b2053c3af0d122e542f09007014e18544078ded17461b4c47a89dd1f9d029e286852717461d2c10286d303bd01460138005104a00bc53980250c6229dc5e980a70d2236543448d4d00a22e545b2815f0bc2401c458850d0a4e2e8c3a58205016a1b3c0ef40b5972a30045458b51059228946118bac814f009c0028825005e29cc012863114ee2f3c5e991bf0182057c05380c31745029e05383af1476044c05a8205075e0d541a88173087a036447087a703cd03061d786f31bda2e8c10280b506a229442118b5113ce3904557817d0cb62b1a05accdf13be3f3a029c825005e29cc00280250c6229dc5e980cb00a6037a028c6911b2a1a241518874804f209453b8bd3004e037c4128bd3019600140178a73004a18c40288b3b063e014e029809b1bda2e8a04dc3af0339014e1d782590d9e203c37486ef174644ec1028f9080a320940178a73000a0ebc12c80250c6229dc5e9805300a22e943a4882713be26a4060809b101e1ba405a40c190162f6c05ac60f216e2e8a04dc825005e29cc00283af004a18c453b825917a6014c0288ba50e92032c04d87ad16a23054216842310be46fa04dc0250c6220945e980530136017c5ca9007005e29cc00283af14ee09640288ba50e92209c4ef8cdf1956032c2508c19244646fc728842306b2214c1028ded1ca9026e412802f14e600141d780250c6229dc12c8051174a1d2441389dd190a27944db8bd31e9e02743418b51013611bc91182291ad62e9c2028f2b1bda1ebc30e8d011745026e341806310ce3c3c5d340518dde20841259223226a028c964920c804f20940178a73000a0ebc12c80250c6229dc5e986190242149c2918ba3040a009c3fd88030da21b4c5d28ba70f7e1d6413f89df13ba337c6428c032022108c2a2805100a6208401d8fab0a8612f2028c825000a09640128631174a2e9c3ac87bf005e29cc1d78b3b00a23d3c04e8e2f204e2d44189834314520ab4237824f0f261e1487e869880a31d6440e870b0145009e0028825005e29cc012863117a618642938ba3040a1d2c2868d28800b009c4128bd3004a18c4584800500a2026c0628c19237d009e0128631104a2f4c53b8b09000a01440608523004e01bc04d8ba3174e14340738111005e29cc5b283ab1b5a2e5480385e10a321b4c08e80b5167504864078612823b1dcc04d8ba3009a0f2c029813317d64b545d2823d0e8a0a0c41381f720fd03060128631104a2f4c5848005004e29dc026861901ce01bc056c773018101460128631104a2f4c584800514ee013405680510c1e1dcc2814051804a18c44128bd31612009c53b852300de039c028811187ba0482028c0250c62209453b8051237e2f4c013852300de36b45ca80e71612001404d8ba3015a2e94368802f10be30648a681811e9e1eb45a8833d1d7e419a056c82517a601448df8027004a18c45848005005e29dc3b080ad0a4601bc07386131016057c079c23f11ad02b63758761009a1864307855b01ce057c037885f047e164c557885709e6119426c828080a3009c0128631104a2f4c584800514ee0134028861901ce01bc24b80ad174a)))) (q (q (ReplayFast.packedGroup 6 0x3c5a282630d763efc33e40c5886e17d42ef8359100a0c8c326864b0cca059c2d680c480d326b44278017166a033c599800d1c862bf40898b3d04c62d1c696839107b629640968437040a27d44f785f51356249c4c18da1190a1dbc04383590196035c14487bf0dd601a206bcb47167623941928805040a044c511854b0e8e3b8469580ff0a1a05fc30a84ed1e0618a459b40b7912e04ac5ac805f173a108c5b68ba90cd6365415a82cd05920b3c05b8cb31b262eec06b8bc10db204cc098811f002a06345c785e116560c844268a4b0a9a23dc4af82c11e8207d43254133986a362a098c89719663f0c8288b4300be2e744268b2b16da2ecc0988b11179a08a47dd851e82633e9416d40d78f82442c3ca40b79b2a0b2416688970256108c02f80d7184a02dc3e082030f2a14246a240d7903e035c61a8c1e816f2f04237866b16b22db48288c25016e00540d98cf302622eec36c8b2b16b20c8402f8b9d109a292c47b8031058104c602f83c6816f2d0c237805f173a213459587cf0fe21dcc3b2875916222ecc7ab8bbb016e175c0fd412b9e463062093c4a5094600543e6812b183e17040938796825720243ca8127880e216208dc00b0c0a2f5422080de822b0b2c43d801481f320ec07e88dd11d6405c4fb899f13de256c4fa892710d211f41738437018a0024191814506a60d4432780d903fa0452062d01713de256c41d886908fa0b9c21b80fd051a23ac179864d00c60312008c5ab0c26004430a40c5845a029619281448007000c5b040118b3a1a6c0be8c44800700346968b6500060f3c0524003802e2d7c4d68b6900522d9406280110d660034696839110761dbc1a38b33063e03e458083e502364a5c795815f17b2000c3a38b668237005c5af89ad005220ec5b48a0113fe24cc6d08a6700a62d9a07cc00d1c860292008c02910760d1c00683f1013a004460e89ff095d03de19d800b0bda00344ac8bd508d23ab407c912e80072da4014811b0d6620ec580801716be03dc0848b6705ba10f40014109801a1d8c5ec40f7805200d41df4003872a1b440014075855a39045948874809f11e4170804f02e1019637786ed01ba0c4202bc00d0792122c13d8389070e11245158e4b13f6094200bc057221e021c02b8017111e003469a87c1110206cc0848d350b761704006888f0f82220463287930f2e30d437982c5220a086c111401794f6005c0958a3916c1005e0328075024e015c02f8043107e176c07b867b0c562cdc58f8301002d01960958b1f00ea2cdc18f8127171629ec02b805f008620fc2ed80f70cf600340328b611aa227d447b86d91c8603445c64065801a0192095c62b01ed049e70b805681e3223c659407580ae223c2fc852a80b3223c0d8854880af01649128059001a3a8407b805900ae18e478d8ade80af016407b867b005204ac02b80430d4a435c359833b109e17e4292812680af016407b80290cf617e402b810d026e1acc04e926b00ea03c2095c5f900b2003478b873e824f1a942ed867b109e405c21b89f513de19944be8c8512b621a417386b10c961934263846f0b5a04e4594825b053e406c4b088eb12de01bc03181630c0e05142778589064a144c78f856881671a94642895b10d20b9c695864d032e0e8a031c0ab02ce051202cc0f7005219ec2fc812b00ae010c352860900b2435c7eb40598c12049c07b812b005217e402b80430d4a176c42785250cf61acc03189f513de27dc642895b133e219443482e7239a192c32691c10b5a065c368829f11ee23ac059814500b20594097c0f50d99018e304812701ee018c09580290bf2015c021884f0cf622ec2118a7b0c560a841ed8146824f033c07b80630bf24654014884f0cf600348298126825b2c5c6a88b328257033c03180f70052213c2fc867b026e049e31582a080c71824031800d1c86049a031c00d1c8603dc0318d3e824f213c2fc8525005203dc33d8fd71aa218e483689ef05ae2ba2068c05f01a103de07b89ad175903de2fc80f700ae42f43b78a3b001a29ec51c87171a5a390c5b28b3b07b62c241ba8b2281ef2e1c3b780f70086465c35b8a3916462d9445c80290b1a11e45f48b3a81ef17e401a805f021a00a409b86b3164603dc4ff88e7024720b45b2411d801e01c60388f2c8223055420d40fd8d620b9c14f40f180ae09bc0784071975601c494040f9854a056c3cb89fb0af6005207ac5a501cf096c42e407186563c6c03840c3801a34b2038c76f00e22e4205bc31f016d01c65a2800d106a0f6c596831f01860e444d689db0bba2dbc5898bb517962eac0738b9f0bda01c45de80b788023042038c00d106a0f6c4d68bcb168a030c4ed8391013a2d6c5898b6f0bba2cb418f8bab01ce2e7c2f691b11dda02dc43680710d8613ec07a834301be1cf2073c1e520ce03f45de8fa10452235a061cf2d038a030c561928281872ef44d68bcb001a2d149418e4320a601947038b13165a2dbc1c88231063e2eac07e8b9f00a6015a05ec57f0f2d01a639c879505e20fb2025c1e304a1011e0068a10806b033c0738035111e3bda01ac05f00961dc402380bd006a1acc0148151061e01a40e880111262254c07c80c50e0501a60258063801a333a025c0350d66011c05e832700be0544014811d013a008402b91af1c3a24c4655893f0bda11d435082d0808f) (q (ReplayFast.packedGroup 6 0x2bc152878f00de161428e82b10c1e30b433587c10a5a1ebc00680a10052011c2f08071107e209443e8a0113fe19944c188f712e60b0c8fd86290c9a1b5c13880fb02d20ee2057c6f1083a1e6462a8a2c8017002c6064083801a3ab419a8b1f007a02c403880570022011c021890f015e20fc3e8808301e102c64188b0f10aa3654152841c815f00a4008800d1d5a0cd402b804707622d84050c9db0fc23cca04cc00d007a015c0468519152502361a18db316b90166408834309fa3fa202bc05700b20d0c4088405054a057c03fc79317ea15cc549806e80b3101402b82a5013200f402c841b080a057c02b82a5031201bc2ce861500ae0aac03f8015001a00f4202800b054a365402c841b02be3ab44e880b90e6a2a8c04686bd0369023600684d309b620ca03fc00d007a101402b82a51b2a016420d818900de057c7568011012201fc4e880cf0e6901fe0af808d0191016602b800d080a057c75682a5029e02ec0378aa7001a101453f8ead008b02ec090400b85560a94005825d225e00542e088d3008a105c6d44057807a1014006805700b22044669834280b33ab40ad842080af00f4202800d00ae016475680bb0841016602c840502be20441a18a2d0f35016602b803d00fe10144818795209e45348a888110de202ec39a405780b2015c03fc5970f2d015e01e805914aa015a02cc4050141015e202815f001a015c5ae8bf50c29015e01e806f1022327c34d8120807b00440068057082610540d58ead007a056c05d8a7f019e02c4090805910921a4404580bc80b3015c20a803d001a104c75680bb14fe00440d580cf016204840a7815b00b202bc34d4059819e004402b8415001a104c756803d02be056c05d81ab01621e5c2bf8a530b2e185a01ec00d00ae104c756841512b21bcc2f6803d158d015e006805900fe015c4ac82ad13ce21d45a08129001e2ca203cc2ad048d015e007800d00ae3ab420886f10f32015c0af80590ae613f454b4057819e057c03f8059001a0d0c5ae80790f22107c0078057165215fc2e08d3480f3035c44780d7094a128c00a80bf001a057c1a180cf00fe004443f85bb00f2107c15280df0192043c62b822281bf003406f87d481e3343c0014079817e01e206bc0bf00ae1f8c6ca885f00f3101c3cb4057819e0044006815f16ba1bac367807f00b211bc0388057008600a442280351386035c338814d1aa2000a02bc34302be004406f80570192076c0d780790b7902fe006815f16ba1b3c1a180cf00fe016423780110f5e1e34058841f094a06bc85684230052037c0078071008621144e18671157502360af810f154e015a03fc00d066a3ab403f844524aa279c05f89d080ff0234038800d066a3ab4008807f101e057c4f3904f123602c40488aaf0b2a164c01085410ede154203fc00d066a3ab40088959254a36bc4e880c9035e01fc0588797054a101c17240b18e2640ca03fc7911772413c2cb85950c2d016600685ed12b201642f68129016215ec343912f0cd24544152812b083e204474640598016017c2378011011612cc81980591a9e002c136405980be00a400685ed12b201fc038883b0cd611040f8842310a627bc642803510d1004602c801101ee03c468180110676016400685ed102a0314371830881e3003470380c5801e021c0384079831211b202bc15f15a5004608e80110792040400880790676003463580871136015a008c0c5010e016400885231e4a213c02c800d1a5a1dbc1e78d03088620ba008c0591e4a213c536880f001a0cec3b78d2d1e4e424c6818011093e12745ea80150ba615643f990fd06fa0c6a062c079057a016203cc079038a016203cc05902de021a02cd195079e37e41e7800d021a01640b98f270676077408392d50de22054283807880b3031425080f100b103161f8810d1e4e003c0388017005213440828b7d160628bc021800d06f22ddc07c80c51d422c7207cc01716be403404340c5907e405c21b83a713de1994642895b0f6a03e4326864b018a03f409e856503f20b7a0b9c5f71ff905c60dd847d097d05b63598b5882cb00a45e441638aca15841dc41619b2a026202ac05505ee204420c415182ae41e20a4c0e92431051e0a38880824f1f044458c23024e22048a681479012313c3c94135864a0ae2098c6f10f2501ce0398792825b390472581ad02f6006a04cc15f052e026204ac43707160c7c04a412b85f606cc2e4801480e70aac1528175002a15bc75d8072825312342f9411f8f4e055a025c3bd0666124c26f81cd0346023c54783851042012a084c0e906190396072812880a3014408481158ee60452084c1c905a9010e0218025173903fe1a08a5e81af27d44f78933190a21a411b409982be183c309852301c201ba03fc68901ae0d0c3ee406186321efc4d183d100fe0182023c04701322b8206bc689090d011e3b782b7001a011c41a4069802e0472023c00f168a035c07f866b00d20f8459983db162e10dc131885313de321402f8b470bda0f8c04e86b30212011c08dc0350cf903fe2f68dad0c26183c0078b4501fe17c4294814881ff017c1f183db010e046c04e8b30818b21146a88bf70189035e0078b4506562bf459c8263001a288c559883511722ccc1c883db168e2c5c59d86bf0ce204b44fa89ef124e32144ad80c501ae081459e40d783ee) (ReplayFast.packedGroup 6 0x1bac051407580062d0c2f385e90bb6201452584b7081a2cac828866d1bee0a2c0ff820703860bcc3e54073800601c4041802517662db40398bbb0da2017c0218b8f0bc21f040548893006a01d4107808512423ecc4af80650aba174c49780a70f2e1fe400a4075800601c4041802517662db40398bbb0da2017c0218b8f0bc200c43e080a916862f1c7788035155601d44048b2b0f260c7c2ae892112be192a042c00300e2020c0128bb316da01cc5dd86d100be010c5c785e10f8202a44498035041e24844af80650aba029c1538de681071f04093888b10ae308c042845d0106117a042c88b10ae021409387c100be062423282cd059204cc3ca86f11a8a1e5a042c88b024e1f04693885910ae118c041c1470b2e441a03cc55d0c9d01d63e08aab101210140228ca080e7224c3e0881d0662172c6b4826c80e3000c53b80698006014c5e940658006017c0218b8f0bc200c401a8bc71de2192a031c3cb0ee601341ae40598006472202bc4911695013e1928162808f0d0c088404580e61e5201ac003006a010c41f8f58806b000c02f803310763d3a019c0031eb100a64228652802f1f3c00a40118006292c5ac8bc1028604fc0b1400d8006052468e4003801a0dfc001400f861600aa001c00f00e226b4014803306563c9c00b801100061acc01a814d008a3be201ec023147900ce4d680170079006e02f8042802f0034750801700660034667800f00e226b401a80030d662104014800307de25ac649801a80670f6c061402b805619bc327401d9022019200bc00f003900460078071006a004450089ad0006011c3594011801e01c400b8b7700662d940088b090766249c00186b30186044c5c38933125a0f0c5918c6103ee27cc5d187ad084e3c12023c1230051004600882fc808b008c4ff4011801e01c40228b8700061acc1e683d900220302022c0450ebe22e2022cb870066044c00186b30052003c0388035024628044ff8933004624b44da8b22807b000c3f64033801e2bb401e8033174a1adc001822b0d6500f61958aec80672bb403887110006003401989311e2e139a019caed00061acc006802316aa2c8a00dc0030d66011c1938e9f180e24748e940119646008c498400b9402031c60d4003819e0044005801b00060472008c00d06fe002c58d800f00e2005c005805716bd002e00586f70079002e005800f00e2021c4128011221e0592008c11d0022011c23c84b7001621b40228a0113fe281c4938933195622dc019805900c60c7c6a8839318e60254335804e80c7002c0438b2300a6053202cc4b7008a2804499803300af002c043801b001a08746678ba08067002c04380170022011c00d810d145e2dec0828033163a00343f5404580360044005886d023500f600580c48037002c00d80c480430c7c145401d804201c200dc1c500d2047400d87570f8e223c14e87ee8037213c4738b5f00160434021886d0022011c0148b7706f233f44ff8cab026e354458e400b801604340218011008e00340078071002e20fc517801b096e3924581803d008a2de400e8b1d227e0c7c1ca8aab00520b7421f843d032a26a45318ee10f4e016c4b14045801e01c400b800b0036392400686e500ae00a402287af0f2a10141528d8d043e1aea02bc00f00e2005c005801b1c92086c0684045801e01c400b800b021a010c41f877709a221944ff8cab12e6005c26886f716ee28bc021810504e500f6005800f00e2005c5bd853f003500760078071002e002c00d8e49021a0cd42228e9924aa03545dc841904d203bc0bc801d158e037200dc00f00e2005c0058b5f145e0434021883f06f2004402383f1020a00d45b9801b163a0c7c6a884370726343c4fa89ef0bea24cc47b895b08ee0764326864b01560bac031401b8016003c0388017021a2ddc5b9863315ce003419a826507b6006c06e803d1c8627f201ec00d1c0d006e005810d020a010c007837900e200d441f803d0846214c4f7895b0c96157400d86f1186100f6005800f00e2005c0868b7716e618cc57383db001a099419a836301ba1bc495285071862006e0078071002e002c5af8b77145e0434021883f06f21ddc008804707e2003401484d1197e28044ff8983195625cc4298d51084610e421d8b1d066a04141328b730c9a192c31981390b162b9c20d896702960f6c25988e912da0d8c0c680dd028a13ac07d85690b5218a2005c011007a015c3d7800b0bae17b4021815f1c9604e400d837b109200a47818aaf108a13542ae8f6b13fd006e01e800b02be392c2f68139025a010c2eb805700e2006c03a87d7155e00a401a883f0f5e15740418652803700f4005815f1c9617b45578e4102f6006c0488a53101e01e404780570022003430c835b06be20d407f872b199e0952005c0570f5e00f4006895900b2002c1a18b5d029e056c0aa878d0e261064022866b084600a477b80850d2219940384085a29a1a6a022c00d12b20164005804516b9002e02c803d001a3ab437884170f3213f40058a551e25002e02c800d1d5a105c378879909fa15cc2ae8959001604e4307804300ae1ebc335869b109200a477b88450c9e020e821886480b3003401e8057011a3ab404c80830c2a147402c806e810700344ac803d00ae0234005804301323ab419a831d0de213ac00880cb010a02c403880350106))) (q (q (ReplayFast.packedGroup 6 0x28c05088430f421e7c36980a70022158c4328a0113fe249c4df878901a619ac339885f1a22079c0ea84230106238448a829500120c8c0eb835106ae0ea406c40d38142158c352884310ca27fc4b980d28023000c042800f02da02a405b81650d4a028c37b805901421e843cf801100e2218c50388b701be210c352886313fe25cc05380e719da05442e78975022e096a073c1c103760ed206fc0a3014e19ac339885f1a2207540ab84230106247c14f847d037605c426080b90609004637b8059001e05b405480b702ca1a9405180a110861e843cf801101be0704073847d042e25e405481650b9e33b2073c0a3015207040b286a510d627fc5028973133e1b3407380a902ca1a9408bc13b017e193206fc0110d4a028c0538157053e11f44358a05133e0462008c6a50146029c335867310be34440ab8423053e063423e81bb129e21ac0148d7680071bdc02c8085001e05b405480b702ca1a9405180a110861e843cf80a70f5e1ed400187b70ef6004406f81170c9e19ac339886910be34440ab8a07084600a414f88b702e1045e05486a512e61cea06fc77b02ca1edc05486a50146210c053847d05ea052c33981c10c9e25cc4cd89ff025d0046050877b016e05943db80030f6a1ebc37b8059010a003c0b680a90d4a028c42187a10f3e029c09c801108de11f466182f5010600a448b814b0ce6070421a8167017e192c4c68991124e22dc6cb82d8802302a40b286a510d228044ff8a05140e249c4b9899f116e0044688866b01a7192c05fc5e10119004635280a3014e020c01483d50022055c74b842310be19ac08c402981060e4405f80b901be02aa008c6a500020f540ab819f053e0bcc0b88d810c95003e05480b702ca028c0a480b702ca028c23a83f101521a9437b80590142210c3d0879f0da6029c49f89730052003c3c18155002219ac323885f08460ffa007c0b702ca028c23a80a90d4a029c050879f0f4200a44df897307e21bdc02c88430da61e240a78291052619ac339800f0056217c0ab84eb02820fd414f80d30b42118c0a28116805325cc49f86a510861ed43db877d0ef604fc3398157053e0504014880508050046326801121b5055640286490805053e3c4864b0526179c007413f90861ed43db877b0c9e050409f83b4829b25cc49f8f41027e3dda069c165014605b423a88430f421e7c36980a9014e020c19080d3029a24fc1fd923b0efa191486d414d82ca028c0b681490151034e23a884301a605264ff821281a70c8449f897307f648ec06982930bce0c2a05bc6f700b2222c0a380851a9a216405b8c18828f17e402f401182da0cb4008401d8dde1bb419983c125aa1c6c371801c80271bc400940018646000200fc805003d0116202804481ff204407f41458c7e160a021c667008504f63308042826f198c021413382b6010a096c687008504ae3458042824f056402141238d12010a090c57b008504762be8042823715d402141118bda010a087c84f006a39ba086c84f006a214a03fc84f006a3542009c5ef00fd00060008012803f1ffc00f400b907a002a082c7a706c9038e338894480c31dcc030403b8eb200ea020c0e3008104064e0816a81b71d8406d40ff8dc60c4207ec06d1b8500be3b0802e81f71f2414d40f98ee621ea07bc6eb076d00e601c805e81e348fc03240efa452059206fc75b19f603764088bea805b3adc01689fe8007000c80940b7800602da06bc00320a1006600180188063000c01840d18006471a035c00300d5033e0018f56818f000c10040c580060b6a061c00323f90306001840c817f000c5eb40bd8006490205dc0031a3902e6001818e8163000c67b40af800629da056c003192102ae0018b108153000c5d440a78006292a051c00316d902860018bc08133000c5a1409580062272047c003178d02360018b8e810b000c5bf408380062caa03ac00315e901ce001882280e3000c5dd406580062eca02fc00317a5015e47282e704b50036001800d17a5007e32586510332437a006c057010601cc03887c1001a009400186f10f2615e42ae801f006a017c0218bc717662eec5c78065011a3bc436885e1131a257c0228a6f11ee27dc18e8d98801b000c02b808300e612dc01a80710f82017c0068075004a2f1c5d98b1116563bc433680851686101440f8577094209441294075800629dc0018259001a017c0218071010601cc02b808f096e00d43e0802517522f1c5d98b8f081a2cac77886d10bc2214c4fa89f911ee22dc190807502da0f2c3b9804d06ba1bfa006c071010601cc3e0800d0073000c01c8a76801b000c19b805f096e00d40128bc71de229dc074800d0846214c4f7895b00ca15743c987970de6048406a82c913fa2adc851400d866e1fa400680d50f2a203c379822103b6417a047c003004a2eea03ac003096e103442989f5124e2cac5dd86d114962d0c828831f1b7e23dc0ff820700ea0bcc0e087ca810b000c25b8035010a2cac5968b1922763c0451a4085800612dc04287df13ea249c459808f1766322c5ac408fa276490a042c003178e2d6c5da815d1625015e0428a290f8227b4375881d00be252405187591d9614ec5378a5321fa0d0c4d1859300ae09d4056408593da1f043758795103a017c0428fd900da43f4765408d8006017c5e38b591de201942cc8cb8810b) (ReplayFast.packedGroup 6 0x37600b8d2a81b7005c2a540d7802e2392067c0170be9032e00b82e68193000c39a40c5802e3caa05ec017032502ee00b88f6816f005c47a40b5802e25ea056c0171c5d029600b8cf8813f005c68a4097802e32fa04ac01719a1024e00b8864811f005c3254077802e21a202dc00301290126001808e808f005c3528c8510d2256c3d387a90ce2016c0458971053e39ac0cb80770165007e00b81e711de067c35286d1003e266c4d989ff1416011c434815103220a7a00fc01712ca1b444d4801f14c625ec024884b05e5007e4b98cdf1352007c1a6834b1fce4172040c003002e1b44041808f014e05b401189b313fe282c023902d01020a7c48a8017085a0c843d4808b021e19fc4f7822d0bea24f40b386c681171ea408f4079809a002c8a8865508360a941a1806f023a04ac0214077802e179c33885690c9d017600b86710165013e00592cd009b04b40274019809a00643df86eb022203ec0528045080a04ac09b80e1044a0322019c0030065016604386eb0f7e014e3ac87950c221fc4174831a805f0f1406e802e806b00d40434047802e1eec17140358f7e011a00bc0350007009400180ed0001005600b8137024e005200cc1110031013640683430a763552020c04104d9000e001805e804f211435785a90c95000e015800280430c8c09a40038006003e012800d801a0002001c07700a6009c001880b0222057c01280a3010601940b6804d011a11d4190809d20ce1b44038876101e5000e01380250106028c029816d084a11d442383210152019405385f90062023404e882d1ee628044ff8075124e24fc05e813900060134833814d02861b4436a80710042026419f8c048007009c04180a302da1094091800f008604dc309812104da089406581a7139e000a00cc11d0031014e03b80531e06057c08885d7101e009c42280250146020c03280551e560ab44ff805d12e62abc57980990aba4b2432981391c95014e03b802500ca009c04180a3011a00c402a8053108a178402c89ff12e6017404c833b0c3620c43358d9510aa19341528139083d017656b86cf015a43bc202816080b3014c42288691e5611bc061833b193e058202ac0250001014e091885f229a013e08d80430017002c0938bd4809b028c0b28083011a05b40678321013d003e088800e804f009444b802708c6215408480ae804f009c0de80ae807f3ab44e88366804f000444b8099014645bc0548165004e03a401f866b0246365442a8185108a33f435280ab140227fc4998973009a05b406286eb0f7e1e5416380bb0eb21452026c335054a03f442d813900f21e5a01fc0e9061a228201bc80b02be017411e810a803720141fc864c803314640924017824204f2005c0f7080a04ca002c39101ae00640278037000a020c18c800b003603bc018805f00a6013401f8773012e040c6f580931bb2022c11d8899059e023c016816d00aa0002005c00501ae002c04780ed016d002e00c80d70632001401b80b502da002c01f877300b2025c08180710fe6361c11d86d90baa02848a880548017001406b8019006e002c01f8070801700dc0348711000a020c027831f011a178441f88f7140227d405a80d7003200dc00b80ef0632029c1c880f1009a1dcc08182871bb202a416981f7056a002c08787a71a56036a05ac005011a035c00c8037009e020c00b80ef0d5a00b200bc319112602d43b9801681ef047409840df890a1eec11a82ba81b707540cf8157122a0a7c14c8e6b140227fc47b82f301b308cc0f040d3804643a2063c8110de204cc20f408b9b0e09f203dc07b0236444c021813d035a022a05bc0050001011e51486eb080a1e4c090811d023604a400a9151008d0246087867f18e901ee37587d300f500fe06d8091007d02963c990ef023601ba002c01904b20012049c0591cc100de027916b006e020a045c015055203da00bc893063238ec745801680f704843c94059812e1dcc18c82f902061f2406d404f804a026201fc7730632024c2e98495020500de1cb8074804f01d401380a88057014c057400180be02bc000805300c9009e319808c8003051c00040098c560232000c6f700b202146a686f700b20214000811102460024007c61302220044007860e802304f45068042801f3ebc6439285026d0026091885f0222335c8a640038106026406b909a80031bdc02c8085014202dc3d0879f0152003c0018009002201ec169801502ca1a94051847b10d627fc4b98085009e281c45b89bf1402249c0b680a110861b4c03a8001014a34442288335159636541638100800301d4169801502da028c04280a1014e031c0458107010600041c880b9070a02ac046823d0bc236f401b40118152059435280a308f621ac4ff8973140e22dc4df8a01124e05b404288430da6029c048807b00ea009c045808300020e4405c80ab022a115401f885e8003249c369800107aa079c0cf88ef05e600ac008408b867611443f4402780ea02140b2808b014a344422883351596009c82a40a581321a9405180a70106035c56b800107aa0bcc0cf407b822602ba027c1650d4a11ec43589ff137e25cc500816d0142210c053866b0ce634440f3819f010623bc33986d30022190c7fb802b809e23da008c07b0f120a3c179802b014a23da004c0030dee0164042800f02da02a405b81650d4a)) (q (ReplayFast.packedGroup 6 0x2c001c025001a017c0128003019a0002001c05f004a0024003800500e2000401c8025006601940b280ab011a00a40548671015e0044001803b0f5e108c5244003804a02ac0148065005a004401d80350046000a008c0250032028c0b28391003e026406180951b460eb2004c05f004a001c046801700ea18cc0544007804a00640198005014605b40b28475084e01c403280a900be00e405587a901b6001c03a825f23de070c1d9895301da32ac2c88344800f00cc012816d02ca02a407181110062435c3358044800b001402f8047015d001602f802502ca001405486a50072001c05f806a800f009401980ab02da059405486a50ce201c403286d1000e01d4028808d0846178464089f513de02ec642895b00360292003c02500660064032874702da1a9433886d10012024c33287a90f4e28044ff84311b4225cc0cf822f18ce1c841798027000d0026012803302da1a9433887b90f76001e0128033003201943d487a7000e27fc5028cab133e3d2c03e8052800f00cc00c87a70f5240b403b80b3020a0bbc4fb81bf1995001601280a9000e0024008800500a900460128009022200a4027804d000100260128009013205b4054806502ca01c401c80ab0e8e08c40468031124a01ac50089331b42439c3138cfe8013017c00a802500ca0444015802f006e008401e80a1001220240088041008601bc06a831715e6012a008c111025a004201ec79d00650086088803d008a04b40204015805e005200cc025014d00160888029004200640398063000a035401f405381160a7a00cc0210032035402940638052044440a403f8de6031a002c03f000900e601c800480c30184002404b8096001202ec09b0009015e072800480a7261c0024051837a0012027c3d10009012607f8004808f4a6c0024045a0be0012021c8710009010615f8004807b46f4002403b9052001201bcee5000900d64fe8004805f0ef4002402d81d20012015c333000900a619a80048047113c0024021888a001200fc3c1000900761e98004802f0014074811120be1854095812d0a3201bc8cc8211026603f2008c005023613cc008922a802b001419983d1025a00dc66b4013800a1bac009879501ee035419b924501d610ac044401382221bac036812d00f5002e0028333003a00ea004c00506663ff47568089244d001e0048084800b002c0038005004a00a43df8000800b00940068025002600040058007000a00bc0114013804a059400580a900be02c400f816d00260232005c00f015e01a4012807100ca017c018808d0152059404180a70092001c002802b0172028c05580f900c600f40b680cb001627fc655807f0cd619c4088801480171b44003800501ae28c403b809f018a0a7c146846f0976002c00b86710bc227d44f789f70176256c4cf8021011e1b342af80b28057019402f80a902ca020c0538049000e0014028809d02da038425b86d106d6013c33885e100ba1e9c3d489ef021e005c08680df069202ea011c54513c63efa003c05f0056001a00cc48b1b75001e012800d0046001c02d80250092028c0b280a90106019402f802d0032017c012806502ca001c02d8023005a028c0188097012602643d78044805b012406080a30152020c05385f900e21d1c0168a0113fe281c4938cab116e1ea43d3810f002e079c37e891911c20d441ac82d9064a265a016c0710092030405180a90106029c018802c8017057c19d804d0016032480d841b00de062400a8043023a04840204023800e016c01280490182028c0b280a901060194053805f0062023401a8071008e00664ff8cab0046034403f816d014219c437587bf00320162023c071011a016c0b280a90092306c05287af0186011600086eb132a014a01ac6d1005a28044ff8a071b4232ac45b8303002e05c414f847b0f76019c88e402d8f4e1ea406b80dd1462024c02b80e7053e1ebc0a58017012227e42e688b70989005e3d487a7021e055a003c017004a023401881650152020c02f802d00ca01c4000804502da1d1c05586d1011a00c40b280a90092029c2fc87a90f4e1bf40038a0113fe249c4998cab021e079c470803501320c7c05a83550bae178450d8ffb00f1001e25b8077018a11bc0af804700f2043c21f867f0bc227bc00380ce808b1d1c0558165009202f404c803580a202ba00bc025011a00c40b280a900ca017c00b802d803e05b4009c049000200d437587bf0ce2178487780450f261574047897312be27fc4fb8077021a11bc211841b00260d0a00fc16501060124016809d005e026200bc08300e2005c0404007863e001a00bc3f10da212dc02480a70002005c4f78c8500ee0314237815f008e01e433f85e1000e0c7c05b401780921e9c3d4879d00020fc436880a7021e052c486801f01320c7c00b8299015a28044ff80bb06de07fc06c40ad81ba02b412d401f821e022c3d387a907e217e40278671003e0432027c111009d011e3ce83f1096e03140af804700f10206024879d0101032e3ce80a0817b008c49880d30e2a27c203ec07d03720544366404781161a9433887a70f5203740658151008e0a7c4cc80bc81bf267450080dd0196054414f80bd817a1b3200bc01701bd006e00b801a80af005c02b40b3802e03d2003c0170165000e001800681a3000c06840ed802e1e8a070c0030499) (ReplayFast.packedGroup 2 0x2f8003038a02bc012800d00660014000805b00b2000a002c0570003003c0128033000a0264023816d01520074016800302ca001c02480010ce21a9475b89ff195649b404384230f7e054c02e4001800e011c012800300021efc0094007804a000c0308000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454607 : (runProg 6 (evenMask 217) (s2454607,get4 s2454607 0) p2454607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h112 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454607 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3883,Z856,Z856⟩,Z1453,(R u44 Z2130 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3259 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z3963 u112 112),Z1000,Z1000⟩,Z1549,Z2346⟩,⟨⟨Z496,Z3505,Z496,Z496⟩,⟨Z1168,Z4035,Z1168,Z1168⟩,(R u65 Z1679 65),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3718,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1366,Z4121,Z1366,Z1366⟩,(R Z1901 u69 69),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3040 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3908,Z894,Z894⟩,(R Z1480 u125 125),(R u44 Z2179 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,Z1573,Z2382⟩,⟨⟨Z554,Z3555,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1727,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1383,Z4139,Z1383,Z1383⟩,Z1958,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3926,Z929,Z929⟩,Z1505,Z2280⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z3999 u112 112),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1611 u64 64),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z596,Z3593,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4072,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1798 u107 107),Z2646⟩,⟨⟨Z755,Z3810,Z755,Z755⟩,⟨Z1404,Z4159,Z1404,Z1404⟩,(R u71 Z1999 71),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3211,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z3945,Z964,Z964⟩,Z1525,(R Z2323 u125 125)⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u7 Z1126 7),Z4017,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1635,Z2511⟩,⟨⟨(R Z631 u69 69),Z3632,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1317 u122 122),(R Z4092 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1860,(R u100 Z2683 100)⟩,⟨⟨Z814,Z3860,Z814,Z814⟩,Z1420,(R u57 Z2076 57),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2936 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3895,Z868,Z868⟩,Z1457,Z2148⟩,⟨⟨(R u71 Z308 71),Z3291,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3967,Z1004,Z1004⟩,Z1555,Z2361⟩,⟨⟨Z512,Z3512,Z512,Z512⟩,⟨Z1191,(R Z4040 u112 112),Z1191,Z1191⟩,(R u65 Z1685 65),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1371,(R Z4125 u107 107),Z1371,Z1371⟩,(R u6 Z1912 6),Z2726⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3085,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3912,Z898,Z898⟩,Z1486,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,Z1579,Z2390⟩,⟨⟨Z561,Z3568,Z561,Z561⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1736,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1387,(R Z4144 u112 112),Z1387,Z1387⟩,(R u7 Z1971 7),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3122 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z937,Z3930,Z937,Z937⟩,Z1510,Z2294⟩,⟨⟨Z417,Z3378,Z417,Z417⟩,⟨(R u70 Z1091 70),Z4003,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1617,(R u44 Z2442 44)⟩,⟨⟨Z607,Z3603,Z607,Z607⟩,⟨Z1270,Z4077,Z1270,Z1270⟩,(R u100 Z1832 100),Z2656⟩,⟨⟨Z771,Z3823,Z771,Z771⟩,⟨Z1408,Z4166,Z1408,Z1408⟩,(R u71 Z2004 71),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3234 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3949,Z976,Z976⟩,Z1530,(R Z2328 u125 125)⟩,⟨⟨Z463,Z3441,Z463,Z463⟩,⟨(R u71 Z1139 71),(R Z4022 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1639,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4096,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1875 u5 5),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z828 65),Z3864,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1424,(R u57 Z2083 57),(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2943 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3900,Z876,Z876⟩,Z1465,(R Z2165 u108 108)⟩,⟨⟨(R u71 Z312 71),Z3297,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3973,Z1019,Z1019⟩,Z1564,Z2372⟩,⟨⟨(R Z526 u107 107),Z3521,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u120 Z1198 120),Z4045,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1701,Z2594⟩,⟨⟨(R u7 Z694 7),Z3741,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4130 u107 107),Z1375,Z1375⟩,(R u54 (R u6 Z1925 6) 54),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3100 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3918,Z907,Z907⟩,Z1491,(R u44 Z2229 44)⟩,⟨⟨(R u1 Z383 1),Z3331,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z3989,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1584,Z2398⟩,⟨⟨(R Z576 u108 108),Z3574,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1237,Z4063,Z1237,Z1237⟩,Z1763,Z2638⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1391,Z4148,Z1391,Z1391⟩,(R u7 Z1977 7),Z2817⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u54 Z3178 54),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3936,Z947,Z947⟩,Z1514,Z2301⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨(R Z1105 u118 118),Z4009,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1624,(R u57 Z2490 57)⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨(R Z1291 u58 58),(R Z4082 u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R u100 Z1846 100) u108 108),Z2675⟩,⟨⟨(R Z791 u112 112),Z3835,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1412,(R u100 Z2038 100),Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3244,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3953,Z981,Z981⟩,Z1535,Z2332⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1649 1),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1346 u59 59),Z4101,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1883,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z835 65),Z3874,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1428,(R u121 Z2100 121),(R u120 (R Z2907 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3027 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3904,Z884,Z884⟩,(R Z1476 u125 125),(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z3305 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3977,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1569,(R Z2378 u112 112)⟩,⟨⟨(R u44 Z534 44),Z3546,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u120 Z1207 120),Z4049,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u100 Z1721 100),Z2606⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1379,Z4134,Z1379,Z1379⟩,(R u70 Z1944 70),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3922,Z921,Z921⟩,Z1496,(R u44 Z2236 44)⟩,⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z3995 u107 107),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1589,Z2422⟩,⟨⟨Z580,Z3582,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4068,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1773 100),Z2642⟩,⟨⟨Z746,Z3791,Z746,Z746⟩,⟨Z1395,Z4153,Z1395,Z1395⟩,(R u71 Z1991 71),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3941,Z951,Z951⟩,Z1519,Z2306⟩,⟨⟨Z443,Z3410,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1628,(R u57 Z2499 57)⟩,⟨⟨Z622,Z3619,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R u100 Z1850 100) u108 108),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u1 Z802 1),Z3841,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1416,(R u57 Z2067 57),Z2847⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3255,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z988,(R Z3959 u107 107),Z988,Z988⟩,Z1541,Z2339⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨(R u71 Z1155 71),Z4031,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1661,Z2545⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z4116,Z1354,Z1354⟩,Z1890,(R u54 Z2702 54)⟩,⟨⟨Z847,Z3879,Z847,Z847⟩,Z1440,Z2117,(R u120 (R Z2911 u118 118) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,Z3884,Z858,Z858⟩,Z1454,(R u44 Z2132 44)⟩,⟨⟨(R u71 Z301 71),(R Z3260 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,(R Z3964 u112 112),Z1001,Z1001⟩,Z1550,Z2348⟩,⟨⟨Z501,Z3508,Z501,Z501⟩,⟨Z1174,Z4037,Z1174,Z1174⟩,(R u65 Z1681 65),Z2570⟩,⟨⟨(R u70 Z674 70),Z3719,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1368,Z4122,Z1368,Z1368⟩,(R Z1904 u69 69),(R u54 Z2710 54)⟩⟩,⟨⟨⟨Z35,(R Z3050 u107 107),Z35,Z35⟩,⟨Z895,Z3909,Z895,Z895⟩,Z1481,Z2181⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,Z1575,Z2383⟩,⟨⟨Z555,Z3563,Z555,Z555⟩,⟨(R u57 Z1225 57),(R Z4055 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1730 100),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3767,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1384,(R Z4140 u112 112),Z1384,Z1384⟩,(R u7 Z1962 7),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3927,Z931,Z931⟩,Z1506,Z2281⟩,⟨⟨(R u65 Z408 65),Z3373,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4000 u112 112),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1612 u64 64),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z599,Z3596,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4074,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1826 100),Z2647⟩,⟨⟨Z758,Z3811,Z758,Z758⟩,⟨Z1405,Z4160,Z1405,Z1405⟩,(R u71 Z2000 71),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3231,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3946,Z972,Z972⟩,Z1526,(R Z2325 u125 125)⟩,⟨⟨Z457,Z3425,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1636,(R u121 Z2516 121)⟩,⟨⟨Z633,Z3633,Z633,Z633⟩,⟨(R Z1318 u122 122),Z4093,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1866,(R u120 Z2684 120)⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,(R u57 Z2078 57),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2937 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3897,Z872,Z872⟩,Z1459,Z2150⟩,⟨⟨(R u71 Z309 71),(R u120 Z3292 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1006,Z3968,Z1006,Z1006⟩,Z1561,Z2362⟩,⟨⟨(R Z522 u107 107),Z3515,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u120 Z1193 120),Z4041,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1687,(R Z2591 u122 122)⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,⟨Z1372,(R Z4126 u107 107),Z1372,Z1372⟩,(R u54 (R u6 Z1915 6) 54),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3087,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z3913,Z900,Z900⟩,Z1487,(R u44 Z2224 44)⟩,⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3986,Z1045,Z1045⟩,Z1581,Z2392⟩,⟨⟨Z567,Z3569,Z567,Z567⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1744,Z2627⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1388,(R Z4145 u112 112),Z1388,Z1388⟩,(R u7 Z1973 7),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3123 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z939,Z3933,Z939,Z939⟩,Z1511,Z2297⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4004,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1618,(R u44 Z2446 44)⟩,⟨⟨Z609,Z3610,Z609,Z609⟩,⟨Z1274,Z4079,Z1274,Z1274⟩,(R u100 Z1837 100),Z2662⟩,⟨⟨Z777,Z3824,Z777,Z777⟩,⟨Z1409,Z4167,Z1409,Z1409⟩,Z2005,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3236 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3950,Z977,Z977⟩,Z1531,Z2329⟩,⟨⟨Z466,Z3443,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1640,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4097,Z1322,Z1322⟩,(R Z1876 u5 5),Z2688⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1425,Z2086,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2944 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3901,Z878,Z878⟩,Z1466,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),(R u120 Z3299 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3974,Z1022,Z1022⟩,Z1565,Z2374⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,(R Z1715 u36 36),Z2595⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,(R Z4131 u107 107),Z1376,Z1376⟩,(R u70 Z1935 70),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3101 u108 108) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,(R Z3919 u107 107),Z913,Z913⟩,Z1492,(R u44 Z2230 44)⟩,⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z3990,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1585,Z2399⟩,⟨⟨(R Z577 u108 108),Z3575,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1246 121),Z4064,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1768 u36 36),Z2639⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1392,Z4150,Z1392,Z1392⟩,(R u7 Z1978 7),Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3181 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z948,Z3937,Z948,Z948⟩,Z1516,Z2302⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1625,(R u57 Z2493 57)⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,⟨(R Z1292 u58 58),Z4083,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R u100 Z1847 100) u108 108),(R u100 Z2676 100)⟩,⟨⟨Z792,Z3837,Z792,Z792⟩,Z1413,(R u120 (R u100 Z2043 100) 120),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3245,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3954,Z982,Z982⟩,Z1536,Z2333⟩,⟨⟨Z473,Z3472,Z473,Z473⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1653 1),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3686,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),(R Z4113 u107 107),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1884,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z837 65),Z3875,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1429,(R u121 Z2107 121),(R u120 (R Z2908 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3029 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3905,Z886,Z886⟩,(R Z1477 u125 125),(R u44 Z2174 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z3308 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3978,Z1031,Z1031⟩,Z1570,(R Z2379 u112 112)⟩,⟨⟨(R u44 Z540 44),Z3547,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1210,Z4050,Z1210,Z1210⟩,(R u100 Z1722 100),Z2607⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,Z4135,Z1380,Z1380⟩,(R u70 Z1946 70),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,(R Z3923 u112 112),Z925,Z925⟩,Z1497,(R u44 Z2239 44)⟩,⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),(R Z3996 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1593,Z2424⟩,⟨⟨Z584,Z3585,Z584,Z584⟩,⟨(R u121 Z1255 121),(R Z4069 u112 112),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1775 100),Z2643⟩,⟨⟨Z749,Z3792,Z749,Z749⟩,⟨Z1400,Z4155,Z1400,Z1400⟩,(R u71 Z1993 71),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3942,Z952,Z952⟩,Z1520,Z2311⟩,⟨⟨Z448,Z3412,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1629,(R u57 Z2502 57)⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R (R u100 Z1851 100) u108 108),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1417,(R u57 Z2070 57),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3256,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,(R Z3960 u107 107),Z989,Z989⟩,Z1543,Z2341⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1670 65),(R u54 Z2548 54)⟩,⟨⟨(R u70 Z667 70),Z3701,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z4117,Z1356,Z1356⟩,Z1892,(R u54 Z2703 54)⟩,⟨⟨Z849,Z3880,Z849,Z849⟩,Z1450,(R u44 Z2121 44),(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2928 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3885,Z860,Z860⟩,Z1455,Z2135⟩,⟨⟨(R u71 Z302 71),(R Z3261 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3965,Z1002,Z1002⟩,Z1552,Z2351⟩,⟨⟨Z503,Z3509,Z503,Z503⟩,⟨(R Z1186 u56 56),(R Z4038 u107 107),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u65 Z1682 65),Z2583⟩,⟨⟨(R u70 Z676 70),Z3721,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1369,(R Z4123 u107 107),Z1369,Z1369⟩,Z1905,Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3910,Z896,Z896⟩,Z1482,Z2183⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3983,Z1039,Z1039⟩,Z1576,Z2385⟩,⟨⟨Z556,Z3564,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1731 100),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3773,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1385,(R Z4141 u112 112),Z1385,Z1385⟩,(R u7 Z1967 7),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z3928,Z933,Z933⟩,Z1508,Z2283⟩,⟨⟨(R u65 Z411 65),Z3375,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1613 u64 64),(R u44 Z2436 44)⟩,⟨⟨(R Z601 u5 5),Z3598,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4075,Z1263,Z1263⟩,(R u100 Z1828 100),Z2649⟩,⟨⟨Z760,Z3816,Z760,Z760⟩,⟨Z1406,Z4161,Z1406,Z1406⟩,(R u71 Z2002 71),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3232 u59 59) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z973,Z3947,Z973,Z973⟩,Z1528,(R Z2326 u125 125)⟩,⟨⟨Z459,Z3427,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4019,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1637,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z635 6),Z3635,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),(R Z4094 u112 112),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1869,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u65 Z824 65),Z3862,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1422,(R u57 Z2080 57),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2938 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3898,Z873,Z873⟩,Z1460,Z2161⟩,⟨⟨(R u71 Z310 71),Z3294,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z3969,Z1013,Z1013⟩,Z1562,Z2363⟩,⟨⟨(R Z524 u107 107),Z3517,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1194,Z4042,Z1194,Z1194⟩,Z1693,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z686,Z3737,Z686,Z686⟩,⟨Z1373,(R Z4127 u107 107),Z1373,Z1373⟩,(R u54 (R u6 Z1921 6) 54),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3914,Z902,Z902⟩,Z1488,(R u44 Z2226 44)⟩,⟨⟨(R u1 Z377 1),Z3327,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,Z1582,Z2394⟩,⟨⟨Z574,Z3570,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1746,Z2632⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1389,(R Z4146 u112 112),Z1389,Z1389⟩,(R u7 Z1974 7),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z3124 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z942,Z3934,Z942,Z942⟩,Z1512,Z2299⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4005,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1620,(R Z2459 u64 64)⟩,⟨⟨Z610,Z3611,Z610,Z610⟩,⟨Z1275,(R Z4080 u107 107),Z1275,Z1275⟩,(R u100 Z1838 100),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R Z787 u112 112),Z3830,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1410,Z2011,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3237 u59 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3951,Z978,Z978⟩,Z1533,Z2330⟩,⟨⟨Z468,Z3445,Z468,Z468⟩,⟨(R u71 Z1144 71),(R Z4024 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4099,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1880,(R u100 Z2689 100)⟩,⟨⟨(R u65 Z832 65),Z3868,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1426,(R u121 Z2096 121),(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3902,Z880,Z880⟩,Z1468,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z3301 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3975,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1566,(R Z2376 u112 112)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨(R u120 Z1202 120),Z4047,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1716 u36 36),Z2601⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,(R Z4132 u112 112),Z1377,Z1377⟩,(R u70 Z1938 70),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨Z88,(R (R Z3102 u108 108) u122 122),Z88,Z88⟩,⟨Z916,(R Z3920 u107 107),Z916,Z916⟩,Z1493,(R u44 Z2233 44)⟩,⟨⟨(R u1 Z386 1),Z3335,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1586,Z2401⟩,⟨⟨(R Z578 u108 108),Z3578,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1249 121),Z4066,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1769 u36 36),Z2640⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,⟨Z1393,Z4151,Z1393,Z1393⟩,Z1979,Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3200,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z949,Z3938,Z949,Z949⟩,Z1517,Z2303⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1626,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,⟨(R Z1293 u58 58),Z4084,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z1848 100),Z2677⟩,⟨⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1414,(R u120 (R u100 Z2049 100) 120),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3247,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,Z3957,Z983,Z983⟩,Z1538,Z2335⟩,⟨⟨Z474,Z3479,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4029,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1655 1),Z2537⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1886,(R u100 Z2693 100)⟩,⟨⟨Z840,Z3876,Z840,Z840⟩,Z1436,(R u121 Z2109 121),(R u120 (R Z2909 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3036 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3906,Z889,Z889⟩,(R Z1478 u125 125),(R u44 Z2175 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3313 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,Z1571,Z2380⟩,⟨⟨(R u44 Z543 44),Z3548,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1216,Z4052,Z1216,Z1216⟩,Z1724,Z2610⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1381,Z4137,Z1381,Z1381⟩,(R u70 Z1949 70),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z3924 u112 112),Z926,Z926⟩,Z1499,(R u44 Z2242 44)⟩,⟨⟨(R u65 Z402 65),Z3352,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1609 u64 64),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z587,Z3589,Z587,Z587⟩,⟨(R u121 Z1257 121),Z4070,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1778 100),Z2644⟩,⟨⟨Z751,Z3794,Z751,Z751⟩,⟨Z1402,Z4156,Z1402,Z1402⟩,(R u71 Z1994 71),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3208 u118 118) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z3943,Z953,Z953⟩,Z1522,Z2317⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1633,(R u57 Z2503 57)⟩,⟨⟨(R Z627 u69 69),Z3627,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4089,Z1309,Z1309⟩,Z1852,(R u100 Z2681 100)⟩,⟨⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1418,(R u57 Z2072 57),Z2850⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3257,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3961,Z998,Z998⟩,Z1544,Z2343⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨Z1158,Z4033,Z1158,Z1158⟩,(R u65 Z1673 65),(R u54 Z2554 54)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1357,Z4118,Z1357,Z1357⟩,Z1895,(R u54 Z2704 54)⟩,⟨⟨Z850,Z3881,Z850,Z850⟩,Z1451,Z2124,(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3886,Z863,Z863⟩,Z1456,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z303 71),(R Z3263 u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3966,Z1003,Z1003⟩,Z1553,Z2360⟩,⟨⟨Z506,Z3510,Z506,Z506⟩,⟨(R Z1187 u56 56),Z4039,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u65 Z1684 65),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3722,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1370,(R (R Z4124 u107 107) u112 112),Z1370,Z1370⟩,(R u6 Z1909 6),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3911,Z897,Z897⟩,Z1485,Z2185⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1578,Z2388⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1733 100),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1386,(R Z4142 u112 112),Z1386,Z1386⟩,(R u7 Z1968 7),(R u54 Z2770 54)⟩⟩,⟨⟨⟨Z141,(R u57 Z3118 57),Z141,Z141⟩,⟨Z935,Z3929,Z935,Z935⟩,Z1509,Z2285⟩,⟨⟨(R u65 Z412 65),Z3376,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1614,Z2439⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4076,Z1269,Z1269⟩,(R u100 Z1829 100),Z2651⟩,⟨⟨Z761,Z3817,Z761,Z761⟩,⟨Z1407,Z4165,Z1407,Z1407⟩,(R u71 Z2003 71),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3233 u59 59) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z3948,Z975,Z975⟩,Z1529,(R Z2327 u125 125)⟩,⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1638,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4095,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1874 u5 5),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z826 65),Z3863,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1423,(R u57 Z2081 57),(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2942 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3899,Z875,Z875⟩,Z1462,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 Z311 71),(R u120 Z3295 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z3970,Z1017,Z1017⟩,Z1563,Z2365⟩,⟨⟨(R Z525 u107 107),Z3519,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 Z1196 120),Z4043,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1699,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3739,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1374,(R Z4129 u107 107),Z1374,Z1374⟩,(R u54 (R u6 Z1924 6) 54),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3099 u108 108) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3917,Z905,Z905⟩,Z1490,(R u44 Z2227 44)⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1583,Z2396⟩,⟨⟨(R Z575 u108 108),Z3572,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1760,Z2637⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1390,Z4147,Z1390,Z1390⟩,(R u7 Z1976 7),Z2806⟩⟩,⟨⟨⟨Z188,Z3158,Z188,Z188⟩,⟨Z945,Z3935,Z945,Z945⟩,Z1513,Z2300⟩,⟨⟨Z431,Z3384,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1623,Z2488⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1286,Z4081,Z1286,Z1286⟩,(R u100 Z1841 100),(R u120 Z2674 120)⟩,⟨⟨(R Z789 u112 112),Z3833,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1411,(R (R Z2034 u36 36) u56 56),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3243,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3952,Z979,Z979⟩,Z1534,Z2331⟩,⟨⟨Z469,Z3446,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),Z4100,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1881,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z834 65),Z3873,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1427,(R u121 Z2098 121),(R u120 (R Z2906 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3026 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3903,Z882,Z882⟩,Z1471,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3303,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3976,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1567,(R Z2377 u112 112)⟩,⟨⟨(R u44 Z531 44),Z3545,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u120 Z1204 120),Z4048,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u100 Z1720 100),Z2604⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1378,Z4133,Z1378,Z1378⟩,(R u70 Z1940 70),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3103 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3921,Z919,Z919⟩,Z1494,(R u44 Z2235 44)⟩,⟨⟨Z391,Z3339,Z391,Z391⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1587,Z2404⟩,⟨⟨(R Z579 u108 108),Z3579,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1251 121),(R Z4067 u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1770 u36 36),Z2641⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨Z1394,Z4152,Z1394,Z1394⟩,(R u71 Z1988 71),Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z3939,Z950,Z950⟩,Z1518,Z2304⟩,⟨⟨Z442,Z3390,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1627,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3617,Z619,Z619⟩,⟨(R Z1294 u58 58),Z4085,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R u100 Z1849 100) u108 108),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1415,Z2064,Z2846⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3254,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z985,Z3958,Z985,Z985⟩,Z1540,Z2337⟩,⟨⟨Z477,Z3481,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1659 1),Z2541⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1350,(R Z4115 u112 112),Z1350,Z1350⟩,Z1889,Z2700⟩,⟨⟨Z845,Z3878,Z845,Z845⟩,Z1439,(R Z2112 u107 107),(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3038 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3907,Z892,Z892⟩,(R Z1479 u125 125),(R u44 Z2177 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,Z1572,(R Z2381 u112 112)⟩,⟨⟨Z548,Z3550,Z548,Z548⟩,⟨(R u57 Z1220 57),(R Z4053 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1725,Z2613⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1382,Z4138,Z1382,Z1382⟩,(R Z1952 u118 118),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3925,Z928,Z928⟩,Z1500,Z2276⟩,⟨⟨(R u65 Z403 65),Z3353,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3998,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1610 u64 64),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,⟨(R u121 Z1258 121),Z4071,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1784,Z2645⟩,⟨⟨Z752,Z3803,Z752,Z752⟩,⟨Z1403,Z4157,Z1403,Z1403⟩,(R u71 Z1997 71),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z962,Z3944,Z962,Z962⟩,Z1523,Z2320⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1634,(R u57 Z2505 57)⟩,⟨⟨(R Z628 u69 69),Z3629,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,Z1857,Z2682⟩,⟨⟨(R u1 Z811 1),Z3859,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1419,(R u57 Z2074 57),Z2858⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3258 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3962,Z999,Z999⟩,Z1547,Z2345⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R u65 Z1676 65),(R u54 Z2560 54)⟩,⟨⟨(R u70 Z670 70),Z3716,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4120,Z1365,Z1365⟩,(R Z1900 u69 69),(R u54 Z2706 54)⟩,⟨⟨Z854,Z3882,Z854,Z854⟩,Z1452,Z2126,(R u57 Z2925 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454607 ok2454607)
