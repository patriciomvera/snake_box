import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16711876792) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 140200551833759) (lf 9150593986187843141784)) (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 16912539772) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172896167501956) (lf 69825364451407)) (node (node (lf 84023517438318590189256710) (lf 3473717) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834773) (lf 12886392886) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 57731139018789)) (node (node (lf 2214830107) (lf 3440987) (lf 2214830107) (lf 2214830107)) (node (lf 34638576115755) (lf 126458467762266) (lf 34638576115755) (lf 34638576115755)) (lf 6107586627) (lf 15906726117))) (node (node (node (lf 873787397950718084) (lf 208915598770236) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 14227767301) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 141300197728433) (lf 53332555817045)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 14362001425) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 1253401) (lf 3440955) (lf 1253401) (lf 1253401)) (node (lf 846777897163456660) (lf 119859250413626) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 61029942616135)) (node (node (lf 12684894365) (lf 3506533) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860061) (lf 128658296356966) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 210015244501054) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 16912449541) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 6644359235) (lf 105180088500219139439820828)) (node (node (lf 29138736029715) (lf 3293463) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 17046683665) (lf 11879702695) (lf 11879702695)) (lf 12101424440460528091144) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3375433) (lf 101715631349909) (lf 101715631349909)) (node (lf 104465886920854) (lf 16644571256) (lf 104465886920854) (lf 104465886920854)) (lf 14027448523) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3162479) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 1286277) (lf 17249050873) (lf 1286277) (lf 1286277)) (node (lf 12416508041) (lf 13422362631) (lf 12416508041) (lf 12416508041)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 117108525703317) (lf 3457315) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 139648178307096) (lf 12953460909) (lf 12953460909)) (lf 1663051) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3277139) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 125358553464916) (lf 12416639129) (lf 12416639129)) (lf 12396644407632502292496) (lf 13355938164705535475786)) (node (node (lf 88521357631641) (lf 3391869) (lf 88521357631641) (lf 88521357631641)) (lf 11732412989545260630046) (lf 119311441666201) (lf 140753461969072)))) (node (node (node (node (lf 548883) (lf 2072795) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 9371810785588751483038) (lf 51133398278171)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 12080021521) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 100615985504407) (lf 3408183) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638464533) (lf 119858981978166) (lf 31339638464533) (lf 31339638464533)) (lf 6241755211) (lf 13134550210374361710628)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455804051482) (lf 139652607492186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51132995625029) (lf 16980484325))) (node (node (node (lf 303109) (lf 1711436585126035516) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 9371954918371161129118)) (node (node (lf 31337759301641) (lf 3162431) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930775) (lf 128655343566906) (lf 34638441930775) (lf 34638441930775)) (lf 15906611405) (lf 13208364209916567371846)) (node (node (lf 14832607389) (lf 3457383) (lf 14832607389) (lf 14832607389)) (node (lf 11658900734477227884572) (lf 136355146301546) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573102740) (lf 13503516619794991923246))) (node (node (node (lf 9740205138888510980100) (lf 17249067199) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 139271) (lf 12282355879) (lf 12282355879)) (lf 13624713411) (lf 123709890977949)) (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 102264782405656) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077006856) (lf 123710025179297)) (node (node (lf 101715631349897) (lf 3490121) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136281) (lf 117661166649416) (lf 66524279136281) (lf 66524279136281)) (lf 13893198023) (lf 1621353597059760200)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 122060287959190) (lf 16040960209))) (node (node (node (lf 1679517) (lf 141304224555201) (lf 1679517) (lf 1679517)) (node (lf 828759099600830600) (lf 14362402902) (lf 828759099600830600) (lf 828759099600830600)) (lf 112713432342723) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 109963242962996) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288703129) (lf 138552693194836) (lf 106115288703129) (lf 106115288703129)) (lf 15101206735) (lf 16040960235)) (node (node (lf 123705863954585) (lf 3506557) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 123709622493337) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 2089147) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 12214255621) (lf 11476967587) (lf 11476967587)) (lf 106115691421857) (lf 12765570287955625001034)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 12482723857) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 128655075131446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755205) (lf 15839568068)) (node (node (lf 6241361941) (lf 3440993) (lf 6241361941) (lf 6241361941)) (node (lf 12819341499) (lf 136354475212896) (lf 12819341499) (lf 12819341499)) (lf 1531274456545771540) (lf 16980484269))) (node (node (node (lf 1351813) (lf 16980353213) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 15301640197) (lf 125906229502117) (lf 125906229502117)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 5570224147) (lf 3490067) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 53332689952801)) (node (node (lf 10330428900450345582600) (lf 3547567) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11437260579666835947542) (lf 13423345736) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 13208364209366475784230)) (node (node (lf 2214846487) (lf 3211625) (lf 2214846487) (lf 2214846487)) (node (lf 139101174472891) (lf 139654620758136) (lf 139101174472891) (lf 139101174472891)) (lf 47834326425623) (lf 16040943823))) (node (node (node (lf 368657) (lf 1153061708313116862) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 10201653272) (lf 127005338427555) (lf 127005338427555)) (lf 42336097181763) (lf 123709890928845)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 117657945423896) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 141302345474265)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405189058262892568) (lf 126457259802696) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 16040714439) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 123709622509781) (lf 16040730801))) (node (node (node (lf 385041) (lf 17248821441) (lf 385041) (lf 385041)) (node (lf 101166882275464) (lf 15033491552) (lf 101166882275464) (lf 101166882275464)) (lf 125908377182403) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 3162411) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 123157382692916) (lf 3691405331) (lf 3691405331)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614280857) (lf 125358687682646) (lf 136901614280857) (lf 136901614280857)) (lf 8265082710607389065360) (lf 59930565189709)) (node (node (lf 123708011454621) (lf 3408255) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 136904298930377) (lf 8121024568)))) (node (node (node (node (lf 1597575) (lf 1144052859522465978) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1572869) (lf 29140078338083) (lf 29140078338083)) (lf 141300197744801) (lf 12765570287405265141786)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 13422362641) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 140202833862863)) (node (node (lf 7895918115861830975622) (lf 3277113) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366442524836) (lf 12886425658) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504365) (lf 128658162139236) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 319495) (lf 2089087) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 15704342533) (lf 56628540137507) (lf 56628540137507)) (lf 5570601027) (lf 68725987057741)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 57729796874311) (lf 1585320401457250336)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465954168998) (lf 15033958496) (lf 104465954168998) (lf 104465954168998)) (lf 7449731147) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3391851) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 1540282755446358038) (lf 16040911023))) (node (node (node (lf 9887797121271134814212) (lf 141304358969537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879637157) (lf 12482723847) (lf 11879637157) (lf 11879637157)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450159) (lf 126454038577176) (lf 1450159) (lf 1450159)) (lf 936859236700815496) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3244369) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 139651399532616) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412365) (lf 59930565173291)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 123709622509769) (lf 140753462198480))) (node (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 58827026554915) (lf 15704342535) (lf 58827026554915) (lf 58827026554915)) (lf 125908377247941) (lf 69825498701855)) (node (node (lf 47832447000599) (lf 3309867) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286643) (lf 136351522422836) (lf 33538930286643) (lf 33538930286643)) (lf 129207314800843) (lf 59930162520133)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 138552827412566) (lf 16711622809) (lf 16711622809)) (lf 5704933395) (lf 68726792429645)) (node (node (lf 8265006124671624773776) (lf 57349) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 9150593986187843240136) (lf 141303956054201))))) (node (node (node (node (node (lf 286727) (lf 140754200232120) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 1187845) (lf 3422855203) (lf 3422855203)) (lf 7084410014100092207262) (lf 9150593986187708924056)) (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 17046683655) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630279) (lf 69825364451359)) (node (node (lf 87421443301523) (lf 3506485) (lf 87421443301523) (lf 87421443301523)) (node (lf 29140480991253) (lf 109963377180726) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 59930162274341)) (node (node (lf 1946378261) (lf 3490139) (lf 1946378261) (lf 1946378261)) (node (lf 34638576115739) (lf 128657491050586) (lf 34638576115739) (lf 34638576115739)) (lf 6107586579) (lf 16980484331))) (node (node (node (lf 1089541) (lf 208915598639164) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 14228168788) (lf 12148056227) (lf 12148056227)) (lf 141300197728417) (lf 53332555817037)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3506491) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 61029942616103)) (node (node (lf 14832378013) (lf 3359079) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810925) (lf 136354877866086) (lf 68723570810925) (lf 68723570810925)) (lf 120960776315028) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 16912523388) (lf 11745419427) (lf 11745419427)) (lf 5570650179) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 3326231) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 17046839422) (lf 12819243183) (lf 12819243183)) (lf 99135754491495030974873608) (lf 123710025212065)) (node (node (lf 119307817394325) (lf 3408201) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515577) (lf 16913006716) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 57731273498697)) (node (node (lf 10805829787) (lf 3211631) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 122610110881943) (lf 140203773452463))) (node (node (node (lf 1417349) (lf 141304224751809) (lf 1417349) (lf 1417349)) (node (lf 12416589989) (lf 14227767303) (lf 12416589989) (lf 12416589989)) (lf 97926090784102505085681668) (lf 9298154428528259072156)) (node (node (lf 117110136316053) (lf 3506467) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581233) (lf 100067638165556) (lf 1581233) (lf 1581233)) (lf 58829174317131) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3342675) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622839) (lf 126458065109076) (lf 16711622839) (lf 16711622839)) (lf 114912858317001) (lf 13355938164705535475754)) (node (node (lf 106113677910173) (lf 3416479) (lf 106113677910173) (lf 106113677910173)) (lf 11732696719070564040734) (lf 136903762043033) (lf 140753327751344)))) (node (node (node (node (lf 548899) (lf 2072763) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 10201636888) (lf 6644129827) (lf 6644129827)) (lf 9371806279240076607646) (lf 52232909905995)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 12080783412) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 118208171548823) (lf 3424567) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782372) (lf 123157516910646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (node (lf 11584834534455803985946) (lf 125359358771296) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995624981) (lf 15906676941))) (node (node (node (lf 565253) (lf 17249050861) (lf 565253) (lf 565253)) (node (lf 12148121765) (lf 14630821978) (lf 12148121765) (lf 12148121765)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 5570207763) (lf 3260687) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 9371954918370892693662)) (node (node (lf 31338296188949) (lf 3277119) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772698647) (lf 136351925076026) (lf 31339772698647) (lf 31339772698647)) (lf 8707854109071898132676) (lf 13208364209916567371814)) (node (node (lf 8117414157133615939732) (lf 3506535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187765) (lf 138554169589866) (lf 106115557187765) (lf 106115557187765)) (lf 1761367) (lf 13503584176538181550126))) (node (node (node (lf 13490135177) (lf 17114718431) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 1187847) (lf 15503581351) (lf 15503581351)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 12886147096) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 119307817394313) (lf 3162443) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279119897) (lf 119860189937736) (lf 66524279119897) (lf 66524279119897)) (lf 14966972619) (lf 1621361843598311496)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697948) (lf 118761685827734) (lf 16040960177))) (node (node (node (lf 1679533) (lf 17249018081) (lf 1679533) (lf 1679533)) (node (lf 101166882275492) (lf 14630469639) (lf 101166882275492) (lf 101166882275492)) (lf 117111478853827) (lf 53332690034767)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 116560312827956) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184565) (lf 139652204838996) (lf 136902151184565) (lf 136902151184565)) (lf 14027432137) (lf 1071986469458493610)) (node (node (lf 123708011454623) (lf 3539325) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117051) (lf 136903762026697) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 1925339) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 12214902838) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 12765570287955625000986)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 12483436602) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 123710025162959)) (node (node (lf 118209782145171) (lf 3178809) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608667668) (lf 136351656640566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 15839568036)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (node (lf 12819325099) (lf 138553498501216) (lf 12819325099) (lf 12819325099)) (lf 1531270608053633044) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 141304224653533) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 15301910628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 53332555767885)) (node (node (lf 5570256915) (lf 3178773) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 15436226662) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 1585320401457348688)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437233557518980268054) (lf 14228652116) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 131407143297191)) (node (node (lf 4228128799) (lf 3228009) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665325) (lf 139654889193596) (lf 103916399665325) (lf 103916399665325)) (lf 52232641372183) (lf 16040943791))) (node (node (node (lf 630801) (lf 17249067261) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 12080021511) (lf 127005875298467) (lf 127005875298467)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 119856968712216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 123709622460577)) (node (node (lf 7969822186296669536392) (lf 3457357) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 128656283091016) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 34638576148527) (lf 119311441764553) (lf 17248919761))) (node (node (node (lf 647185) (lf 9482770506747171569856) (lf 647185) (lf 647185)) (node (lf 101166882259080) (lf 15301640199) (lf 101166882259080) (lf 101166882259080)) (lf 117111747322053) (lf 69825498701911)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 125356405981236) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526425) (lf 126458199326806) (lf 12953526425) (lf 12953526425)) (lf 5839167571) (lf 59930565189677)) (node (node (lf 123708011454617) (lf 3441023) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 123709622395033) (lf 991288)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1572997) (lf 55528894275619) (lf 55528894275619)) (lf 106115557171361) (lf 14967087323)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 13422960712) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 140202833862815)) (node (node (lf 7896026202252887867526) (lf 3309881) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366442524820) (lf 109963645616186) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 1892455)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 136354743648356) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781) (lf 69826438324327))) (node (node (node (lf 581639) (lf 69826438225983) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 15704563818) (lf 56628540203047) (lf 56628540203047)) (lf 6644342851) (lf 68725987057693)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 57729796874309) (lf 1585320401323032608)) (node (node (lf 119307280507017) (lf 3162439) (lf 119307280507017) (lf 119307280507017)) (node (lf 104465954168982) (lf 15302393956) (lf 104465954168982) (lf 104465954168982)) (lf 6375989319) (lf 15503769766)) (node (node (lf 6375596059) (lf 3441003) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 1540278906820018198) (lf 17114718415))) (node (node (node (lf 1286289) (lf 17249067233) (lf 1286289) (lf 1286289)) (node (lf 12416508069) (lf 12483354682) (lf 12416508069) (lf 12416508069)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 128653061865496) (lf 12953460911) (lf 12953460911)) (lf 972888033719779464) (lf 9445746397716005126304)) (node (node (lf 32437673631771) (lf 3342673) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526455) (lf 117661971955796) (lf 12953526455) (lf 12953526455)) (lf 53331750412361) (lf 59930564976683)) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 136904298930391) (lf 140753462198448))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 16643981319) (lf 58827831894059) (lf 58827831894059)) (lf 7822338331541218279556) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3375413) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 981886983952629915) (lf 3539287) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 6107619411) (lf 68726792429613)) (node (node (lf 8265006124671624741008) (lf 1105925) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866551) (lf 8265118743802991411352) (lf 17181909208))))) (node (node (node (node (node (lf 548871) (lf 2089213) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 9371810785588751548590) (lf 1794139)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 69825364418639)) (node (node (lf 100615582834835) (lf 3522869) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538930286629) (lf 116560447045686) (lf 33538930286629) (lf 33538930286629)) (lf 5436448843) (lf 13134568226422340206660)) (node (node (lf 4093878299) (lf 3539291) (lf 4093878299) (lf 4093878299)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (lf 102157552558725185994768402) (lf 15906726093))) (node (node (node (lf 73733) (lf 1711436585126035516) (lf 73733) (lf 73733)) (node (lf 15369281699) (lf 14362001413) (lf 15369281699) (lf 15369281699)) (lf 106115288670369) (lf 68725987057755)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 140202699579551)) (node (node (lf 31337759301653) (lf 3522875) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638441930803) (lf 125356808634426) (lf 34638441930803) (lf 34638441930803)) (lf 14832738501) (lf 61029808365639)) (node (node (lf 12684861589) (lf 3408231) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 138553901154406) (lf 68723570810909) (lf 68723570810909)) (lf 118761551593620) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 17046683653) (lf 12282290339) (lf 12282290339)) (lf 6644392003) (lf 123709890977997)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 98966247473176) (lf 16040468655) (lf 16040468655)) (lf 12101532526851584983048) (lf 123710025179345)) (node (node (lf 119307280490633) (lf 3424585) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 17047224446) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 66527500755017)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 122609976533143) (lf 9372022478413690945710))) (node (node (node (lf 1679493) (lf 17249050849) (lf 1679493) (lf 1679493)) (node (lf 12416491657) (lf 14228185172) (lf 12416491657) (lf 12416491657)) (lf 97926681079912863791333380) (lf 9298167940976408625308)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (lf 58829979623499) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136901614297241) (lf 128657088397396) (lf 136901614297241) (lf 136901614297241)) (lf 14027448525) (lf 13355929156955920744490)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 123709622493385) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089195) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 12080021509) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421881) (lf 52232909840411)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 12214255633) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 118209782161559) (lf 3473719) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608782356) (lf 125356540198966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 13134568226422339960868)) (node (node (lf 6241394717) (lf 3375457) (lf 6241394717) (lf 6241394717)) (node (lf 11584825526706189451290) (lf 126458870415456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 46734814781461) (lf 15906676909))) (node (node (node (lf 1122437) (lf 16980484317) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 15033171973) (lf 15369347237) (lf 15369347237)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 10330320810210796666888) (lf 3309887) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638307680279) (lf 138550948364346) (lf 34638307680279) (lf 34638307680279)) (lf 1695823) (lf 13208337187768711561254)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 139653681234026) (lf 106115557187757) (lf 106115557187757)) (lf 52232641470535) (lf 16040943847))) (node (node (node (lf 7379382255801213173892) (lf 17114587327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 1187975) (lf 15503646887) (lf 15503646887)) (lf 111063963566275) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 109961363914776) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1405154423445291032) (lf 123158724870216) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 16040714443) (lf 1621361843598295112)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 999917878962077846) (lf 17248936145))) (node (node (node (lf 918828892453732484) (lf 17249018049) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96768164659336) (lf 14630838362) (lf 96768164659336) (lf 96768164659336)) (lf 125907571876035) (lf 69825498701915)) (node (node (lf 7822230220957885309060) (lf 3227943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3490133) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 119861129461846) (lf 12416622745) (lf 12416622745)) (lf 15101206733) (lf 1941613)) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 119311307448473) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 1925307) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 12482723845) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389089) (lf 12765570287955624935450)) (node (node (lf 1187857) (lf 3227913) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 1572881) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 140202833862871)) (node (node (lf 118209782210711) (lf 3211577) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 15369535652)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855787295844155546) (lf 139653010145376) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200348022960848916) (lf 139104127590573))) (node (node (node (lf 73735) (lf 139104127525053) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 15435874309) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 82814444134824463330082835) (lf 3195157) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 15704342545) (lf 4228243499) (lf 4228243499)) (lf 57729259987013) (lf 1585320401457348640)) (node (node (lf 84122774184073) (lf 3195205) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437260579116744491030) (lf 14362869846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5302214727) (lf 15973802182)) (node (node (lf 6375612447) (lf 3260777) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 1540282755446358086) (lf 17114718439))) (node (node (node (lf 630813) (lf 17249067257) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 12080701492) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 123155503644696) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 3178833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639157) (lf 136352864600136) (lf 12416639157) (lf 12416639157)) (lf 8781650092566125297862) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 34638576148511) (lf 136903762043093) (lf 17248919729))) (node (node (node (lf 253959) (lf 3162371) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 15435874311) (lf 1400875) (lf 1400875)) (lf 125907840344261) (lf 53332690001951)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 1876069)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 128657222615126) (lf 16711688377) (lf 16711688377)) (lf 6107603027) (lf 68726792478797)) (node (node (lf 7084274890716363292816) (lf 3473791) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117023) (lf 136904298930329) (lf 8121024568)))) (node (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728441) (lf 999920078253801626)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 122610245099727)) (node (node (lf 7896026205551489900678) (lf 3359035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101167217803412) (lf 116560715481146) (lf 101167217803412) (lf 101167217803412)) (lf 15906480331) (lf 61029942616163)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 210015244632158) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 16643981317) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5033746499) (lf 68725718556749)) (node (node (lf 84672462880915) (lf 3227927) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 16912449553) (lf 7449600047) (lf 7449600047)) (lf 57729259970569) (lf 123710025212121)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (node (lf 101167352037526) (lf 15436611686) (lf 101167352037526) (lf 101167352037526)) (lf 7449731143) (lf 130857387475110)) (node (node (lf 4228112407) (lf 3457387) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 1540282755446259734) (lf 17114718383))) (node (node (node (lf 1417361) (lf 17249067201) (lf 1417361) (lf 1417361)) (node (lf 11208532105) (lf 1572871) (lf 11208532105) (lf 11208532105)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 117110136283283) (lf 3391779) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 136349643374616) (lf 12953460909) (lf 12953460909)) (lf 972891882211819656) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3162451) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719513) (lf 119860995244116) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 61030076801099)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672815) (lf 123709622509721) (lf 130857723101360))) (node (node (node (lf 647215) (lf 3227907) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 16644104312) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 69825364451415)) (node (node (lf 47832447049751) (lf 3391797) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 59930430971973)) (node (node (lf 981886983818403986) (lf 3359067) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638710399027) (lf 123159932829786) (lf 34638710399027) (lf 34638710399027)) (lf 5839151171) (lf 13429720636300764741676)) (node (node (lf 1335331) (lf 1089543) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 9150593986187843240088) (lf 17181909176))))) (node (node (node (node (node (lf 286739) (lf 2072811) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751548574) (lf 51133398278219)) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 69825364418591)) (node (node (lf 118207768879251) (lf 3359031) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286613) (lf 117659958689846) (lf 33538930286613) (lf 33538930286613)) (lf 5167996997) (lf 13134568226422340206628)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (node (lf 11584834534455804051498) (lf 138553095848026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1744981) (lf 15906726061))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 8265145767599913156766)) (node (node (lf 31338296188951) (lf 3277117) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772796951) (lf 126456320278586) (lf 31339772796951) (lf 31339772796951)) (lf 15906480325) (lf 61029808136231)) (node (node (lf 14832345237) (lf 3424615) (lf 14832345237) (lf 14832345237)) (node (lf 11658617006051033448476) (lf 139653412798566) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 120960574849172) (lf 69826438291503))) (node (node (node (lf 9739988966106397196292) (lf 17249067247) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 17046741118) (lf 15503515811) (lf 15503515811)) (lf 13356277955) (lf 139103322218715)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 100065759117336) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023240) (lf 141302345490649)) (node (node (lf 119309428007061) (lf 3457353) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279136309) (lf 116561655005256) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 66527500738633)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 122060287959238) (lf 17248936173))) (node (node (node (lf 1417373) (lf 17249050817) (lf 1417373) (lf 1417373)) (node (lf 12416589961) (lf 14362001415) (lf 12416589961) (lf 12416589961)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 12886376500) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 136353669906516) (lf 12953526453) (lf 12953526453)) (lf 14027448521) (lf 13355938164155175485482)) (node (node (lf 106113677910169) (lf 3473789) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 136904298930389) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 2089179) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 106115691421873) (lf 50033349713947)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 12215001142) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 140202833862875)) (node (node (lf 100615985488019) (lf 3506487) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 126456051843126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315529805) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3408225) (lf 4093878293) (lf 4093878293)) (node (lf 11584834533905444192282) (lf 128657893703776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1531274456545771588) (lf 16980484301))) (node (node (node (lf 1220741) (lf 16980484285) (lf 1220741) (lf 1220741)) (node (lf 15369412773) (lf 15033475168) (lf 15369412773) (lf 15369412773)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 1843297)) (node (node (lf 10330428896601853558792) (lf 3350935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579666835947558) (lf 139650460008506) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 13208364209916567142438)) (node (node (lf 2214846491) (lf 3178857) (lf 2214846491) (lf 2214846491)) (node (lf 106115557187741) (lf 138555109113976) (lf 106115557187741) (lf 106115557187741)) (lf 52232641470487) (lf 17114718443))) (node (node (node (lf 237585) (lf 140203773386943) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 10200743943) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 116558433779736) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 123709890961617)) (node (node (lf 7969714099905612644488) (lf 3244363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1405189058262908952) (lf 125357748158536) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 14966972615) (lf 1925227)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 9298010295745849426076) (lf 122060220711062) (lf 17248936113))) (node (node (node (lf 253969) (lf 141303956119745) (lf 253969) (lf 253969)) (node (lf 101166211170440) (lf 15033171975) (lf 101166211170440) (lf 101166211170440)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 119858847760436) (lf 3691405347) (lf 3691405347)) (lf 113813212455107) (lf 7181459523)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 123159664394326) (lf 16711622837) (lf 16711622837)) (lf 15101206729) (lf 68726792478821)) (node (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 136903762026649) (lf 991336)))) (node (node (node (node (lf 1335431) (lf 1794235) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 12765561280206010400794)) (node (node (lf 139273) (lf 3326217) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 1573009) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 123710025162911)) (node (node (lf 6715326495144419672198) (lf 3227961) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 139650191573046) (lf 103915996881045) (lf 103915996881045)) (lf 100344827939109294114947140) (lf 129757741613220)) (node (node (lf 10805813403) (lf 3342691) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (lf 1531274456545656852) (lf 9298226494919463764140))) (node (node (node (lf 188423) (lf 1153060608667254972) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 15436128358) (lf 30239724199971) (lf 30239724199971)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 15704662122) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 12986944728738600452128)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 14631305306) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 15973802150)) (node (node (lf 2080595991) (lf 3359083) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 12617996332616565440534) (lf 16040911055))) (node (node (node (lf 630829) (lf 141304358969569) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 12214255623) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530505150531) (lf 139103322218701)) (node (node (lf 117108257235091) (lf 3490077) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 125354526933016) (lf 12953460911) (lf 12953460911)) (lf 972891882211819716) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3211601) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107974297) (lf 138551887888456) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 119311441764505) (lf 15906513073))) (node (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (lf 125908377215173) (lf 69825498701903)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 57731139264549)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184537) (lf 136353804124246) (lf 136902151184537) (lf 136902151184537)) (lf 5704933443) (lf 68726792478765)) (node (node (lf 8264866511433774596240) (lf 3506559) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309487) (lf 136903761928345) (lf 8121024568)))) (node (node (node (node (lf 1597603) (lf 208915598770268) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 13422862408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557105825) (lf 1810525)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 14228267092) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 140202699612375)) (node (node (lf 7896026205551422750854) (lf 3391803) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366241058964) (lf 117660227125306) (lf 103366241058964) (lf 103366241058964)) (lf 14027432133) (lf 57731273482311)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860077) (lf 139653278580836) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 210015244632126) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 16644087928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5570617411) (lf 68725718556701)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 16912621692) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023300) (lf 123710025212113)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552431766) (lf 15705047146) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 130857387475110)) (node (node (lf 6375596055) (lf 3342701) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 12617996332616565440534) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 141304358772929) (lf 1679505) (lf 1679505)) (node (lf 12416589991) (lf 1572999) (lf 12416589991) (lf 12416589991)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 99516339658901) (lf 3424547) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450157) (lf 138548666662936) (lf 1450157) (lf 1450157)) (lf 972891882211803272) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3227987) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184567) (lf 123159530176596) (lf 136902151184567) (lf 136902151184567)) (lf 12396576851988690042896) (lf 61030076801067)) (node (node (lf 10625473221738958618640) (lf 3375485) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216672799) (lf 136903762043081) (lf 1153052362329948336))) (node (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 16912449543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 52232909938719)) (node (node (lf 84022336846697872777953286) (lf 3424565) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834789) (lf 102266795671606) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 59930430971941)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (node (lf 34638710399003) (lf 125358956118106) (lf 34638710399003) (lf 34638710399003)) (lf 5839151123) (lf 13429788191944442740780)) (node (node (lf 2617548835) (lf 1106053) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 9150562459341049888920) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee412887369a970d6c19c4d4983e2196436c4d15895234526a3c52900da19643cb4d458a4a11ea6a1c52508fd35063dc87e09a7f017402f80a30f2e1f8a69ec2e505ce2bfc4088b169a7720144048bb10cda2e1269cc5c9099e173a69bc1c503a210b2305c82713be22444db89cb0ec2182c3f54d358f76159c3f04d3386e607cc0aa4d318be61b72697c3bd063534b624f87349a57175c2e54d298d261b525f7c7b917dd349e25085ca9a4b08bc18e4d2385c610a2690c24b04e20b1439b4d1f8fc60b143ec4d1d8446346e121826e9a33091419e49479392251a68bc693093a173268ac7b70e69344e3b687109a231ed439b4d0f87ae3352686ca390ede28c2685c2350e6d342623b85a4994f25b4385888d134128966538a249a0f08d419e4d05903e340e62289de98f328f463c86b11412340c3fe4c7998f228f2681c377143134063398cd519ff30742da4ce393b225d2670cbd90b69333e4f78970998f21b43ff4cb993462662619ca35186628c2495c07f07c222ac4e2892a993b08bc38949fb891a1ca2358c6b1147a27ec61fc34b0fe529161ad8cd893f71ac451e8a45142228640778a0d18e2280c4fd83ef07da024c1a9833d049a28d464e8c3e995f1e043894c9d8826338a299c5310a6532561b38c92981715bc6054c85877a31a61b38c68985700ac0138c9c983f0eac18c4a458d6232e24c5c367192922be4c5888580fe22144574a1d873a0e22358cce10d61259e2bd86690c251ac666786b0910f331c4a246b1944a03bc63c8cff0bb617545168a210d620f4450c896712da2234481888714220d7c66c8ca3185628524b3c02b004e3402358c5d51442176c51686b1148a28640158027195e165c4b6888d1206221c6428a10910f1ff460f836b05ca2832358c5db145a175451085df143a00ac01380251a0632bc2cb896512ce224444389ed1286210433386b10982120c2e74d038056009c0128131118e221c4b38d018b2e32be31a8621195e290267fcc791976286267ec447095933ee3d2883c99f30d644004cf78cce210267ac78b00d933ce622899899e30d8c4004cef99be208a676cc5b17fd30ce0158029186533ae23b8710987f30fc3f74ce98f1e1f8a61fca0300461d143a08c3f143a28c41dc83bb081e159c0368ce78f161f8a5e5c78f179533961f88c7099c730fc3f74ce181f228446558a1899bf2f0447f4cdd978225a266dc6e10e5933661f2833a99af093439b4cd58ce62102669c5510fc133462508734987f1d0461f4ccf8686306450c4ccd907a332e622898c99930b340494cc791122642662c96d104622344f44bd597aa27b2661c6250d6914ce299883c91fb278c47e4c1f8052009c60f4cc18e8a1fd265fc68b0b9132f62ef87fa9337278c4cd4cbb86ea1ffa65cca3d196f0d243f948cb932a232a65ac79b0e6132ce23985a0919f276c4674cb1908214fc41f4caf901228a2656c07f02ca229c468c9dd11a132ae1af8c1889df13bc2264ca98b6a14f441e4ca78056009c652c5730b25328e1ac833a994311bc2d04c9f8f2a01b264ec6350b2d326e42c8c9986ea1ff264bc21105153256171842699270b8c2174c9193c62782647c88713c2208a646c86f0ff5322e4228c4511f532262ea8800990f17543ff4c8594320d7c1f8833a9907093419e4c118056009c6084c818d2e172263fc5d50ff531f642c8c7b86d61ff263cc86d143131de5e688fa98eb19b44204c738cce1722638c353067531be2e886950b9131b635085ce98d71d043fa4c6985c610c2482c7990e6d223e447890498cf0dd461b4c658f121f8a631c3bf00d931861aa833c98a3314451e4c5f911a25b262ec70918b7164c62cc99f139225aa62bc30f18ab25b4629c9951205314650c8c4f86ea3062626c9e312cd312e1b7880098932f7c4804c478bb63012622c9ef13d9310e1b38c41875630f261fca31187b08bc18c4c3b85c609aa61cc625104530de1718270986b122c3944c338dc21c22618c5690db523b64eb88ec985f218c616c35f0ff9307e60f87fc985730ac506491d91222472615c2e7185300a4013830e984f0d7c3ff4c258942303a611c483181d308623b84de983f0dac1878a0c929322344a44c1d92ea27644f94c1b86d6306643687fc927b275c49e4c178dd21faa60ac57b0cf612442da4c1386a63022608c5750b25303e2e985ca981b1ed43f04c0b90be176434a86dc98130ef42184c0786b20cf2602c86b0ff5300e250873a91ef23544e288f698030b9c1ce830a934727bc4d14bff88be1c225fec6e10e0d2fee42b85f50ffd2fe61dc806c97ef15d43f54bf58baa17224a5c94b13b624ca5f9c7150e26149c3c6806c97e31c54389852708f52fa62a88be88f871f0c2a8809297df1edc0494bed8dc61dbc3b04beb93de26da5f4c2d101252f9e07e80fb17c52f9656a80cb15e126a64e489a897c708e411d8bc5978a00325f0c0bf0b212f7e445899e97bb03e41984bdb88be163a5eccbd512e12f5e44388fd06192f564488964979f003410e8bce97a7229c43dc05910f6226a43ac87500192f460068bcf80b221d44ed8898979b27bc4834bcb8f2201b25e4c3d7107d2f1e25085c6978b01fc43c89dd114d2f0e453807e978322244f24bbf86c205525dec10d0b952eee2508bb9849a1cea5dbc22f0e292ed6580834715cd) (q (ReplayFast.packedGroup 6 0x1a7c6fb8abf1586199c30f80a3014237fa30dc69f010a020430d4e05813e02741a1834706922a2c54385d701c6055a701c0a1013e10bc21883d1072e2104700cd03104537fe3f187e10eda1e646fec81f0d83340c41e461b8d82186c3544da5814602743a38da49bf71ad44118df99922263a6fbc6bd010a020432686530d5137d637487289baf0434695469f80be1a7c02d8695100a198235ec05f00b6375c35e86950d3e197a35ec05f00b61af430d865e9be708bc1394833814602843f088330fb937c66c587e29bdf177c400488d81960c3a35ec6bd0d8222343fd8aba9bd70cbc6f0c9f3121727644854c6593e6269e4ec89a6912327dc62f858e911b187c54f8de115861b046eb868b154e15d46f58a8b0cce1af454b8def151e0d1c172888d150e028c050809f0fc620d41b98430911b028c05080cb0fea16444b2896d112222344e589030fd60c3c37b8c65155d37be30f80a30142027c6f78a87019616444b2889113da1f8c3f088350f3210b41e888449bdf027c04e8ded821a0d740aa4deb8d8237846f4c83110162a5c6f3c0a1013e020c0408c13081610b26f2c0a1013e0d0c6048a969bc704340aa4c138142027c6094de19bae017c02d86650d16198a6efc7890e2537764bc8995121d376e4b989e3139937662b9848d08be16d45ec858e9baf0214040805f00b6186c33188050d5937563f087e30f6a1e245598741155d358e050809f06860d246b14ce199c2363a6e9c6a7101e1aaa6e7c35f152d371e1b98a969b870ddc54b4da589be2a6a6cec0f90b71366626e8a9a9b2f259407c8d89912225c42dc488b91160c326bac7990fb9329e2b9858e933f028404e83631a9d222e66788fa911321543fe459b9b32365c3fe41479b2a2adc37180bf0b362a1c4448abf1aea2a7c0a385e30bee2a8c54d857308be164c4b5888b133e36743854147956e36542cd8a871aea2a7c05f86e31576051c55585dd0be62a8c54d85730e8e117c67641479576166c54381471546178465341478d5e2aec2cd8a871aea16ac2fc859b150e35d454f8573017e051c37a80a301420274526805d140e1fbc3a08d85156609c46c4820f049a2b0c1198a8f0ce60354010849b09b2113c2c98965112225c44f685b919aa0ca43f948898dc61dbc4448a9f1aeb17bc2f68abb194f2a6c62dc7470fdd22266538abb11122aac2ee85f315462a6c2b98c5a911318d440f89e5111225a44ce8d8f1b4a2a8a653cdc31aea17dc5558aa3153618d422f8ca71b1d166e37a80a30142017c02e859b0f2e303455d8d970fc536b61b787fc9b2f21b454b4d8f8ae616426bacdc3155617546cb8a9f0e1618d46d64c0d8fde1d0455987f3136f028404e8343069235d22cdc805012a02840518a0314962adc6ca80bf1b1e2b0c6c586e30242166c5558809154e19b44058a93136e2a7c2ce808500be13fc6e38999112225c44e58dd3154617546e78c0c9ba72934503857b0b6a1fac6cd848305ce2a3c2268a8b01ba008405180a1010a020c3f087c51ba3094c39d4dc7812a02840518a0314962adc6ca8ac3155619b44058a93136e2a7c371808501061c1c3f087c51b9e04846e88dc71575374605180a1013a1fb430087f309b20d0c39982709b9f17542e98abb0e8e2a6a4dbc6e30aea18842c88965112225f44db83cb0ec637363cc87e09b97017c02d8dca9b5b31642cb459b9b5a028c04f8085010218146e6859b0ba21ab436d4dcd8c0a2b0c05f8dc315761bd4051809f013a0214040805f00b6281c54f80e90aea007462d847f1536176455186ad0cfa1b6c30f859112ca22444b885b5090613626e1c5db1b862a8a6e5c59b0cbd363e55b8d8f152d316e6b7845f18b536763b68d9c9b931e6c3944dc799322a5a6e2c6731079370e2f885e715362a7c2b9845f1b83316c3854dbf99ba209a5e0cbc1133936f6050809d06c609ca6ddc7410fdd36e63cd872a9b6f0d4c2184db588ba1c126d9c57d10e936c640486ac9b5f219441b4dad90122a9a6d5c867106d36a63b788209b4f20145614da58bc2175c54d8d6f153d368e2bb857917a1368643087fc920f241c4f788c49b3f02fc18e4d9d8146028443087e29b370bb43f54d95842e028404e8d95157609cc6ccc375152d365e2ef85d51536117c54f4d95842e028404e8d5f04e5364e41e8d918f321cd26c7c0a301421db43b787e310ce2afa25bc5bb096e04ba43cc9dd10f12f4e5e9807e9b1b03e42dd4d8b90ce2a5a6c4c0a30142017c02e87b510a61e5c3ee4d878ece1d8c28584ea9b0b028404e82729b072b0c6c0c85d152d35fe1b782729afb028404f83471ac62a5a6bdc0c7061932960658ca4981b1fbc55d4853814602844298c0c9133226402c4d79868e2a3a6bbc0a1013e0d0c1a3842707ca2a3a6bac271049a2a3a6b9c5731ae3032c2c84d6f8e8e117c3824d6d90e22a5a6b5cc5b0e0935a622784d89acf2a6c43bc745181a2aca43ac87710e9359624685b49ac735745474d6186860e5c2188a969a7f028469f4d5f86861fca6aec3f1085d356e065830c9ab3117c3828c590b1d355e03f87a9115a26244e343cb84ee09f4309861102ba058427484e517a10f261e580670791355637086e317461eb45d44d539046277c44889ed1791339e2b68ce69aa30d6c6a7c24d04e1318e1e08c629a9b148c28f871084a3) (ReplayFast.packedGroup 6 0x24da749c0bf06193a464ab893593ba24d2747c5f710053a3610882329d17012c0a64e8989061cd2743c04b0bee0552742c625103d3a0e10b823504d53a063f78b669cff012c26f4e7d8bee200273dc2390dda1caa73cc817102a2d745b28e778cda39d63cd883c9ce708d413841c38ade1f8a0cbc1c3032e07da738c86d16cd39961ad8e6518322d9a737c57b16b939b6438856f0fc139961ad8339049a2d8c122824919b2299454f8a230fde1d043a28b61168e39945758c3f159e04140258e490042024c24b846d1cd7159c26c4e6999ea1f8a733c49708da136a732c35b1881398e23a87109cc30d0c1a38aeb0756109a67ac78d19e924ee4ed893a9cbf093419c4e5d85da0f5c1c44e5b97922c0272cc2530681101e24f873a880b101c04684049bcb27944c8863b1bca208a72bc3df0d0e210272ac4ab0a8615443ee4e5387f22fa2728c65d0cb601b2727c6570cb201b21e3c06900d60f1a726c1d50811392e18e8319034a03a2724c3ef02120cea5f8cbf100661c52723c5230ae135663708d589c8b27343f54e43844a1c4a664c0411991390622f8b309c7f0b643de87e09c7b00bc01985a49c772cc471cc57517b5389e22f8e26854b0a941e34e3794be024a71ac2e705ca2bfa719c5d50b452fde22f8bf70e0a2f7c4e84e3183a2173a6edc6e10dc62e826cdcd9b1bb63672452c9db114938be22484fc99731ca465c87049c5b1fac6ed85b49c5700bc01985a69383276c4e04e258906389245fc07f01fe22ac4e288be9c530b9c1854e278b1e31643844e2581de16ea711c8550ff538863b7881e9c2b1eb439a4c218bd63082702ccdd0b1d25a64ec896898a73164382499d93b2267202fc7f71012017a464c9d91191278662989f480bf38144f08abb1546016c02f85d50bb61992702c9e115762a5c6d2c86d0ff525164ec894493c32a8c050809d00b6017c6cc8da50fde385433289e11c09385e2e98bc69c2b186c05180a1013e02746b686dd0bb22a6c3a28e059566354454b4da58fe63694547861b0146027c02d805f1c0a0d243328a870bba1b726d2ca8f1b4a1fca6f2c18b0d69369602d805f1c0a35b43324d9990121fda488c9311221314e4d4872893c31d043a28aaf1536174c6ea4975845e09a2429c2351a9520d61b984269067278c4f047f78c36028c04f805b00be1fdc419865f18a6198a419c835155e385455d87f70c36281c02f8e1710662a8c2e384a7094211f46d287ee9067385455d8de50ca62aac55386690af6385c41a8aaf0fee028c04e883310a61e64561883d13e627644ba85b50fde120c3a38d989c3f123470ec5b50e52386e4d489769c33028c04e8a4d010a137426f846b095d385e70a8abb156620d46dd8aae9c2b38543fb87fa9c2b21846f24e1198ca20f255bc0a301421db43b787dd0f5a2ada701c2470e6d379630d87f700b6017c6f24dd58e8a37526f8c799107d20d63fb883500be016c30d8de58146027c3308d6d0db927864f0881e9bab308454d4dcf845e2a2a610c0a3013a30826e5c84f0b69314e43286dc906b1e2405180a11be11fde02d805f0fee1b4441a8aa30ba2372c331496d92da314c1864dcb814602847084c098b362aea4b8ccff107921de6ee8330906b20d455d805f00b61fdc2f386630bea2a1c54f8aa70af61b4430f8c09158619f44b88a8b10ee2a5a4b8c0cb1b1e25944f789711b3a2a3c6e787fc98131fdc41a8abb00be016c2f38dca90ef028404f836b181120d6553805b00be20d433e8ac310ee372e4028662990b1b8c3834be786622f9c19748a9915201fa43bcaa7106a19f456187f70da2028c05085e50ca62a6c64288770fe9360607c8d67891a16ea41ac7f31ace2b0c3fb86d10146028404f83431b022a5c21888350fc5304e1a4834b152e2a3c6098a8a9b030d0c3fb86d10c3e2afc7018a969afb358c54b4d678fee1b4405180a100b6017c6be87f51b02198c2f28d669b031b446ea4d7d8fee1b441a18d7d15163794642c7f70da2016c02f86630bd22a5c6b18a868fef2a9c04f809d00b6017c555865f0cc2372c6c08c85029a0d0c6d385ef1576175c55185ed1536187c2bd86690fee20f43cc88328fef27cc4f689d913de25d44c685b50fee384e25c86b2990b028c0508c8515762184708c82d0fc537a62bd86691b39375605180a11ba932165438c3f1516027c54b8867190936060778805158636043368a4b012a187c09085d7154615ec2dc897312e225e44f189ef132a25fc4c689f70c261ad43598cd5107a06040d78533057a362e03f88ab138a236c0ef4d81900a2b0c33680ef010229345438d8b154604742bd85b912f226544fb8de91b022aea707c7990fbd3606050809f19aa0f4454b88631b0137a6050809f19aa30fc1e88a8b152e0ef41a984269b1717546c58de89c1b0f442134de995762a1c61f8de91515382e66586b4932726544c94e0988e21c42703c84f0d6937fe42c80a1013e0fc46c0c35f085d1a9e1cb88228d3f0e74411461b8d3e360430d869f0d4e2a5a6fbc7450fdd213e667898c8d4f028c050809f0d4e37dc217884f0fc137de1a1836b0d7b1fcc55d46a78142027c02e805b0d4e0fac1e784311abe0dd455d46a78142027c02e805b085a20441e7461b8c361af404280810c9a194c353469f8c361af404280810d56190c356461b8c36))) (q (ReplayFast.packedGroup 6 0x262653b80209307296c010497f94da0082497ca4d004102260448020810f021c010404380860082020c041004100f601e80208117022c010403f807e008202cc92f00b10036497800c918724bc4614897925e225a03fc98900fd22064c4888091832624460489f938a227a441c9c5110521fe4e2887e92fb27144da48b193ae22c243ec9d710f925e64eb89b2922f275c48b48e993ae23a245ec9d7117922de4eb88b6912b275c44a494d93ba2532479c9dd11e5239e4ee88e6916b277445a48dd93b62372494c9db125123c64ed88f091c7276447148a393b2228a4b1c9e31c8922ae4f188aa92c3278c4bf491f93c6247a470c9ef11c124c64f7897c924b24c449248cd926223320cac995032902d64ca80b492bf26544c1495d932a25e228bc9c90a2d22b64e488ac8fd727543f5495393a61faa471c9cf0fd523864e587ea91bf27443f546f3932e1bca2c2c9610b0923764ae858491af258c2c248b192be161228bc9530a2d0836471820c915b238410648ab91ba0832451c8df0419065646b8194816b22c405a407f915a01fa44fc8ab00fd01664518058913b227402c4883913e0162006c88300192206440800c90ff21fc006487d90fa0032762c6e317ed32e63708cb89ab31d0c6ac4be380722f8a72ac0431ca93a361a587f49bcf0ef46f34cb58dd232d2729c0431ca53a1e1bc8e869c930d747244d4990d235223e1c0430f85040601b810083bf02640ef40d1804e034210fc029043d0886014822081ff00dc07f423f807208fa11ec0390479090601c8240892700ec249449580761252232c02b08c9118e015846288cf00ac2334047804a011a2b0c09b0ac1157e04d855e8093009402440cf804e033a73cc29f1d19391e0518e4699fb010c67e4d45806635126a1c0331a8512be02184ae8957010c25544ad808612b22b8c0a30ae1039e01780e681d300bc07440eb805e03aa0fac09f03e907ee04f81fa809b00f402641f7813e07da5f4c04317d1045e01f8116823300fc08c411d807e047208dc03f0235047e01f811e88f700cc23d40ed805e03b20fcc09f03f1095e020825688ff00cc23f447d806611f2240c033090108ce0188232832f027c0cb4e2f8a3638ba5f7c04b02a910862108a65153e0f9c1f480931cf23b141718bef1d661f8260bc6db0daa07cc2ff49cd93c6273460b4ec59d922d8c21083e5160a3b345b38ecf1d893b460f684309d9f36ec5b34ecd9cf21ff274ec5530a8a1f82740c7db0a8e1f8a73cce811cf22d82740c42110da2d9c1f28e9d160939e62108e79153e29941f48bef10da2d9c1f380930e6a127c62d8b469cf310841f28e789ce336ec5b14e65809613724dec34517b925c6223873a884310845a38e81137a2d9c7328971160926f664c8421168e3a047328b05137a2d844368e9d16cd398666586b8937b1d1c73848a7939226f2210c8a707562bac2108e65160a32647638b66988312842ec84d6914f108464c88a6884339945828c41084610844368e6116cd372e12e84d8988321b4453cb671abe2d9c54f8a651b96229c5f782e31cca2c1421381e7159e0d246204ecb87ba20fa734c04b02ad372e7408a9f14462d8c7658dcb075e0eb40368c9916ce1d04171856b1cd22d826e5cecb1cca2c145b18e811b960dd46914ecb9cca39e65828b631d0221b46e5cb670e823b124f6c22d04e5229e7408e65160a27b44538b4719322d9c4b8c74716c239e462048a793da229c7408a9f1446205c4088b5d16d632645b38ecb075e0eb40368dcb19a21cd45ad84830af619f44b84dcb85c6372a765c2e313da10a4764c34306ea31024f6c2e31d023994582886d16ce27b45a387471d8b2d8474ec7f31cf30d0c1a38e9c93db3994582886d16ce27b42118e619cc2310247fc9d911fd372e54f8a2316c61d042b58b6119ea1f724f6c85d16d6229c4f6887116be205c39a8b5d090612843368b5b107a15ec67f49ed90ba2dac4368b6710ce21c45b48d5f16be2d8c21381d9102e39e45ae89ed0cda18944f7898d0d6926e64f189b8914f0b8c4538799153e288c6e583af075a3a7c0364dcb914e1e647408a9f144610a4216837516ce372c5a387450e8e2d8c5b08e9f0fb61f8467a81f10ae23ace2a187349b97229c214836715d60dcc567837516ce1e647408e65160a20445b58dcb102e1cdc39a8b5d046a120c2508b5b0cfa3a626e5c79916c61e6c3a087db16ca1e045b048a79cca2c14171886d16ce229c2118e610fe531063f98b66914f21b45b38d5f1881226e75b87a100fe229c4ee889b1d8a3aca620ce8110da2d9c6e5874716c239945828c4115d63b1e1a387f29d8b1ddc3ba80589b9721745b5887116be219c5b4886d16ce0b8c3cc8b47102e20545ae8b650cda18943cd8b631abe1cd42138483094207645ad86b50af6372a761c46d08993b062bd8b5a9d7f15b436d4ebd8f0a1e1c03648a5914a01fa75dc2a1051537d62468df49d73155c35c4e81989e3a0275bc63b1d6b0e944114eb39042207c1d283a30c720162758c2bd05760cba757c3df1d5b19e44204eab818e0e941864ea983220c32450c05913122282753c67d1d4b15ec2da4ea38c4a2d72750c6d30fc53a7e3ed85230fc13a766208aea9d3707242174e9985ca03e41a283331bba16f274bc1f1085921e643c800c9d2b199c2e7493793ae) (q (ReplayFast.packedGroup 6 0x8141104f81819604ba63cc027004a31e46148f811411402e37588e2a01321bc6134f3383e63cca803c61f0d3d40164ef89310c21400e49289ea9e670d7479950018b263ffe62f89529ffb07cc36c4ffb9ff62f0a457c6430b451a2645786889ff73d9c4704ff998aa164a7fbc6970d263d0264fcbdf11bd1e4e3c98c9e8c373fdc04f80a30c361b7a7fbc09f01461b727fac6530b453fce01d80370b753fc602c895a9eeb0b9c1cd8f749fdf0e5c21546f3801a1bca7f6c5e50c863dfa5e3c5d9178d3fae31d8fe98742208a233c467126e2272091cce312d23d240918d8e9fcf113c6534df99bf2207a7f2c39f10413f8e224851b08f93f866fc86b69fbf37e435d4f919f221a7a7eec89511393f6e2ba858e9fb3219c5a24fd7890a3f3a7eac5d30b413e162eb85a28417082c7c24fd399be1a7a7e8ccdf061927863d2848b13c233ea7e7c57d0b693f3659e8fcb9cea2cfa7e4c813167d3f1e7958aa09f8b1a7c6fc86b29f87054c0aa819f03f13f062f188009f7f15cc2da4fbd8bbe2f1a7ddc93113193ee63c087109f6b189c7da4fb797521b8c5cd4c2398461ca27dac15d0c25093e12783389f67066405c80e69f63219c5804ea985ce3aa2656c2e7061a0e241c380c5037632b2754c39b1d513ebe4048bae9af70b9c1cd8d7a9f5b0e7c4108297070d3eae3d28e7a9f530f6c1ec8bc29e230bb47884fa790820f641ed8823103e1acc7ab839f0a1e2f4a7d2c0ef0b913e8e28c85709f432a2c00a8019002e265a7cfc8db0362077a751c6351d453e760d181569f371894336869f1a0621027ccc4ed12a20164524800c8a0b14143594f978a7211145e240ad836e02b40b24f958ab61224260498791a20592320c6411106261a7c9c01713653e265898f8915b93e464f489930d69157631c855c9f1f16f42da80b101fd3e1e43d8f8717853e363cd8ba29f17156c35c4f898cce19cc7958b769f0f19dc7ab85330c723b9435c4f858eb20a027c1c4770e313e0648188cb025d3dfe23b85a09efb15fc05685b89ef711c42d04f7990262ea22c2c007001616127bbc1b30d693dd606683109ee7178c7944f718af203142c84f6f9352237a654c68519513db629e85b49ed71a1467f8cfa9eaf19dc7ab4f698dc62bda7b3c6e70dca21e27b2c6731e913d8e3cd8b8e9ec315dc2bc88788427084c1444c73921227c4198884101de31ca7afc57316f53d764b68d8e9a4f17846934f5b84a612a47a04f59914a2f0c44c8f3908c2165a775c3311d623bac0804f578a661aca7aac4b30d713d4e3718b749ea3032c7a7c45f0b2d3cd65138f3514153d3677b8ee50d693d2e2bb86ef11c53d262b985b89e8f15cc4714f4585ce0e6c066830c9e8707242164f41803200540204cad856e32b279fc9550abd3cf63148ede9e77113c2c94f398c6e18cc43d458d861e1f942c68708989331241874c578196315c6b84f378aee15e443a4f358bc63bc25edc5750c422f6a799c10d02a13cc62c1887c9e5f2ac453a8bd29e5b12cc3594f2b8bae3ca608685c89e4f1bbc792c58112c53c8e2eb85a08abb15743594f219c2e3094668855303a61aa278fc7890fb13c766a685709e37043419d493b927624ca78cc5830b02057c5e24ef58ae627cc4fb896919c63bd44714f17924226041e583869e2b307441e4f13819618842c84f1187ae0cc2787c6e90f36258c786c9f110793c2e2a884aa9e1311c42264f079d1216d2782c5430ae13c0e1ed83d917a53c0609186b49dff05845e84efd90f222ec07f4efb900e2cfa77cc9c70f513bde04d80990d712a9e5538019002a005c4bf4ef5932616d422086b29ddb119400689388883110429785910b1e0314259850d1dd93bce17389629de30ddc3ff4eef92622fac1e587629daf3b5c0b14ee38dc21b9c7714eed88ca24cc49d88750dda1252775c8bd11513ba64f78ee792c627c2772c1df1106236a771c03b0a6a1254006893e9dc318cc76fc4610b1d3b764028b9c9db72bbc3348aec9db32d7c5ae866916b53b5e4688bc29dab15ec2dc4ecf9d9e3b4c5be867d16dd3b4e336867316d93b3e5ca8b7b0cd22e2269dcd3b17213b36176832e9d93169422385ca9cf32e443128b849c8b15142a784dc9b7313543ee4a8181ca0eec18d4a7d81f216f253bcb110ede2c32538cb950c4a2e22536c1c903ed29a616582cf0429152e2a7854b0899299603280610cc238aa52fc043007e172a08ec1d30239296e2a784ae94ab1ba46dc4a51971e18945c14a4d946e2c62521c3d7160128de4f78b0094572eb43b78b9e828f051c5574a079bb61dbc38249ff8dc61c124f7c3d71081278e04686aa93bb00c4017831c93b72e2c3128b7e93b32b4c07c8b0893af275433085a093ab16940d385a093a7044c19d49b592fe18944da473f8086010439f45b18b620cca4e8c5eb1001008651380209397288c4e549c9943627224e2ca43138926d651789b4936728fc4d94997941e265a4caca0b1329262651b89889307285c4c1497f945625fa049ca07012524be503892e807b00b401e49cf806239e2026c02d0099011e04b80468093025c0244047806a011a024c0350091024e4ff8092803300640494017802e024a00ac0150125008653480209397299401049c994be00824e2ca81004126d65388020936729f4010499794aa00824caca510041) (ReplayFast.packedGroup 6 0x6cc0da8840940b0d744fec10d19b1277608685dd197d00860108a1a939714bc2b045318d7614c42af49c581f23d224dac62b104526ce2ba862b0b21265e2eb85a4932b14ec39449898d0a12242da44b7819615cc826830d11f6240c66788cb096d25b6065896d1ae525fe2ba8d730cfa365a1d4c12f120e0cca017c3770bee331a010c021005e28fa018cfd1104100be1ba90788043008401780310752283c1d5831e924f0a2c3dc82c70e6d21de3d088a490970f7c19881bf10811406288881e81eb0f7c07a833087533b1c509413d868e046e3a387f08127254c3f58c5f111e164c18787010fe900ce1d48883124d00b624f84d88047219c6914021942600840118a0b06e641e2011c00f0022004c65b89b28043003c00880130126271450b8033148e284c8488997005a28bc09e8501068a046c01080231396175471e4023868a19b41eb82ed140a27f401186210aea35c462b8965188a2f3449888e1108a0cc430882051d6203d40788f968a03003c008801301262714431884a827b003c00880130126417c4e2411b942e0f5c176867320c100b6008800f002642444cb802d027a046c82f413d90c632ea08dca1707ae0bb40098011001e176c2fa8a27132a19f48304093942e046c5098033027a024c507417d86ce0c7209ec0130022003c01689dd005a0e7452383d705da004c008800f191a176c2f385f5144e288c4ca80f901962f5a016c02f005a0d0c1a28347141628fc2fa9028823700cc5238a1714260f5c1768a0513fa004c008800f145e024c4cb8f9b073a38ac34f8d5313ca277c47f890b188a24747578cd519620e241c382b71786234408d8a3f027a0d144368f34827b0c3419881830159024e01780130022003c018813d063a357c4d94063886e13aa019ca13002600440078033100a018c08d89b280cb0b6c2164063801e004400989c50cce216409e8811132e285c40782e5073a28ec031869514ca289c4ca888b20e6272a031c00f002600444bf813d132e26244e2406181f221dc6ce403380c6284c0098011001e00cc40289c480670044007801302fa265c4da8a2f00660d1c1a28a3f14ca282a019c9b5145e206c42e885107e60fd404983eb142e0f44008800f002605f44cb806100ca2034407850112fe00cc50581f3146630c2019c2e50066287c5114033806600bc2d38e3d0ba2289c367857b01f21554198848320de243a50fc575143d29961bb8bfa936b2174008800f002605f44cb89b514770d0c1a387fd147d26d6357881b10ba21441f58a170022003c009817d132e0b943f98a3f101e25fc4c4ca65144615d481c80cb1097282c423c3770ff9107633a8f76881b03f42dc417d805e00c418e831f02fa103442843a79106249c1d3417d805e00c418e841d063d018e844906907ea284c03080130022003c4028811108e203c42589c5142e05f44bf82ed131229944da8a2300c616ac08d8a3f1e6a04f44cb8345143f032c81c413d805e00c4845411ba11e1fca031c00f0022004c5118a2f142600bc0168a270cd2018c09e81d70236055c1a1837713bb1fcc4d9413d805e004c008800f0062079c4ca8bd9141e0c7420d831e80c7289c00780110026288c509802f0062018c0f389950bfa2f64846406380c6018400781d7023604f44ee83cf085526264078061001e20440be884b108e201483483f5142601940f581d71312046c50f8a338cc617a471e4a1f8db61b6409e87d1085d26264088a1705da003c0098011101e25fc4068a3b100a2714425884700c200cc03280312126288c33186db0db2176c2ec89b3143e1ed43e489890e2e1ba43a28a330ede2fda844c0130022003c402880f12fe15ec2ba90890041424e2e88e3ca113272c8448e3ca12300bc01883bd063d423e1a1834713ba283a846ca0f21170dac18e50898ba22992756c3db1d59421e2ba8590a10b064c0c78d8ea10717842e4508184960b5c169507f84920fb419f4e2b80260044007861f0c6a38ac4e546f999221be440f507d8f5a334237ccc4d12c61be42c7507b8f6e1cda83cc02d006241d2834c7bd20d11b9e37286e710e941de4b685968fff0de43ff507585c609ca839c5e71c7941c64a9906f92ba3632445c5730196222c6ce506d8be21fea835c15702a607140fc50698f76024a833c46108b22f42832c8e113bd2f662b98d9d17b235c2831c1d90d6941860098011001e03e4198890f12ba36742bd905f901225fa82ec5d10b45321610e8c84a0b7038c18d505980d2019c3cb50578b76386e70d872ca0ab123c2488bc4a0a70f0c1e2806ca0a324443f5504f8aea3c4a826c573019625b42c9504b888e12ba338c67114f92f5e1988bd712114126159820704fd411e4ce88ff0e0e41163f3830aa087141c2314c9f993e1c12820c2e911c52f3e10d8bcea07f0e8c3bd8820a07b1b9c1748962a0770d6419c5039873a18ac81bc30d18aa164281ac1cb022d40ce19882b9066512162be84850b7540c6126836304dd40be06082eb06192fe65408bf8a05b012c26d4fd588e63f52815c017003200fa814c1f302ad409e4098b84a04b1eb439b5023842e3002694c5691a5140862e5854f19f9407e2a88cfc984f179c613501d889e1c4280dc4790e21406633e8b70a02f15b436f50158aea184a809c0b701cd404617087dea01f08041498280a01b)))) (q (q (ReplayFast.packedGroup 6 0x20fc15c90da812b051c5558673199e3114525809514061fa417582e919aa20f465485b910fa0af4857459b810a020c040882b1f42166c55d8c3f150e20ac54b86f500ba0dcc86a8d849057166c55d8a97013e02744158a9f1b9a1fcc6dd8a9b06862acc4db8a8701c617b40ab482b90562afc2cd8abb028e2aac31a899f13e232446dd881f156e2aca4cfc59b15762a5c050809f133e0eac6f38d5f084d379e0a38aab0106020404283d1108219b46ccc817154d267e0a38aab0b362aec6cc8a8f1bce1e646e28aa3133e1fba6f3c59b157636ec66b8ab29b33051c555859b15762a4c54b8bc91a1e1e645518dcd1b762a6c6688ab28d7b166c35e482b952e0ef441c8d99101620ac6f34d999b3236ac54b49bd85ca26f2871c01d01cd43864318c98a1bf380441f50dd8c6a207a7c5c5ef100120ce33985730c6a20cc2da4dbd8cee3e2a4cfc6f500ba267c86e8abb06c636f486ad0d5046543763a0874715662eec54d499f814202744cf8abb0e822acc1aa8d4e933f0d6440085df15361d0c4cf8ab2a1b71b8439550d98ede1b8c6d48707072e085c18c50d781f227cc6718f48a1ab028404e8273041e09c2869c27304e2083c1194ddd889612b26b6c67317ba377453e461b8af619f46b241479ada051c54f861b0bce179455d90ad9536373454b4147952e051c85685f50be62aec6e68a9aa17f21047b6c1bd0b713736050809d0106020404287ef0fe61d143a3834315662abc6a88273151e08bc1a38fa0906720cc4b94d7d8c7e208a6b4c63d08b6163a6b0c09f013a016c0ab8155016e03aa0a3c147158635b4543859b157635f43f947f78df211920a3cd6d0146028404f81470db6199c3fb8dcd10791fde3fb80a3013e35b40a386db0cce186c2b989f312d2338c2dc85b50906166c2b98a870b56161c051809d157617fc3f981251ad2164a0a3c147157e35b4050809f0c3e166c55d8f6d13e232443f98d6110453db62cd85871ada186c3fb85ab0bfe2aec050809f0fe62a5c1a1842f1cda37c61e88df0981b30342c74df381ee1a1c2dc4db186b6397a6cac53f1ed932a66678c45195136263d3883e8fef2a8c3fb8abb10d642fa609c9f313e225a464890b50b1d30362278d12951733744d947f7950e1fdc6068aae8fef2a1c050809d0fe60d0c1a58df315151c365438343069630f4545414790ca1fdc051809f013a186c36d866721a21db42cd8abb1b620d0c6098a870bba17cc2f48aa315362a7c2b987890f062abc6ca814708be1d1c0a6870d01de36244cc4db18b362aec30d90d3155e36c455185d902362a6a6d8c0a3013e1fdc36d8805010a02042d58db0a1a71e24868c0a301421f8a3fbc6470fed392e18e80b71c95433e0ed86b4a19b1dbc38349758142027c04e8083068605340828a8f04ae0d1c54b897515153fc67f8855ea197255c2af50c982561ad2863c9a913ea3712862c6352187117c38290c197be279c40f50bf8bb6186a85ec96312122f7285dc42f07d60f3a85cc9731b3942de2bd8ee7144d42c6255873484a742c455985ab0142027c04e808104a542d62278d13103d094e3f98343136e094c1388a87003a093408f8154a1671db43ee42538142027c04e8081068626dc543815502ae02dc08f892f04a609c2858c5ab0fde1c6c051809d010a1d148258a9aa15f06f445450ad9ada186a855c0e30b45412e26e904b09bd325e1f2835300ce42a40cc819f072a109c40a82bf192e0c62854c3530635429e17187da8b631fa42d850a5803a03a284fc31d0632069484f50a387660ed403650a1863a0c643898715034a149c84fc2ad00d914f6339883d0b6a14f424a509d875e05bc0d5509b8baa168284cc529035201b2798c5811e61425e4b08611202a210429c81b9014e060c15e889f11522f0c46a887d1ece058c17989629daf186430881b9030e3b5a84ac5a70e1e0c7a822c99d11fe411438450938ade179436a50918ba2171a847c24b0e6d36d63bc8db492530e741d183e112522262846c55d0d661ad42ad818b17a5422e433908985c61f8a83cc56f10e21b7a7e7c02b00521c326b5c059137e1df25fcc45f1ad510d621a8fce801f003c5fc5053801e414a7fbc00f1fed40ae007902a8f27003c3c94f5b801e3d6a7a0c00f1e8102260078088810f003c043403f801e00fa045c00f01150106007804094bf003c52f4043801e010a39fc00f0e7d39460078e5099eb003c67a4e4f801e393a75ec00f1d79392e0078e4a9a8f003c6a34bcb801e2f2a631c00f18c52fce0078bf280db003c03650738a4e11f2837c67d107941a628d84fa9fa70a7c1444415877a10547e95061833e10b282fc8051016102a814c1a303ed3f4e0cf831a92eb0d9c4ba4f978ce61aca5e7c46108b22f3a7bbc7ad0e713cd62dd853b0b712fee1ad8bfa9c7b086c174830e9c570d6c19f4c2786c61ff250dc86f184d00867e98c008027072c08c40118f921b6a007c0130022003c50d802106b627226cbc48d1a4715ec33485b4998f1a842e44cbf8d062102646c3a5018e0c4a62bc68519f5286e83c8a1a98630b042174bfb87ca397a523c57b148d2f5e3cd883e94cb03bc6834a478cfa16e251fc5690fb128ee0ec8e8a946703bc517c3d10675289e33e8840944715ec33485b8942f21643fe4a138c6a329a507c8630ff9282e2b985ba836b) (q (ReplayFast.packedGroup 6 0xd2457150eb90e2429a872c1f30db90b5616a87de9f430fd41f98fa0a1a30b8421850c380b61f6c3ec82e10ada393c63188368223044404350af8eda155c3ec4ff18c6a19cc6ec857313e627c44fb896919c632444c98ca71b1e16d440f88231f2e11840c784910ef63fc26fcc7e10fb6155c3b68df90d653e8e133904a8a8315047d150ad93e22f2283fc3d705da0cd282ac103010d410e02d86cb03e23af43ef50398492352a81ac9691fb540ae123826e9d47117c751501b84aa1cda7f3c3d71fa7258c7a0c9f110891b063608e209e5f153c0414d57988a24c4420883d0c220af429c8d569dc717c46d24ed388be1234751c743197138de2b98d589c4b2b941768ae29c3f19a43594e198ae637fe832881e9bbb02ec0bc4dd580b600548154dcf9d462d7c3158b7c9b93042c2e44d8b84920ce20fdc1f903f6067c025815297cf15cc71687eb0922123c4888be69b0b0fd45a14d79895e358e26d84dd0a3e11fa6b0c1d117d133260258272990b012c1384c21859e02025e7c1150b91020602d808088831f942204abb8e862aea561c743215d2a8e2ba8aa291170b944454a078e9e281a55fc773190924a61d2892895771b848614aaf80522f3a555c03b20a92a8e1739038953f1d1470f4a1f85ce287a445c34511152a6e04c8d8a952f28d47974a938f16406a547c4451dc52a1e3748dc894971ee48474a0386b641fa431c5d11fe90b1e21b904284170a5c1054213858e084a414c5491bb91cfe1088fd28d7b02ec81a459b889e135a0a3c4db0a86137a051c05b1c6d0286696809c802702ec009409d80b6005400c80170e7d02161268ba28107016c6644081802e3d0202ec8cd12dd016e0428083010202747d08a9700b62aec35e805d150e0d145478c2d0142218c55f40a1952e016c55d80850106020404e8fa10d7a01745438345151e37fc561859b155e20a454d83431bde2a8c6108a9f028e2aac31a8d8512ca25a466789e50d3e35e4549405d8d7a0d0c4148a9b00b639f455d405b80ba016c54f405d952e358c02e876d028e2aac31a85870b3620a454d80850106020404e8fa11496028c0508a030fe60d0c1a58a871ac2178455185730fc61f7442e87991586371433989f31dea25a417e85909b9b0bb41994dc786a60fc419c409d8b362abc04e8c9c9b870f5c7664d99817e0c6a6c2c05d0eda20a454d859b155e1c446c28477153d36162cd8aaf028e2aac02e86350eda40746534829952e0274414886d21a135fe7f58f029aef19b431286b29ac7027455f80a30142219c3f14c09989a329a414cdcd15751c3633982538b7a307466a409f821a0d5c19e409d8b362abc3b6878900ba2afa04ac01d02f1017604a8aa300ba2aec0a38aab00b62a7c2b98a970c6a028c04f809d04a62b0c42e881f13ca25a46718ca70b221fcc6e6844f017e0d0c6b18a9b1aee2a1a129c1471556017455d805b153e025455186350146027440f883304a6279424185f912d23f9c26c405d952e306c02e4095952e017404a8c1b1575025654b805d00b62a7c0a38aab0c6a166c55780a3013a30244f289690fe6025405f8597089e373454d84df0e2a178418b870c812b0d0c2cd8d25155d017604a8a9700b62a7c0a38aab0c6a207c4f4899313ca25a44148343010a020c0408fa100b62a7c0a38aab0c6a206c6558a8f068a2a1c6b085f70bc6017454d8aa31586329c3398f2d106535e666c80ef1ec920a61a18085010602047d0805b153e051c55586350146027c04e8abb06962a1c54b8d61105227944b48ce31b9a2a6c2f08aa30ae6363c65380bf089e35de0a68e2509b120a654b81471556016c54f86350d3e20a454983971aed025604a805b153e051c55586351abf25a44f2881e812b02544f28c0980b62a7c0a390dd155502566048a93010a020c0408fa119c6357c02d8a9f028e2aac31a8aa3194e15cc2cd8a4b1406204440b8ac31da6207c419843513be27a404a88e1132611047cb4d5f98122a4c042808301023e8402d8a9f1abe032c4d98d989abf1fcc55d805b150e178c6e14c098fe62aec042808301023e8402d8a9f028e2aac31a809f013a0e74173882713ca25a447f830d017e032c5438c090ae62a8c2f1837902ad30266008217028e2aac31a859b155e163c227871492eb0e74018405f81960d14186405d80be21641ba805c80b7016c604405f8b362abc050809d1afd016e0418081010a017c7d0805b187e2a1a497c67719f5016e2cd8aaf00b6357c112892f1af2035c4ba87f29abf371c6c24ab381c60db418e405f8b362abc02f8d79156637543f7405f8b362abc117805f0b3a357c18e405f8b362edc557405b8b362abc02d801d08e2373c2d5805f0b42169c2eb90e49b9f166c55784711af242b438a8e190bda2a1c61f8dce9af335e46044d7f845e35fa874c39d104135e62cd8aaf014202740418081010a1fcc1a1827304e208bc1268d791f41439e1b38318a1cb2edc07350d58bde0de440045b18b623672862c235120942ee4368ef0a15f1b848624dc39b8635826f3c3790ff936ae2f685a280bb028404f805d00b642ec2184da7848a0ce26c1c01b01d534fe1b685ed01c639a2338c4910ce1166e6d38d3f0b36360a6d3c59b1b4d34fe2cd8ac30dea028c05087e10f5e34fa55bc2e5066526de1f88d4a933f0ec46d5482b8f4e) (ReplayFast.packedGroup 6 0x222c56d52278f7a21749134c1790e2305a93bc9b90ec549d61d591c8a4e72cec3b78b3ea4e318d45b2526f9eca2dca4f1c09113c549b65b19241a4822e92935c82324d3483c58c526781f23c42932cb2d164618d458e41cb83a6072a8dfd1bf1761072e0e5861c9ebf3d7c5b55263835601b2930c0e122b5497e01f80411c5549765918673163d496e1aa8318a4b32ccc5a18b3914262cd292bc1b902c949565b98d9d15b10a061c68389056a0a02929cb1f24961a7a928cb031aca2c3a927c2ed1c5941860d29060a49b3bdc554524b96de18d45ad524992162482923d171043d49161768b12a3f747ec57f5243816e00fa920c635171948fe1a3834b158d48f64f889ee82e705cc043523b84560c6291cc54d1c5d48de0f59078a46b0e741c64a5f8b9602dc52f5233968a2cd46e28b38a4632de45d28d6516ad389671a8e24a45f0f5c582522d9baa0cea915cc65108948a659683d71629489e16d87dea44b190c6a152239676388459f5221961a0d1c5794f539ea62dc290fcb7915f62c544de8adea43b07446ea521b96561a7c57c52198c9201b290bcb690ae62de2905c08f241548561aa831ca42703e456451a9a29a46a2908c3570639483e1ce8ae6a41b453418d42c385a20b0a905c0910815482617091dea40f428c18f5205961a0d2456b5203976248068f987f0a31f0b9c8c751ff8a36112423d51fd96562be41738388a3f7472c58f8d9d15913b9e3748ee717ad47e659f8bd7167947de0488402a3eb1e6c42251f18ba247c2878d0f115e947ce58b834715f947c62e485c723df375408984a3008547b63718b288d8f1b1436387dea3d7111c25551e997561e6c5d251e786da0c6a8f2c51f0ae1478e5da8b40a3c30b9c2469152a3bf219c3ef4179817205e250eca1d124a1faa8eec06900d60f328edc8710fbd47660ea81cd0c3905e60cc8178a3af0b9c50e51d58dd21caa8e9c57316ee2c1c7638aeca3a32d943748b62a39f45348e6c3530631472e58f8573163946ee8dd8b60a3930da482d4f8d9f1a2ea28e3cb990f362e5a8e2cbb316f219cc5c951bda37a2dc28e1cb8d0ce62dca8e0c72f16a612345ba4ddb9bb62e643748b96a37f2ddc3398b9099e733cc38251bd8ce62e2a8ddc635171546e640f91b7966646d631a8b38a36713548d8c51f08f546be28486408177072c05d811ea35b2e943158b80929312342b984bf1292254a8d5c06900d60f3a872c87121c90f4e1e983d5178546a61178367064133061a58cc0a02f21c480b51a78a3e149436f51a585ae0fb421751a3885210b41ae81f68b6325cc48485b0a34311a426c851908994546036914d22a1467e111902aa33b0e844134d318ade34c28cdc2f511c146661128bf0a32f175c85551958bae464407185a30a4a3944829919384560c821f1c07f125a0f8a8c8c0e3132d3bfe0ae8efe8e7b128439e518f873a43a48018388a31b04342ee85c8a3171f1c38951898ba643d28c3c5a513aa039a8c1c3612305461616b8268a25b1f04896518388024606084833e9547032c58c8aa3168545fe2538042a2fb04541f78340a2f70d6c6415179849a0d6c6b08db085870b0c3ef517789c211328bac3ef01060d4c1f68dd5067945ce3db87b91ba945c6474889ca2b31ed48ac516f86aa397a8b6c4a709520054021516b834207d27adc3551905095612a8f5b0b9d45a63dd8c2093970eec0fb44c9898a272c264516786aa362a8b2c06d08f216828b1cc911d09458639b82550141457e1f89158a2bb150c255515b8bd2442c2d1515990ba21428abc2d90fb945561b981f302a1333666686b680672f64446888b0c6a18dc319821d0065454e2b98e2c90ef1e8c43b4a9f8f361ba454f515181be0c6a8a7c62b0c2d45361dd83b900d9452e070806ca29317542e35147959645161a48b00a28717ac7115141849a26da1c5c38f07160bcc17a83a1073e2f4289fc2250e2938463cd8e1114a944f632a8ebca277088c18c4f0b8e6e3c2c39d4287850e005a89cc3af075a01b289bc2e5139944d62728bd2a2670f9419c509981ae36aa02dc05b2131427e02d909ea143016c850505380b6414a7fbc05b1fed1e4e02d87929eb7016c7ad401780b6005a00ac05b0029006602d80189ca3016c7284cf580b633d2729c05b1ca5393e02d8e4e9d7b016c75e4d4780b6351a5e5c05b1795318e02d8c628f87016c3e14bf380b62fca026c05b00992fa602d8be880db016c0365131853a0e9a897c5770af22f8a896c49f0e7144ae37087410e09378e1b08de2a253016c327864b00d9449e1ab800f81c6003a892c80510122e220adc89d02b622a2866c6e32199448e1548232a2430d8478d4f9380b600647c9511f8ede2aea88ec05b045e4282851c05b2145003e02d905b063a003c88dc2a903520f3288cc0df06d20c6a88bc6351c4100463e380109ac3016c19e873b1ac21cda88ac5c9222702dc08b5111803a006c23f910f80d608ca886c5a30b4e179423e510b80b6194432a806ca213319486d498380b6005c00a80191305441e02d84771efe1c4438a89d50a520aac03651058a92112c27d510382260d02534c22514d1440600e81189bbb072c6ee50ff8db21f4c36b50fd833e07d287dc62b103d43e63a3845f097d43de3a08af4a1eb12742e350f385be09c2878c79b15ed43be1718e6ca1db))) (q (ReplayFast.packedGroup 6 0x15cc47f8ce311c60c4493e85bb0dd61bb406281bf1df941c60a4880f16662ce431a8813166a2d142b98c132465413631a8b3516022d142b98c131a1d3e8e5998b390c6a41349b987810fca1c442278fa2a09b18d499993729f4738149354f6f86f239f2778c5730dc23dba698c86f0bea3bc24a4c2ed073a0d1482648f78906155c26b4149a6fa0dd447b886b0292176c3fd4149a6fa0d8c58c8b3d167623dc9be9387166a1b849c2886b0ae63e8c1b88e2512c626940a4894916610526435856f1a621b540a484df09ba111c9124fa38dc20d0c4358e231f4641c49c04fa390d615bc36e86d5034648640fa808f011a3e8c3f187e10f0e1f129c3c8f726fa4e1459a886b0be217d49c086e10686203c838d07114864e1c1b78e24a70f15cc3708963121226945ee894916054e161ba8b32a70721ac40185f50be201349c14ea185c609c4139820f224608cc21882ab1d414e0e171827104e6083c12b82cf059a1f84369842ea7032b1c1769380a0e33d7c5ac8b7b15c22c5c2469070a7031b845668ad10ae63dbe7b78948a6fb4df447b537f868a2b2a9bec86b0ff923de40788f6a6372d845f68b64a23f2ecc5bc91c5263523de6278b3d1672313c5a1911f189e0dbc599863511ed447e6278b39189e2cf4627937d1002177c4098b4316762ccc31a8b31223e2cfa9becc4f1686313c8578c4f1026488c4ef8c4524662d12857c635166525262b986e111be2f7c22f8743251e25243828799215d4dee3cc8dc483330d145f340b981720664074537990262ca2982c74326094dde3f48be197c20c6a9bac01f04654dce57382e726e62d0a47bc60516322ccc1a1836316761b8447b4f5196623d445655373a4d62794990d31d11c523de5a28b4314863894935920f13ca277c47f88e3188a24742bc8bd71d5a20fc1c3838915ce4c843d3900f1e8a23da9b8c6e108be4db29adcb3126b62cea9b7c5290a421f8a9b6cfff0b1d4dae1558318a6d33dbc4fd44b781f212da9b3c2cd04ad4ce699c8adea59f328c07792cea6cb0bb45804d9f842e367a838c2ed20e14d8e4ae895299db117c18d8319017e085c6765361841e0102680c48d1a014d6e5998b350c6a4d6a919cb3f0f3648ca9afc76f08be4d7688b8bc113fd4d6e3398dd8a6b3279441052cfa59e415a917d22f16394d5e5bd879b16e94d568788afca6a7471c5cf535196ca1e6c5b5534f85460aa4216534d8ada45329a5c3f307ea3e4a70cc6351c313d1e7a38b76a6932ccc573888d15954d1e1179214a3ef023c8fb5345833601b247bc8f702c94d0e5828ae31ae22b1a965c51125954d060f786d6a67f2a441d3533d838e07440aa520d86ce483299dc2dd084d4ce65b48b791ae62bea99bc7bd07e6214299ac42f08560b841e753338dd22cfa998c57f0cea2f8a982c6e10c6a208c4f2899d258a277c48e896908be2ffc561858f0b2e1dec3f4857707120e1c0c1820126094cbe9388baaa65b2c9c58f8b1b23963592995cc9116864ca691191bb24e22ccc88b8b38a64f07c436d532586e610ba991d20f10414c866008ae6a63f041c01f531d8ae62cd298dc5731e19225e44b8938a63318cc2cb531795ca0d2c5644f0d9de63c3298ac7e90b214c4e07088aea62317cc1b680df03de39a28c2c24323094c3e0cf81a106354c3605580d0a0730fb481c530b90ce20dc21881ed17954c262f690aaa60f01b411591cea60b22648cdcf37233621d2981c48319b54c061e88fd29e8707547a152ff85ce2382821c2db0f66410a97ec57316094bee3c883bf106d4be689c83e7085916364cd88fd0b1a258a97bc01b01d14bd61b3822b04d14bbe1e883d716824bbc589525f86b6369c4e9925ea5e72c8c1738af0a5e32d243398b4ca5df318c1ad8022812f026c04b8aa1091a131a976c48d14f94bae10d8280a5d30c0c2c94d7f912635fa7f4c63f1fd14b9e171836710e2453421452e588422cca971cabf178240fa6d1c5970b1e03346d14fe585ca31ca1d9c3b32475224e3bd8fe48993224c4ab804709914b8681f8898a5bf21c463452dd86e607cc21852db90e207ac63452d983421b6a96bc22b055d1ade0d986b6a5ab06d435b52d38f4a124439452d186a60ce2967c23506714b363bc92c517824372392c7250b694b2e28a8704a53b4a7458045019922266c3bc850122554b2601d80390e5935f61d28d7ca58f18e43bc881ea58b11843bc8704a1b320245d245ad8a6e018a29dc99b1922436221fc53b0b5a10fc24952c390e207cc69852c18ade176436a52bf8ba2168295ec49900854aee8ba833aa5732c9c3cd8b28a56f03742d352b59cb62c62959c8a713e94ac6082803ea55f037c19052ad95d20d1c58152ab95d60d1c58244c5910a256c26252a9873a0b9c1c344c5898a131c2868560a54f1a1c42252a58a0601b2951cb470c6a2d32950c7bb0fbd4a7e3dd88509a0b341441f529d93ba2b2a94dc6d508461b5a8a8c36922a13e4e00a8f92a433191490c52998bba4392032c3e700c94a5e1d18822a52b16842d380e30c0138763cd8e1ca527290c5a252919c9248b2947c6e113f54a36021803f0b994a2e5e090cca5132c2c31a8b04a4e349c45c75287850a01b2942c35506354a0e171835b084d4a065b3857316ed49fe4e28aca85a70924169527d8ae6359293dc5450aa61f7a93ccb1116ea) (q (ReplayFast.packedGroup 6 0x18d46268c91216a284a445cb410d57222c0a4880f0d55222e59e8b19111606fc370880f15ce20245998b3b11de0d6488e48ef8dc22cec59c904d1685222e59e8b19037e222c59946a7989a32444b186a726ed222e0a4880f1012278c726866715ce23bc65181d31baa15142a98b43194640ec1ac8b350ae6222c598848d259e1d0c400931d0bf604dc1179210911715cc07788010bee16e472589731922222c12c90b291df199c59a84418ae62d1451b844113e5222e8da881e88834d9447141bf888206645b38ba3165606fc348868d1f26222c47786e10dd22e6c5d4898390e20b6c3c087b30fb523be1738b7717463d1c4dd89e510121a3c5d886910d1a3e4c3338baf073a15cc779897324fa2d544f889a5056229ec55c8a3d10e20b6c2b78e6d0fc61e643d9876d108a2ea4413876307ae18f431f827704fa228478188ef092208f439841bf83322cac5d18b7716ce18144c188090dd22ea43708b9b172229ec55c8a3d175e1e040df498383323eba445cb41033311040cc898311162c9c374937891171a3c3338c8b1012347c5d2839d16e62d8c3338d3115b2222c6558b0e9a3f202417b86e91d4234c474d4c8b967a1ba47e449838332260c59e90d910de2d8c5b98573164e0b9c47088fb073a34c456c80cb061a0d0c3fe49838882066434686910cce322c58c8b1d13062c7c17b8ee3163612348a98e2506be0fb46c54c8b90120b9c22081990d1e1a34348866705ee347c7508c8b16f215cc4a9895d24fa3b8c5ab4c8b8d221a34347866705ee347c7508d31073a0b9c7718fa316f62b446558813160e4d5c1eb8c8b00bd3e8e2b989531c5a25742468f49159a32ac07c8b029d432da45ad8cab102634c49174e8786ea3a846d24d1f96662cd42b982e705ee2d0c4a988e112ba277c93e932301461db4598886b0ade347a0ccc441033220247d18b7316c62e3459387e50cce49045d2880f27023f1434f8e8713ca2d444b48ce3142612cc2da4fa3901e1aac7d14e9b9956204c5d5839d24f11aae436837505c63a7435581d51d353e8e58c86e110123e8a98ecb9d173e4d6c5c54fa385ee2cec7d18b42a32b1f84723ce470fb52b263708b3a83331104333819914ea2e345b18a3516e62c9c2b982e7101e2e9c77988e312a6263c4f889e518be4a3c40492411dee2e920ccc441263a20243338199163e472c58e8b2324ca203c5979195159200bc9968973195638d44b151959ae22f644b28aff188a333c1af8cd514663d220ccc19906ee21b440782e31d3a1aac0ea919483330bdc4048667101e4c846558198a4a735cc570419983322dec5bc8b0724a6340c4f7419983322b545c98b0b073a222a0ccc2e72742290455e8a7f17662b7c914819916294e862b99394a6672b846ce8b16a64321b45ad8c2726653a1e2fb804b1c8a1aac0e981c91d0d4c7658c844116664c74333880f05ce2d0c4308c27168a293499089f2a73f21846f3539d8bee388a98ecb1916664c749ca8b3898af15f42478e2c888305245d184411012052462b8baea7270b741168cc898af204c0a48b6716560b9c5bb857311c627cc47089df174629ec55c8a3d1752203c5d8839d104235f45eb8c570eee1dd4781537d914e237a732c47500d9156e2f9856f1cc911063748f78837f18d41ce86ed0dd61b84173857310464df44f289df13d225a4671891d1326284c9478f71089e21d443e88790e32236449988d3042e4e4c286844108ca16ec0df855b015a0f4c8eb4faf96ce3ebc5954ce98ad633a2947c0cd0c6e16428cac1e7085d453e06685909f5f2e445bb8573272a3eba656c5751959226e3d1889aa2330eec88c50978e864a3a7d3c36d2329325e2ba914e876b0ed464b4ef79dee3e9a656c027212d14fe29f8cac80670d14019508d9dee4232750c8711d41110601d84409ed712447b5533f942a4cfa821c74110551b363669042a333007c8cc4e1f8c42387a861c871218525d61738974a62717a498952f585ba4bd2904c791241148d61739234a7370d6c8d24f338bba3cca9ccc69523194bee43392faa66f217499b45ad8a0e16b29cbc2f723c5018e2838062a0d31124834405b855a016a9cac2e70c6a419434f4cc986e633229c9c5731ae21acc35d867503bd4e463398e74a71f029c1405255a4aa2c3a0a4c80902914e263f18e810ae112de18692ff11f5052625b8c4727120dd40a4538d9bc23c420a4c149244a204c302880f270f2d0c9c38b32a71708a4117827304de0b5c12b5389829248943fe886d0c0a2ccc444881316864e1e59e8b39168a18d493589e513ce277c4f48969114e31144c98c2b1eae3f3459f86790dd21e6c5738b19188a20fc97f83d9152a29742bb8bc3129a3d849c2c27d1b0d36ce2bf8db2845308a4850459b8906166a9c0d26d15b24df634f8cdd1ae548be9178b6aa6e721bc64c522f9c4a2d8c5108a9d14c62bac582922f16ca4d44567839d137a0d14484890b11fa247c4e689f3205e3004954857d108a080413d86850d0e2f12999cb6b16be2bac582922f159e343c6f089bc896f313c25b8b42a46717d43ff44b7829212dc912c22f06de428277ec27304de0b6412b44b79dfa21ac6139071096e2cd2907c78d0e2112de712886b0ffa1fec1a185f516322ccc5658b3116022b9c90784b6a0e321ac8364efd968641c459e41bf891a) (ReplayFast.packedGroup 6 0x39aaa33cd1d0096516ca2f546584960b5c1384c318206021c24d8c30a8c704dc68e83730096467c09c832128a6375408181d1010e109c24d946184b21ceaa2fc49f28bb158c26c545b826e34741b9804b233e11a4293803f288a0b8c8b98db8a35346a423a8bb6a8b31364a2bc5270fb94d1e9a3938a9a3b04e41b9804b05c63214664820f28aa45341119457007e11a4025856b1a3a1362a2bc373009604142b58d1d0446136429382e30fba09c41678256a8ab514c1388427066e095aa29c091011a0b5c1388083084d51461b9804b1cd2137426d81ed0a3e464e8a6919300d934761b9804b28a2041c24e8499021600fc68e8dd4a8a30dcc02582e304e2332410784af1c9204141248dd5092e513a257c25701220234257544f807e047ca26c223048a09baa25c5270fc551261678e9e895f12bc00e811ea88f074420554458206079c74554439cbe09346b054419336433410d8abf19221b8c7108da925960bfc1d28963113a3cc4320543f8a8e154c36e543d8e223a043f184d51e3950ee5268d0324d550e657f90e915c550de595897515f1119e2888466a81b50345b3543596022cec56582ed284950ce9bf832ea8630a9c156842ca85f08c4389542d82ca0a02a15c7750eee2272992c1e7264950a61718cc8a84f09f41c3540b96662ce459f8b1916761b8ca055425966a2cfc5ee86e320a1508e4ae85baa8431e343ee541f974a1a7c57a541d848e3442841c10b21054e8e00a93a2a8370594100838ca83332146649417841e095aa0acb07068e2bb2a09c87510fa22644698277073250460b2838ca81f2e346dd8b8a85170a7c1455183845e0db418c47c39772093466b91830f85282e01d80371416299aa06cb5508be2e6aa05cb4316020bb470c8b34a6bf2c8c5968b2916362c943a3935ea8134fa459e540797e619d6116806c881b19d420654058dc638b245fc037117d500e214842f2272453415681a1079d500631a926aa7ff2c6497f8ae6a7fb2e343a28b4ca7f74f4c5a88747172d4fe66cd8adca49f2ddc9278b12a7ef09cc1a18c6a828310b40a08428a7eb40a4216512d849a44b29f9cdbb27e330fc56b53ef8bda40b29f6c74116794fae1b0804b19450b4e16c82d2a7d31d0459d50eda47e43b456253cd845a09aa5f7c37317dd252e9e68b26858f0b1c4a580628a23144428686b2a7cf2eac3718b9ca7cb126c22642bf857e1cfa9f1c703097d4f863b68c9c98af1bac62b53df8eda1daa92bd25707194f763f48388a7b708d466d4ffd8bd23ff24f6c2dd13d94f6616f822b04e535d62ab8d74a7af013413653d5844e1c4a9e9c7410e8a2d3a9e8c2df04e60aac3ee53cf86da44729e6caf5073a2e929e5d1470fe54f2616e842704b60aba41ac1e710694f1e5d48b9b0ede2eba9e2c24b0e714f0e8f5873aa783112c39a5213963e484c57f43718bde0dc440045b193ca324467185b114f94efe2f58c4aa77b17bc3ff53bb8eda0b0a3dfc7bf211d4ee625586aaa76f09341b18d611cbd11062208b32a76b0dc473e47c18f82129439a53b384a2005a9d8c6cb25f13806700883ca75f2c1c97e85b4858b153c2a9873485830b141608736a4a72dac9298b7aa75b1ccc3ee53ab8ce62cd2392cafd175a2e7c3718724a7531aac0418be90e6d4ace3b092b3107d4e9e02080430e754e965b28b8f16ea20cc5d553a38032005c991527f95e60b94586523396c22dc45cf91bd1f7d1aae39d8c210e6915262a685490e690666435923282934d6c0cc868b102e0522347c6e90ec5110659a927f160106669ad87ed102e066422086ab0d1d3a1e4358e87246601329d0c8411a0620829c3c2ab04654e0e07c8acaa7030b945735379809a09ca97ed2fd160d017e172805ea6b7203c62781bea6af032c1884fa385b60fb47d15351a6a22d8a997ca3914f22ad45e9532d946229cc5568bd2a647010c01f85ce911b0d144464ca385b2170e1248270837f06fc9918809102e0524333836f223a2d145268813265627c20dfd323037e205c0a486a10d3a312c2e18ca2a647205c302880910264e1a647c397191d4c863b78af6a63b04546ea52cf90462084997876f237549f659f9117167549e65e0870aa45f2ccc31a8b42a45b1f3c13851b586f23f0286ccf11163141364728220994731840418ca281db069c0764d8b87a22f5a1fbc3f71b15402611687189fa31ae46658e749f93032c1d44faf845a1c4a68cc10d1a31120629384809f4710bc21481a103ed37ae6f5883e9ef33f444114ee99ffe35c2019c2e50ae636744b988fd00652f5631a867310822f546c74ea18f32429a74dc2c70e15393642a8dac99c315cc6704d1f8f16398a645c06704622fca618c56b09b1225e024889708c92b2617288e2911718dc437c1dd0d6906fe3f68817037d1c965b58b951ebe2ecc58b8a2b0c6a0b946ff46ab82921a4434686ab06d621bc804917506721b24618922c8d570dac9c1468f88822bac5768af50292199c6558d311dc6204c7128af70dd23e8a220cb1915ce489459e8b3515922ccc0a4868f0cce21ac6138440837f1aac5b38b7717462e442b9880f176246fc0df86e1173620245d7863511de304c4b98725107906fe355880f17622ddc59581bf15f2222c8df8b9110122d9c2b98ba3175e278c31a8b1306a61a9c4f893911ef1278e1768ee891df))))) (q (q (q (ReplayFast.packedGroup 6 0x4eac5a2544b968651263128b36a88b306c5a14bf599c627cc5fa54299b420d0c59c8acb25262c645808b45166a50d41768e15090635b2a0ccb6f0ae62d7a9d6cb45271719cc66a8c1d1f7d4d864358dac9fff1b8c7ff4f5f9ebe203c0824e6f96322cd42b99434820b39bc0828b5aa5274a4c58c4a7794ee2c52515ca2b17654d1e5bf8b870ede2e0a4ecc9d916d945264d9859321b32d5c22f8b9c9cdf04147374fe5968618ac5994ec98582350263bc6950da926de12489b697eb27944c089ef14322a54312857b0c26184408bc81f1046142c073c185226102de05b866717ea03bc073926b0c3e38cc05f90d918ee4d82073d34713c902de2ea938b017e168c30f943a813b175404e85a30b4a149423e801d088e3b2408b81d30b8d02762ea809d0cce45245fa80b7230e039c223806908f902762ea880106ea49b45a1809d11fe2794481899311f62f3462288fd24da1754400834306ea02fc9d68b450baa20041ba834315ce2c047f28b0107ba2cec81f8a5d14322c045988b3905ca212c9e4908d1045027693685d510020d0c1ba80bf275a01345a28ae7152a297450c8b4315962c0459d8b3905ca38f4187830d1d56085c14c93c9013a26444c78c91103e1de437d889d11c6205c7988b36813b17544008375166249b45a18a1914ba2a542ae86b51132076c04e83dd21194f2631287cf902e2cda04ec5d510020dd450c8a5d18fe0d0c42089f312160cc419780ef01e208d45fa85cb0dce21d4136854f11c610cc3e782d90b0212b404e86a1166d4eb65a2938b949a27cc47f8b4326c33894573830d073a2c629a3c90b21b14a362e585c703a64a3295ed2bd2225436686c8b00a64748ec03650218baa40845fa52bd811e074c67e9148a51b444c08b85a3003a196c23e526d90c231fa8d4cc4f1689098e13187fca30b083c78551118f1233aa77ec48709162f12437c62710dd373e6e78b87172618845b44e6b8dce1bbc3be4e65a07a0ba43be86f112c5367e6cf85928b3b133423d84ab0b3a4172731c44b09fb152427e4d6383a6374a2e1d3931cc9133e66b8bb907de2fa2257c9f110862ec48f987f288d311b426c429f80da1e4c731410380960dcca32804105c630dc664808103ce040c03382ab053e0aa411693c908624cf40e885ed029a03ac88884690e66133c9e8446989b21f3439a4103809601041718373186e3324123810303ce01b4119846926c2126c23684d9095e4c9421881d1034a0532257c7d30e2111a61b980d32889040e034806b0ad608cc23a8cf5275a1362020c3730096040c6b1846928ca467c2e1806d05c630dc66484af0102079c0a680d50082126c9b044af8ad6517c3db945688d3010c1de8d63095e17b42f9837305c620245e5930b2116148432f404386e6012c0218c36883311a400c849728b9010e1b98043017e0c6c02180bf0832096408183731d16358c8c98411084631c4a248d1a8833040c1b98e8b0642107c66442d785c63212021c4af0bc217b42f985f702060dcc02582d70906133c021934705c61064672885d1c7e346a20cc41916ee34fe5b98d339b762dc220cc41916ce2ebc5c891bf0c6a338220cc4191a3b39c45b044198fde503c2b9841912e631342c8926d0c6a1d045ce4419a4663efc6dd8673174d010e25782d706e6012c06a81431a3a50a411183170086125c00c8c3704b234cc12b42d785ae03546b1837300960b8c1388cc9041e010216bcd631a7e0b5c048810306e6012c8c98e8b05c6158c68d84d918e21064a254d6382060dcc06f81ed1d1534fe081804b06e6079c0a6808d05c6332468d83171a670fbc41a4d1b86e6506216bc3730096346c06a801523260b5c1388c210ad6516268ec10300960dcc0a682d728a60c5c6644d1b80960dcc68e804186e6012c9ec806d06e6012c171856b190a13642348040895f040c1b9804b02a612bc5f780d503ce346c6998d1d1a7e39ac77e8e6b1a66040c5f781e700960dcc0a980e3279e519400c8d629dfb412c26d851f27b201b2735c10317de012c1b9815301aa12bc68d8d3303ce347469f804309360064501904b1dfa08ac6bcc56b00d934fe2e68499251934ce081804b06e6054c06a837300960b8c2b382711992137410784970081346e0258e4502062fbc0f3804b06e6054c06a8d331ba6347495e804b02062fbc0f38d331a3534761119185002d346e2e58dd28b8708ac16e8cc8895f0dcc06f822983da39a209bd2f500d904162ba857316d9040e081813706e6012c082808f021604240f3938b1a7e08a400f8d78845304dc1b9810503ce39a408181090096074477e831713150416081813706e6012c1149451095e375424e8497289e006c0828257186d12be09b945102060dcc02582d7199209c41118249095e041c24c85c5264508a6081813706e6012c07180d501be04cc11492431a3a136c24b84991baa047c16b85c28453007c11182291a36005ca27849d1ac534769218469229a01b416e9454820704dc1b9804b28ca040c6ea849f28a2137406a854719ae334408f410386e6012c8cf8137020607440f380871cd2126c06f84dd09b6147c618d14d267601b209bc373009634748cf8137011e518c8a6945b186104de02583731a3a519409b85e10bda375424f9467229a39aca3083209cd751946ea849f2352354408f801d08fe) (q (ReplayFast.packedGroup 6 0x480c5b58b4506862a02900c74710420e5c5a292db240151ae89c83e9085951a61099024a8cf07cc2f98beea8c7093481250af8bde309c02690af04e151865b3862b17094a9e3dc92a6a8531b6c36c856f0bfd4a9e3db803c9c6b3ea49538bc297cf20e49498e3505ee1fb47678b3b28c22cd4599942916024dfc63c8a5d152a2cf43708be6a85320e40829428a8c32d0c6e7943aa8bf2ebc7008bb0a8bb2c7c1768b06a8b70d5c78d54598b42168c23980e500d9391e68a8e470b8d50963da8cd0a83b216c34a88508b5f31145e689ef0b5e3c4276bc2ef05e221f42748ed6939327243f95187895a33f400e9186a817292c90ccc03178e091c7fb41f5a61e07d28fccb350af6509284cc789193933fe2ba936c990317746404bb598b62cc24e4c9c919fe2d0a4e4cbb5228e20244e48b310fde1d1ca2c49c9966e27245a28b01176a451c67f8b4310164a4c4058b1905da201c59f945b216e2cd47d38b330aea238c4f189f30cce19b48fc8bc7167133fe67f87ee9cd715d46ff4cff93922d145808bb5228e0d0c73593cf16761d1c5988d27166a33fc84c82ed064a0c9c58c8817166e289c60e8a4699ff2d143f286e3167e204c40a8e15166e4a4c241867d19fe289a84ccd27166a0d0c02593d9168a2c0484c8817166e15ec85b8953065244a64ae8a46a133349c59a8a4b279e2cec40d8b4516022c6494990b7166e204c59f876f21322ccca0585730be6156c2b7921913c6127c333803d03d21b5a84cd129261127265808bb5228e0d0c40788051022203459b8b4316322cfc176945b0fde39ac9e78b3b0e8e1dbc5988d270f6a507459a87350af6126c6ff89c90c3e42647f2545b8dc651669e78b3aa8af1a5c3499455949600f2007d0ab23221494007512d968a203c59b4de387fe1004896803c83f7012c794810d1bc607240fd4be999ae29a41268bb917d2074419e54458c4a1f946488961103e1d5c30846a58d4a1a8c01e541784b61c529e0c03700722adc52b53b5907a0af442053b386e6324a9d5c57b26d1387633e8e1ca74f2c5c8378b06a6b3100401e533f8a4e1682916c45f1599488e3bb83a31041440e3ba881ea19314442c74f93a19200543f98f929e2b3d5c05aca9b0d6900f600a91031f250066173857b02c203cc060902f016a240a00bca470cfa3c5200ac0a3002e006400a803d0102319a8b9c5eb1b49440e3f980a321930d0c00c8017002a00f40408c36a18f313c5a150afa82e09ca83dc51f0a4a1b6a7c5c5e91ef539ae59e8741223a2cea732cb6b0c6a2eca72cd0d91fb62e1a723c4a70b92041e0858107276600fa720cec905821ee472345c58b8a074c3554cad995a20f2693cd2719a2042c8b94e218fd20d2c1864a699772129c126907b19ae440c9d38e5914d24c726d0c5750c421fcc8648590992f412c0478e4518131b5436e81a303e91fde273879d0ec10ece1b383b28efb2a944078ac0801332446268575136a207c2c7829d031e144c44c888300b222e449c89bf0efa00240678301181239ac4b14009801202a43fb477d989a15d42c7851312c2117c229877d1812033c05480a712c61d5c64b4c09989a163c2898f711cca21d25fac6730cd22c5c4078b0893f7431c4fd47cfa08e4d6218ec36f03134d8460d888903122ce418e8b450cda2cda18ecc1b1b420c745a1444184f60e1a18ec4411026306c8578f8b244a20042ef8b33244627944ce896916762cc459f845f1e9e1b8c3b7831c888322249b0818918362ce49168c1b16690c7605f870b042e0c720c4cf8b18362ccc9b08c1b1672306c4448b45183642bc6d08b4305ee06244b28c4d12d231144c789e51bca1acc40f88230a1e0a742208a5d14323bdc99f4441983648948578da1168625a44f28e208313306c0c48b351836489485788011b422d0c2ef87cf0b2e110405f89f11922208c1cb831a8f9f390459d44418b1e15d442083d10f9e397c52641899b42306c5a1888918362d1460d9361215e3e2c2208b3902422fd44f289df13d225a46718c4513263d5c6e28cd5057a2ccc20e86b50b56363c505818915352fd660d9225215e3e2c22093b5244638542418b3116762ccc7df845f111730244b94441a6c2306c59c8c1b244a4d8485788891b423e2c2208b4305ee2a5452e8a1915962cec5808b4516662fd435a888b024627944f9881f10463bdc3bc9130a45f101c6ea4bf5931a311466a83d11cbd110619185ab05ee2ce45a2844117ea2cdc671881713e629327c5d36118362ce440085d51112306c9d58f8aa45b19cc5a24f8b9b42222460d8b43168a306c9b090af1112368440087fd1f1617549db8b3513a2013417b922f249a1ad435993c113e23244411881f0316143c5808a19245a0dec89853c185ee29345fa87cea45f42bc9128c1b131e26346488c45149a388659d8e21102a2cfa5fac57b16862b2c5808bf51b3942c69e08549216129c65388bb2a36f2dbc5bc862516d942be8578359288542be9b08c1b189642bc2ea91b706de3684a2250af86de368460d8b4326c2306c59c8c4b245e17bc60d90aea8a34a2458a522f98362c0460d936106de368459c922f27934f245a1522f98364d841b78da1167248bc6d6836f1c9a306c9df804d245b2b2c5a28b35163219cc07c8d0f13e6242c671907f14fa08d4241922d0e71513e00f8f0aa757) (ReplayFast.packedGroup 6 0x2fd6a588b008e7b2c2c5fa8b068e4b159c26e437982920de466b880f102e052439e8c4f03320c7413191b50e4a4a4c59c932b13e2335459a4379989e1cf40a4880f102e098c3cc8199063a4a9c1bc8f510bc6042c6634f518e4a4ad44f88c912652447a1bcc379288539bea548cd08e7b313c0a48e6f20623d447de873d0d424a9a7a8d4bd1cde098c6238b3b16864ca44f2896916722b9c59986351ea140c64078817029252f473793b7252638941318235188e2d0c99489e512162c04a198ae69cdf52f40a4880f102e4ffc0268e6f06c609348188d4f289e0a8c1194e6f95ce4a4c5998b0126fe39ba9ffc263297a205c83893fea97f1cdc12f87e0a7ff2cec5a1932913be2cfc3718b33166a15cc9ff511fa7ce2da4596911f15f552f618e8148a97710c421481c7205152e62538734a96f0b146e954b587ae3e6aa59cb331ae22b2aa57d4af171d2a8e5998acb15ce2a8c59b54afa95e2d92a58d37f15cd52be56d8b83209e2bda789cad917022e347898af4a95b091c601540196862ccca008b38a26b139c89a543585ce254a70dc48d1c3635929cfc65718c5477e16d91dea51b2b3c2ba8ad2a3f301ac033865f25f541b62e385cb251a074c64cd1130b492f9e583857b161121866ed896284c7098c43088051012202c40387fd0ff60d0c5f385d50bde32646138dad16024a4c7128b3b159647e459b4fff966a15ec59b4be7a73e21846d688610ff641b42ed8be7100e202c40482631932309c7128b3b1ffe2b3c5698adb15aa48b42ba86e30c424db27ffd1d116762b9c7128b39167e2ccc59b8fff209d41b6404810510c21ff41a18807101620141318c99184e50d25f3c8610ff61ff41a188071016202440282630bbe04145f3835906d650d25f3c86110162024402826320da1fec2ef8c99184e2f9aa55c08f011a1f1205ec0bd010d50d6949943516313da67b48af297cf2b9c5f38b44a3eb0fd4216410f965e0b9c57e403f821e00fa8e8cb330aea2cda8d9c3d723e9406680c8b7e878f2c745ad8b0523a2366a131c3c70f121c4c4308262878f1e2443088070fc61f6c1e3808d0f720b4416788090e221c4c6a6844f042e202c84c87fd0ff60d0ca1e8c470bce17d43678105236620dc00e839718c604641a08e2515ce0c2c47d890311c2317c8e8859301962b2a1e3c78910c23a043ed87e3100e1c4440290990ff61f1426a943d0bce1b3c1e354a98bbe12847de855328e5529e0f9887108613e8e0468fa2a94b14a41558ebd19ea1e5aa51c2db07e610baa50c79921bd103e41b840f24f5527e470899912ca2ffc1848592a1a320c48688e4ea23307cc4338369077a10c488c82e11796393c870549783e617cc36f522da45a2b3a6d7c6531b5d4abe1b692aea85f0e3c6698616a1c30ef47cec869106d3b6e5768edb0ce6203c57e49bf81be3e721e3d0e110c21ff43c487110e26202c41b83c708f6111c12d873a8eff26fc3bf40d981b2021a3cac795285d46c626591b08d331a64a4b549d81720c6aa4dc5531ba53f463368fd0a933215c3fd42538ce603bc12954978d3600f2669c95f124512ae255915d19a5508ea118952a92b09341aa8d6122dd46061b09180a927448c41a4c058bce3012834c5eb220d0afe3ec87db0ad241a415f876a8f671ec43d9803ca92317942ec8f5ea00b401440f445790f2115c43d505185da4144766548f83aa00f20d4c0e10352168a72cc5ef2175304604780910811039e2ba8991131e25a464889611cb238e46088d69103e26d43098aad01cd523659a8ae716022f64565548b8cda2ce26fec66d1bf952260ce806c81b7036c043488d85ca2232a43ca8b21f5521698781f6a9071e9c1ec883ea90318948028e84a64f21c4993547f902644143b54f258dd63c92a3ec3f507e600f28b5c41122d544fe23b913ea8f7126ca3cc46b09ad51de25394758b8e1a4ca39c5cb0b8a171a8b2d10b22c951c63898711046211e4036546f81ca19542d15469858a1aaaa32cb4d0cda2d62991cb9f171619b45bf4dbf936618ac6df4215848e085295bc3e9007903a607483bd06ce0b8c4338bcb18d2068c985520d97622ddc00b8b849a5f01b432f82dd25b903a61b38d2f10ce02241de8367063603a49878c689a5f34bc06c8bcaa4072b841a48b16a2ff173c2e484a10c0538c60ea8e30a1f348143f940898116149c29492b706ce022483ac247094b088c61d40898112022c293851d06ce021c9f290f901c60c5c0269074831345d48b7408986ce0c6c18c80dd04460624043c087011106261b3831904460c6c06e905b0116149c294851d27ca11342d0804d094a45fca32803d06ce062496d860081170d9c540914d264502260458089007943e61b3831b241a016c29385a69fb32ec4a318fd921f21e1475e9203162e0d248f98ae1168a07b48a68c68a4071fcc5d850f99fb21eb48538b449fb33f6487c887328d21e045cf8bb1240651b662d8b58a4071eb4a318b17176234b4901546985c6146487c9463162e1eb45d887dd0e6a150c2b89203820632dc57045198f5a01ac3c287dd0a32480a87cd46921f149269248386a8d321c45a25203902a51a43b550f9a1f20b8c5a252018f0a15b43ec50f9a8c61eb45d887db0fc21db43c087831d7a155c2b4856f173e2ecc5ac8747149600f439a8483240227944a290f90fe2))) (q (ReplayFast.packedGroup 6 0x42bca8d856b0ace546461f9321229a262c91d930f00d933663b682e3101e280c7b9952b10e21f7440d93c706b63364857951b199232142b382452a3200f40209492a15f547ca91881b1456011c6e28c5b238d3dce1bc911f215d336666c8f7322eb1a8434e803c9ee72774a91881b0eda3ca47b98f2b0b9e17843ee93c72a3a150c9af91752642376c40d9527278e1db431a8ec7187e4e5434f8a772a2e15cc2ba89e924e6547c9a3899305c604343f78a032a5a1f742ab86b30cce34e4a8d93d318b62e5aa96c80f0f8a154434e85ceaa571f6c74087c4942f0ddc50b5529972e1dbc5d05527989e49ca423c86d108d4d366f08d0ea64723844b289b2a49b1d4c308523d85c2442a51fc871254e28fc74a508587ea45627cfc8710d261a5c74ad2a7007a0b6c3ed41b386c206ca72fc5cb0b8e042ca344d938a4215c246dd517020e129c5568a3114e6206c1a181b314ee46d49e39221167603540f380bd02a207340b981cf0232175c2ee93471b9e4564592951d001228ac991923c820f129c254810688cf545c233810b254e52e439c8247263d119ea8b881b0eda236c9e38467167628ac636c85d0f6a429a46dc5e30b95119ea8b83430eda488459d82e308ce21c4a538895a69a1f8a233ce9505c6364ca8b8d2b2376548ca8e8aad146229cc40d876d13e227dc0048993268e1acc636855704834a9c3ee41b3821a320a0d8c4b127a62e5c5cc87750eee2ab45188a732a46206ca92820d008e18ec420883d11320f4443b8e571cbe29da023d52313e6316c518820d0c7654944fb8993249a2e64a1588950eee338c7eb863508ce12c440d87ef27a62e5c53989f11372251448586250a2a1fcc1a1876d16760b8c1208121008e236c0d692a70fba155c35c84c1036606c424185b90e721fa411a824d066a29da46dc7771106236c02c895111323f5c43b81df0d7236f425c95270b6a1f946d982791b0d09060268d4f21f108363f995252a4608344f989f113ee338c64889930fde316c411924d0aba1acc35a84b914620a740c585bd1106049c7cf420daa4a548c3b6883d0f320834359855718b62cec17187dc841b548ca92883d2a5221041e893b50fe60d0c2588991131e264c4b48ce319221fbc62d882327a62e645398a31155a2e5c3aa8751167608347f58eb7210a2c9499084211cbe49d487c420d8eea0a74a93942b11323c0c1d383df217e23b46d9830505f2090410655298f42316c5cc5523aa462e2aa93d52717321dec99755278eee1dbc99655258b5619cc8de95238ede2e3aa90c5f320f142fe34390beaa3f2dd43b78b70aa3b2d943b78b60aa372d4c3b78b4eaa330fb41f7803ca2eb45d4a2d5321a6422bcaa8bcadb0ede2b5aa8ac871229a10ac21481f105c201b2a89c69910a1544642e87b51d661f62a87c5670fb1357642f8d5caa1b174425485c6a3eb07ac8fa550b85be1f8aa84c52508f9265667d87a51329541e2ee8bbc986b1e9461a550585c6429c3ee88710a81540e30f9078aa0307cc43893b2915b0a0c45654ff837a21025f4c36317d153f60e8801aa9f717ac3fd497197e225c438a405d8b2601740974a659cea27cc67189a70b7a299465a54f98c4a381aa7bc855184d53d66278b189c0f19a47038d96816f175413191b51896313c5fa80b6a9e70b94774458d8436163481e54f183e60d7421754ef988a3aba7fbc09f231a09247fb4e9188ca3a442af49cb85c621741f88ce529da32540e289caa9db0fc41ad8428a9d70b8c2b790ef0fc61e0c3c487911796351c7c9d32703e2154c7a1842d05a23e4aa74cce70f12318c3898837045a393aa73cbf307764abaa72c0bf0179538e280904317a5433e33c90ce8013313400489b29ecf0d842f081fa8b1b1f943f4858c88af3d9c38387050436115a10ac225042953860dd81c123f9400e87490032551537e2e99106a9bb11b49f254db83d61b6a220c2ed10fa21e445483d3088153668b293d501ad50cea198110a9af00fca6ac16701794bbe2f485a31ef6035a928c36128853d1633385c69c3b12cc2c74e1b8dc2386a29fcf450a7d1fde2d59250837f1ba470e417784c64bba0b8c6e90fed037640781be810f0374043416b82d6021a0b3c167010d04660b880868227044c04340d381a6021a06bc0d7010d035606a808681d705dc04340a5814a021a00ec01d01d5006e00d8118823f006c08f54d3959e2b4c4da8adea9a33f9459b54cf893a17842e654cd844a09aa9ffc36727fd2efe0258bbe9827304c41e4f139e262d8aa65c62b12fd495666e94b2904b49a44125251a4aa49442dc8d6501f22b328d6d1ad16c553267328b949ae318d46b85229987e2b6290fd229243d274e4e98da7010d05b60b68086a98f068c21654c58ae632a268bc5d91a2d48ee1b3923aa98714a4215842903460a9c03654c1853a3b920c5c18b03261ad2a5ec0891939484607192109bfb18946fe54b182be2f4aa54c9f11081513e3398635142625946268969188a263c4f28841276a1574411841d125102d63398965189a25a46228ca9131e379472b93b5016933be677830aa867129ca3953ff8776109a995c1d5275141ae071906a9ec73d8c5c6511f980a0de27b1cf63172942be1ba8da510da0b8c2f590af01224652818c5d518953ef656a834516153d469538738998f4e1c119806b2711) (q (ReplayFast.packedGroup 6 0x3cc5e24f739bc645ba445c88b1f7d145e0658bf888a3114428b4f018aea27326cfc99b189a367c3844eb581c216a2722c39d00bd1e567ec8ba68b3f19a4339912c878b0344003938e87874efc0a4431f891a2cc2118c31f1ca20f0c118431f863e1e4c07283c521290c7e18f822f0e2d0c7e18f80e508f21e54036431f8b4e11e4829822f063d08c67288231063e3944118865d0f26167c38b4ded8cd23c045114d5d8c4a4a5a2acc66b0c4615643594d3980da442c36a851f0b413436168921c99b315ec85e485790ae526264bc1eb0079323e41386070ec12f3e3da8d110e6a096c8f5871490af204442b4a2b95a6032c5ae485790ae179c2fa880f0ffa0d0c1318c4f1b5a2a8a4abc9e513e63abc44d49378c4a15eca40875d1bfd232643585e71005099e1338c96912f15ec33f80f70b711f36315800885770db483541c9893251e2073c697179d032639682bb0e5102763cc8e00808f40c48da809c808749cc40d80e71aba3ad40238d5d0fde1d0440d80c900861fca0c5c0d702a504b624c846b27dd03260c5951f1aba0d6c3f9854727e64c8406495192576459c98e40c9a642545c6ae87ef0e822e643bb8aad008e0b8c0c5951f0392206c51584b11ee6548c686923b0eda023c048852d0ace1f742a9854d231254748dd87cd126e0774064895712d223244d993150b2e4d1c7a588972a5a03bc09649579aba206c4f289f3259e2f5c1cb83d1131524de7b98d5d0fde1d048dd951d17321ddc5568a730392206c51584b12a46343491d942b113224dc4ab812b03b6229466c89e513e6323a66cc969262a165c7a5846492af12c491d8d0d1aba1fbc3a08b990eee2ab443d89570abe22647b991bb0392011c9a98a73103628aca918ccd0d7619e44c7898d114a32446228c8fa59e520c89847cd83b2065c81481f70c3a05fc9a3887b21963f422a3c5e100964fac6f681e71e52391401e418b8fde3dcc40d81c914565494a9184b11aba011c686923b0e820b8c5cc8aad0eee39d43f989f70686264c0218547072e20740c58f970d6a21ec0ec8957084e157c29695188a8f206c0238f731aba1d040e48a2b2a461fcca928b991cea010c4f88c9105c616ac3b68823259e187c31293470f9a1f74a55949b20721f142a6861d102e05e46d580130a8d1f366868d5d0e822e643bb923b155a3dcca9181c9103628aca928e7513e23244411863b10f622643129347008e1fcc4f9804313ee264c48f8ce3068629cc3b685570ace15ac35c81d9191e1f3466c9519250603bc89c85b90b7a4a843f48db309223ea4a134043a1f2010c9104c8f85c6429ca9582d1085d07267b995230eda206c407885d268e18940e4951f0cd21fcc844834305c6155c2b386b328fa263c647842883931db442e908903924cdc40d8567007a420c69c9517022a32dc53b41c99ee6548c40d880f268e189442e876d22d2155c2a2947d0392547c35291d985b63fbe3de87da8393199c2d58dd30d6607244c78c910fe6208c1a18feea2d321743b69088a23f21c417181c2a10b442c8494f7390e235743b682e303863ad69e987ee9d2b18c475a4d5d808e54a2642cc451d4220fa46dd10b1ff91f462e891870b8d1a6e2b48c60894b0d9c17183f120723574a89833903d645a2233c81129e906c640b94f4808f206c02380e7aa4e4f1a023d2731036039c047911f14ee1fcc02383492a36040ca8b40479036011c3da8a2b01ce447c53b8c5b0fe61fbc91081b106860d24a8f846711b61ccc252420d83d621c43e8856d28d5011e3b6804721d6548a0e5c69b2109011e3b6881b008e28ac42e90a6808f1abc073911f0eda206c41c8c85268e072c30f86352a3a205c95080472a3e1a84a5c8e172a0a3a5430e41cb903632149a386af0fe6039c047881b223e29dc3b6834905c6545c3ee81e7020615042b8951b0a4208340e591d92a3e1a84a5c81d71d2b380c0b94c858d5e039c047881b223e29dc3b686250fe60d241a382e32a2e4c843ee81030aae15c4a8d8d770a3e083462d898f2a3e29cc5188aad23220024a8e40e78eda206c9538a3f2a46524c9a386251d2a28ac073803d190a547c106951b0ace3dca642c0e71a2a00f2073d2a70eda28fca91881b1d2a28aca9792a129264d1c3368625223e29dc16d87dd0aae35dc3f9834306920d1c12595172642321493a951b01ce547274ac85d2a223a52a97c81b223e29dc3b68a3f2a46524c9a392a70cda27bc4fb89932a461db417187dd0aae35daa49c76d147e447c40788172542011ca8f935fa54e1cd42549454a5b7159c01e4047903628aca918a771a1e4b6c02387f32642546c1a480412a2d4b6e40d8ec714ed4a86594876f164948ee3bc87751731471e3498697007945d608a917aa23f549c40d8895278d34b63db8d2ca21f4a9c0418738a167350c36a50af809a30da44ac7f30686510a0d8c76d0fe60d0c910927303620b8c96d887111293dce17190b298c3217495044ef811640e41ad8c711b4e0454089803d094611bc277454799b2206c407835b140654b4a8b87c50a8e1544171876d2a5621b49e390af187e546c9908c7118c2104c18c825d09ba3dcc04585fc9ee7137426c84730bf93366501835b05c6203c40d876d1ee64f1ca9587dd10e2336488f91751a72173c0268543095a09cc2b892bb003e443a88fd51706b6) (ReplayFast.packedGroup 6 0xb5641c8f5f13b623f41ce82e714020b521e4cb730af62e0216ac8391ebe276c42d85f5123e23f41ce881b05ce0bdc1bd83c9272e30041868217017e0b5442883d12552475c13a8159236e168c2d392270fbe0abc2b686d324c5489e16c82df0806071c83d9262a36f442c363c2df055d0b5641c8f5f10b61a6436385a30d7e0b5488546c785b21b1a500c85b22e21a6491386bf0d8a1b2c2d18a01294545c642d885128fa1a6c2b482e1082e442c36d5169961e0d1c8b44a399472203459f4a3993b6203c2fa8097123e23f4648839d05ce46dc4068043170629e451c8b9922e2209c600862f0c62087444e8e5910c247660e58a3ea36f276c2fa88fd073a1c4c10b8e29101a45c642d8ba922e20d2c0f98adaa2e32ea41a3834b16222b6c1f893b2a01b476434c500788ee169a7dec5f5147a29ec04b891f2552475c13d815d296134c65bb8a2917452a9e1ae83f1266e21443dd929094a327345d14a4985c60d6c13949db9492203c2fa88fd19220e7440d90e910461db44ed8e791a6229445be9169101e0d1c1a58b0928962b4c17183f1214e3a0499287bd154d294640785f519220e744118e7910360b9c61c8fbd06860d1c1a58b0b16722b543e183f11e362e348db857b139a29427dec39d192230e45168a6f104618c48748515012e247c47e82e718020a6c44e8f3b9cb229c44b14c2d923e3c9c3ac8c2c9cb318247988201246934c61ce8c911a6230e442e8b389a63203c42e8c9116fa0e74a24882294a320345284c2d9dfe0e32524c6f514912ad62a194be945315ec4e645f5945217d4524cc91149243a2538c29b22e24032524c80d008517d62fa880f145328a48d446f388f24e222fac6f3073a28a452485f519362cda532c2c526551bce1ce8a29149217d442b8a6511fa206c1738d311b9e18942ea85eb0bde29bc5168b0b16de2b545a6857b068a258c60082170de62e343748caf14a11bce2bd82e712c623f41a28c01040a085c1ce902f01f229242f585d50dea025c48f871b0e2a11c47858235156e243c4ae8f35112e121422086f28beb3244626881b171229c42f385db0bea2dac315925294cb29245148c91073a206ca7b8b8914e226d42f38b6a949323f46488801068643a4600876d1e7528a65148c051ab528a66ad88fd073a28a459c886d149238a46138e591f7928a664890e90eda28a479d8a2919220e74411861f21d21db46ad88fd05ce38a418880bf156a0d0c64489d105ee169c2d184790bde30b45fa8b3516624edc3398b3d091a2992616c86d05c64e2255aca29073a23f41738311004e1bd4648882321d2145475b8c39012e247c6b58fad07ae2ad44098b3f19562c4255acb3719562c22514cc91073a208c87485151d6e025c48f82e700861d3c5148b3b146221b46b58fad07ae30b45864a29992243a4021874f073a208c28a8eb71872356c04b903f110e28a459b88a1110621b447c88b91492161c48f88fd073a0b9c7148311078a0d1455a4f8b868a4e344f74f3380f60592749c6350d3d356e6278c9110360bdc1bd9401166623f41ce82e710d61ff40cc83431ab62b2a55acc2716112a9640085a314030d0c74949dd90d6309a04bca9513ba2a7404b8ab911fa28046008a49842e36941ba82e30bde17ac9bc4a0190da309c6d28a8d0bde0d14542409791fa0e741738ab5017e014c027807100e601440378097265a0c4410d8a491402247c64890e9104636a402186fb12c6204c55286091e62398647a82809b5739846e24ab580a6013c038807300a201bc04b932d19220e741738dab154a30e45548f8b068e0d2c5468a95150a3ccc550857b12c61b843718ab128c62ad27c5c39d192236ac5528c39155223f4029804f00e201cc028806f012e4cb44ee8a9d05ce30047c589630af6401c5504f8b8df643a26d5c097110f324487488130085025e4ee8a9d11fa32441ce82e724761df487488230eda187c7c58aa9243a45a42d1807300e201bc0298099009e026c028834706962a3454a8a851b56175c54c8aa122f219cc54b86b90e8a221c04b521d817e3cec1884f8b99220e7491d88230c3e43a43b689dd153a2a9490e834b150a17a47c5931329b222ba90ecc9121d21db490e5007a00e4172939c76d21d148ee64890e90eda34c43128aa9243a0d1c1a58a8d152a2a14171887129e23a04a8c521d91fa45a66008f3b842e1c4a698cc910d3d2776648869f11fa18d43158aa9154a277455c8f3b150a34c454a4f3b8b0e052472293b7151927763158aa50c6a2aa447e839d05ce30fc5428f3b0ae6162c550830d13ba0d1c5464f3b85ce0e743158c9121d21db447e8c4d12c645a40628311042e1bec5568f3b0e3145a61738963192243a4038806f009e247c8b488d311ea05941059234a2d30b9c4b18a491402014447e839d11d240347148347152a2a3490e887d0dda45a290ec6eb22d345e4558500d8df64032896c4770bca1692547c80f14d524ee16d887103e6529c217805b058510ee21d86111f7e141c547853508ca24ec24a50e388d6438c2d250fb809a27b2860c39b0501425617988e0a11309341354a7194e2208c5d950838552069403645f78bee23da80cd01915ae2c344e28b70a0d71de486092c4a053340c87d4fd1970618ac5b248f7994e113c35988f71f7d089e08894d481ef089c03640f381ee)))) (q (q (ReplayFast.packedGroup 6 0xb9c1ce83111922208c0c890e91c520b042fa8097123e162c055820b0eee0a5c7d6838d037218240b288d3116e03441a590271751082e055858b0dea064430f85150eda02fc0138343110635ac45c874f01a204841a5834516ce2c4c5a082e30b4e168c238847908ee01348bc8ca304e654ac116822510e201b473c860102da044c05e400b91fa0b9c1ce83111922208c0c8861f21d2145405f80271c520b042fa8097123e010c3a7820b0b1602ac1e280d106960d140928a7b17622e6c5b38b13207e518c4508ba311f21b9c1c4923505023c0c00582070f4a1f443028e7920ba48323e8c7a511321f9432088dd125e12444f987af934e1cc2373c609204d0f16648839d104643a428a82c1012e247c17388b31172233c441903f052e3eb45cf838d07b618240b2420b91fa0b9c1ce83111922208c0c890e90a2a009c71485f5012e258c105834b018229ec5cd86e725c1082e1738963192243a4021874f11fa0e741888823032214540138e29058217d404b891f05ee0f145cd8a73173e35ac91082971f5a518c1c68b97014e1bb4375887f1102235445c88f904161b2e4da80d0878b32441ce8823032243a428a8027012e247c173903f207a220c45088d5117223e41e282810c5632446be839d104643a448f82e70b1603144b1816503721b2a105c3d907b6082ca0846cba552475c799820a8a4732441ce88230c6243a428a8097123e0b9c79d4403a01e4aa21e4d08f2a250b5664890e90b0e1ddc1ce8da910461454357809711fa0b9c6148c011d521904a1588e905aa000c11042d58a2a025c48f839d05ce0b5472c896285ab1bc43bb8c2c8583276c4078c91073a0b043b688270c3e0f2416a84031ffe216c3d785d10f9231da201c2d519220e74160876d104e187c4ed885b08061a643de8522882f10a48d59402880732441ce82c10eda209c30f89db10b60dec99b8403266e105a16ac3c919220e74160876d104e187c4ed880f1072206c7af869529a24cdc16a84178f76325c00842d5901e206c648839d05821db441394d113b620e41e48f5f0d2a187c42d891f11fa507440683d105aa51f48eb85690c121b6c5848b5d03e6017c94643c985ce0b043e8896313b632441ce876d104e0f2430f880f1036105ca688a29235a21844068fd10dc61b2c67a8a0110b621449938569275128a637486e11fa21e04365cb610c562dfa20bc2e70582258c1bd89db19220e743b688270792187c42d841714721b2c99b840390a20fd41f884028d97216c34c85238a460b6c3f045238d320fcc29187d70d8a1b2c5144a39967a1ba43708b3f0f022cea514c85b286201b483085a2882f276c20b8a0194961a6220bc9db06f60b9c1608c91073a1db441383c90fa2218430f885b10a2203416a89c9266e100a16ac91f07a2475c0c3880f07e22cdc50c8b3f0c5e0b52201c03d0ad21b6c20184170fc1218642d808d0396544c20089c88fa30b9c2fa89db19220e743b688270792187c42d880f012e247c53d8a3d170a518431786310f5e21843e8808d2a260f4440692a923ae2ea413e827702c23c9c5e84861974634c45d489630f021b845cd47d1901e17d45c289db10b6247ca2a80910a5a544c40683d117524aa413b8fbc8f5f216c34a941d0ba231bc8498c770b8e16840e88569275233f21e4c61f10b61ebc3da87bb0f7a1f2434c803d0db6079467a88608583276c40785f505ce0bdc51c82c10f6a0f245d18d31139a203c5c287bb0f7a00f434c87b510b615d45b38c6f0ba2071408586dd0ade1f421e4c2c10f761ef401e87b51472276c40782e7079234341fa8b3d236e27346378ffe87930b043dd87bd007a1ed451c874f13b6203c1738a01079228a48db89c90ba2039a514c9db0f7a1a643dd803d145607ac6058a28945717746e44a2993b61ef434c87bb0f6a1e6440789b911fa32441ce82f70fa24a341a58e21180228ac06582170e26010c98d8607104d280616087bb0f7a00f43da8a390e9e276c42d88fd073a0b9c4e68861167a07ac38982171c520d0c64943c985821ed451c880f1ffe0f244ed880f107223f4648839d05ce28a45f3834720462802514c9db0f7a1a6442d880f154e28a488f91d094531d3c2bd916894033d7c3a78347061a02fc50085e9292228a42bd91d1969633045694a299ebe17a4a488a2915a145a64ed87bd10723d7c34c885b11fa32441ce8aa715a20d2c7108c01017e085c5009491145333045a44a018b46187c3898043104d0b0651c89db10b6203c41c88fd073a0b9c16091691452544ca0e91d1139a3d7c5008ffea3a340e459e4d319a622e12514c9db10b6203c17383f107fe1004426803d0ad22cdc5149399181217448dbcb3d23a22732514cb3d14522cd25e2ca7b147a2f128b4ccd705810b5604b891f07a20fc41ff84012552475c01e827b04ee057c296887b14ba2f0a160c2d522d2276c34a941d10b6203c2fa881b05ee0dec3ed8d15058200f40e581d1272e31bc2e485dd154545a651c891f13b60b54a0e83d1255209dc13e91d7101e17d404b839d05ce45a44dc891f14f628f45c28b1317463c9c0af81611dfe11043ba8170a2d3276c16a941d0d2a272499b83f527460b8c34d42d594721d3c2fa88fd05ce0b544e691b710c245a45d151b794720b9c16a89630dc6276c42d8d110fb6429c12c87131675) (q (ReplayFast.packedGroup 6 0x447c02d86ea8f2b17443ca911f00b641e23cac2e3009a417430f8655104e1e545f98b9e8f2b2ec437a93f70f2a010a375c5e520f11b9e57080f9150600a410b8b59009a09b411a8ab7121e257424287f510ea1d1c82646e58582082c2fa8bb1123e23f4648839d05ce0bdc4118feb030e3aa45ca838906962d148f983d10fa22b82105cc91041635f443f420b8dd632441ce85f50416208c874876d0016247c47e82e710fe18ec0c38ea90c620e2491a834306964e5c59b83d104022b2c5998a5d167217a478d8b350dca1b9c59d487f9922082c874839d10461454005829b0052025c48f82e7110629c446a896310c20f6c52e887f0806001ca0d486199220e74411800b123e4aa48eb82010c12100a375c5f504162d02291c5e90bba4a02105c1650416002c48f8c91073a208c37588612552080464890e9073a208c28a800b053600a404b889d0bea29ec1738a710a46100c4b14861801600a464890e9073a208c28a829b012e082c0b286eb1106246445c812111fa0b9c1eb8a71069e0c344b1858b26191bae2fa891f11fa0e7440d82e705ee0dec0bf863b030e3aa45c88389068621c40f983d126690596105800b042e247c47e8c91073a0b9c41181650c76061c754838907a20b8c1e286eb19920b5437dd3fd0fdd059664890e9073a208c28a800b053600a404b891f05ce220c44e88a111aa23a447c86fb14e2258c430887f0806001c1008387071a0f6c0b2440380163244874829b073a208c28a80970052228447c889d11d2220c46a891f05ce08846d482810166059403d81b9080521860008075000629bc1108c391b5250b237dc00b00523244874839d1046145414d80971106235444c820b123e0b9c357887103e629c44b193b307a24aa48eb820101661824320816500ea3cda373d21d115d1b9614d8029123e32446d486fb0502258c47c857f0afa2202105cc91073a082c37286e710c230e4537887e90c330fc56946e7992243a43b6800b042e1c4c44346e5992217d440d820b21d20e74411851500160a6c3b68029042e025c48f82e715ba39e45c886051d263adc5b388a111f229c417189630dca2c4c1ad8273009a3e0c5cd93c7043636a437382808dcb002c0148c9121d20e7441185150536025c44188d50bea247c17b837b1cba02cc0b280ad29c23e2a16ac35b2111082e2fa82d515ba218440d82f706f6082c58983450dc9082e438835b04151b9616a85f515ba23f41ce82e7061a032c8178eab14f62184357800b0052025c48f8c91162639741eb92a904020a4c46e882711a6227432088e910fa182411086e512c5234e648839d05ce025c2fa800b10c20b5447e8add1d5640bc18680cb16ce247c5898e5d07ae4aa4100829311ba209c30f80bf05c6085c17b837b0a0618bc48b88d311ea05940d6807b29c203d401e900f121627cc42291b30f322e8c736824b27ad245e53d802911d221f411084330dea443246ec2e314f621c410b876d214e447c026826d184206b446e87790e262e6a46ec0291106227453888d510fa258c2c0816485ab218447e8c91073a206c1bd882311ba3aa416a48dd90e20bdc1a1820b247d0b561738097001600a4648839d104643a428a8a7112c60a6c45088f90d5e247c47e830d0b16190443f86090006298c16a828090ff002c64890e905360e7441185150052025c3188523113921864388c9121d21db4365c2e31d01105e0f9803f294d082e1719519085e105c0f5911f007a06460268ca2807f15a474087e11d3a016c008400b91fa0b9c1ce8311004e38a404b891f192243a441185150322002c37a820b007e220c6b588d5117221841a589630eb20e1c1c681b9014e1b2c0b24861812e32441ce882321d2145447e82e70622009c00586f5032200fc6b5820b058217d448f8bb110fe2c4c4b183d710c121fe17385f50416025c648839d104643a428a88fd0622009c00586f5032200fc6b58a510e361db47148343168221fc56e80cb16ce021467590ae90ff04841918c91073a208c874851511fa0b9c18880270322025c01f887b122a0d3c71448618eb24aa201fc8fd05ce0e741888c91104606448748e29058217d448f82971f5a0e340dc80a7007e18ac9ab816511a6245c4308bb107ae0d3a430c8fd05ce0e741888c911046064448f90e9052e0e340538fad037200fc315816511a24d5c31a858707a21ddc1058e290582025c40d8347078a218456d881329a521862c383d1103621843e88b4529a22cfc52e929d28c63ea459a8f6b1679218631a858707a2206c5ca8b8f14de518c7d4924122423dac92543c5868e218201fc8fd05ce0e74188891f192243a414b838d014e05647d681b907a21ddc005882303221db405f8e2910360f141a3834b01a222cc46781650c0a30e401f886196162c04a80923e807f00fc5678b331b9e1f4617186eb90e253c201fc37b0e261c441128471017a4ac401f8ad515b62b2c3d98871057d0f1647e82e7073a0c4448f8c9121d20a5c1c680a71f5a208c0c88e29058217d45d88b6707ae0f1406888b5122a0d3a1e2cc9121d21db400585f50eee2ea467582e7123e3eb41608bb116820f5c58983d911fa0e741888297071a029c0ac81b9041602fc7148343012e04840268a4928c608943888ca3174611c44b186ed0dd62f1405e852d007e00f2105c00b11fa) (ReplayFast.packedGroup 6 0x99e01d8039036229ac2bd80370cfa16fc4bb89a9196a29e426185ab0e361e6443582bf14e61d0c53085f10ade066465d880304ce1f8215fc86b0f023ee46578815057d106e01d81b114d615ec01b867d0b7e338c4f984c30b561c7420d44c3836229ac2bd8039006a00dc4fc803b0fde29ec5448a7f151a16fc4b98977192225844a389a919b61cb43978a730dd21e6453c87810e22113c5488a6f10d61f642ab856f09862982548c04f0c4a3a1441186110c260a7428581851ad52a3633e86692352215c5374a898fde098c53d4a85900e29fa0d8c1b114de203c541803b006e19cc2de803912ee26a465a881314f106c60d88a7b101e2a0c2d58039007637dc5308a8514c61fbc505874112ee29cc4d48cb514f21e0488f8a5c950b06c453d8fed14a336ec53941b18e3606c46028148836329444bd89110362295c6558a5c8363203c5418039006e41fc0d84a718bde42ec52e4a51901e2a0c5378673006e00ec2de437f8c260dfc420432d809e333c7a480fb188a531442093b5065a3fea51cc16d017928a676d8af09403373c0828a0126864ce421082e50df24062500d4f5125a27cc4f8890b0bea487a4fed1950a861f82496cbc90e7a20f248bc69f073a279447f935684033a1c100427184e209cc123912291d71cf49d748dd8e2a111c5f848d5989e2ce2024c63d1dbd009602780251fba0122469c04f004a00d45e9404f809e2ae46278a94918321c421687e103d60dd245cc78918c636ba440c56d21151df62b48e9d0da90f869e688da86eb15a401e42d78ca2405a0b2c56f1c7e1a64877911f05c61eec01e81eb23ea016c36d4099a23e53ac3c78c6280e70dcc16b4071849a30da037c24d1b62101ca8c40538a9e5462027c04f0fe501461aa911c809f2a541ba888115120d2c5428347151a026455e886705c60d0c039807100de014c027805102ca2a6402593eb1a9e2a5c6dd8aad100e1e243f1952b0ad6318ca76416590ce0b8c2588c5b155a1e24845809b9a9a4e2204cc88115120d1c546834b150a0dd455483430efa2b0404c867311a62a8454e89fd0c6a2a441ce88b881330dd4554888115120d2c5428347151a1df4560809901361ae41a38a8d06962a141a1807300e201bc029804f00a226444c7898d19c605946228a91108220f45fd89fd07c22a5c550892d11821fbc3908f8e91a7199c3398fc69173026404d8fdf10451df61718099013620e442e8aa729da1df433383970c4a3f84411488185c60d0c4408a8506922a3445c8ab1049a06246a78407009922e61a1807300e201bc029804f00a244746dd932c9103010454c88b9229a1fbc3a38881155a08bc95748b980822a6403487ef11031d1c5568cf519390dd61a18881151a0d1c1a48a89150a2a540f982e310e254041ba83d1072e45341de83ab0ada2af44578ac111721b6c33381d527424eec20548b98c3e14a470790de915f15b443894a307ea1a6401e86db0a523182440c881150a0d2c5448a9500e601c40378053009e01441718871115e1fbc45c8a970e822ab41178ce7239d22e63db8188915f0b8c8778a99009a1fbc3a28d511561221e72781f117964382440c343152a08661718871043121fe0718ab30456456a430c3bd23991e5623585a08dcb1e047dc85318f5a204c3b5851b220a385220dca6b20de299a201c5310d690dd61b494a685830d9c60f42af80da442c659420186ea21b41718c671b5a09cc1078cc6812f123407c8345179a333c55b8d8d090a4bb4338933080af33d43c6926080170b04105800b00ae2d12005c6e50582082c0058029012e247c648839d05ce2e5461c90e910460a6c28a888314e223544b188610806001c100925680af0b0410582e30bea2ec417b887100ae0d0c1a591f315c208663e884172a31015e160820b0016085c47e839d05ce0c3405f887f173e220457080cb16d6015c2d182058caa2fca02bc2c1041621fc5cf88fd073a0b9c186888115c2032c0058217133632442fa8bb108362d6415786af0dca00a404b89b919822e9c7ec8713175a1db441380570432081410089630eca18248d740578016085c160820b10fe2e7c171839d133632442fa8bb111fa0b9c186841b110201341368ae116b208d45248b1701962dac2e88b7b01f22adc6608ba7049621c45f981f1055e056438a8599017e06ac01f803d035a1c4c3b688271fb22eb4487895d090a029c3728a830052025c48f87950882015c79a860928252206160820b10fe0e744cd8c910016085c2fa8bb111fa0b9c186841b16b202fc43882e30dca00a404b891f189a07cc1b99501082e09ac1e8808325520744100829302a208842f485dd11d62dac7af8d69114121fe17385f50582002c10588fd073a0c344cd8c91042e2ec420d86e782362d6220dc0bf05c6447c877876d1992209c570861f01962dac89685e5173e16a491b844f254e44ac5d342af91fa0e74173830d017e0b0410585f51762002c48f8c9113360e2491a83d104ea0804149950115c240bc0658b6b10fe07ac157911f21de44b42f2876d254e2e7c4138ba70c3e44ac22785a8855f07c41e8950105c6085c5ac804d04e60d6c20d8b170dce2dec2e8811b173e459467a82ae90ff23f4186950115c2032c5b5902f017e21c41718c91085e10b41ad8b170f2b21fc1718bb1042e1e543738b7a90ff))) (q (q (ReplayFast.packedGroup 6 0x3ea2494c04f00023c0a320c04f0c812436000804f1f0d23360008a9a9153000477b48a58002013c775400d8002003243cc00110f1228602780011e2d227e000804f1e3121f6000887c90eb000443a489d8002013c5e1489b8002013c4544899809e000445248858002013c44248838002013c44f407f8002013c03f487b809e220a42cc04f114101660278058909f013c44e4847809e21ea400c04f11311ffe0008ef48ff3013c000889a8797000402783ca8e5f013c5f1459f9672167c59a45fb98ca425a2f8c9a719c64bb484b8ad6883b42fc427841c8b7f123467045b7867a53f419c455da6ca2c62267d2451655101e5d88b2b17462e6c58986e113c506c60f985e1036241e21d4c1e7021605421b5d31f02a10d7e0ea8dc884cf00049da8de51e2908062f981f32a0507ee07191c90772456a0d8c56f21ca24ec8e34189948e0ca4513407983e6548203bc6932a1900de06d8167035500169c4883705c23942000ca5d000a29ec01b8a4f000229d403b8a73187e1fcc62d8a530692298452b824d080e062203bc00514f600dc5278c3f0fe6294c03ac3432239017617194e8806f001453d803714c21fcc3f7874714e629740008a75000a29ec01c8a57068e294c01dc22f29cd00e61268cd7099e46049534037800229d40028a7b00961fcc52e804105c6294c6a88266806b0b847274005806a29bc0028ccf03f600dc5334035980a07ec0028ccf1416298a002c03514c229747718a5d12ca00d45308a6f000a203c63e885914d6294ca7d8a63209e293c1bb8e8e800b297401c8a53000a31ea01cc1fb14ce29bc541867314ba00ec01c8a631f7e25ec488805d141e30bc1a193c080bb013c531896503f6299c2b9928f150619cc4c689df00ea27e401d8a7f0c6a284c4198d711f2e208c35a850d298100e601a917314c100de01b803b0b7a288c339805c806b07ec53380370076098c53f80351506203c4448a6b0af62a342db897314ba0dac4088a530bea296201ac04f03f6299c01a800114ea3014537826314fe01e403b803900ea00dc4fc803b0ce616f4386897319c632444c889f30aba29c46e28a4f036229cc18e8de514a640fc74c887b1252270c6d487a88363013c648826314fe07ec5338077007201d44fc803b244a294c2fa8e9929ea24a441188170c4a29aa01ac035149e211c52e405d951e2a0a01ac4b103f6048401a834310021ff443585fa806b07ec5338a6300ba29cc0d88573006a00dc065812f118a333c7f9405d83f6299c5318573000229d401a803708be0174065831d14a507ee52e8005197a0d7c02681fb1b5a08021afc0050bc61ffa0fdc1fb07520d7c52e43a994ae489452982e5075200143fd43a983f60d0c01c8035006e17542f187f914c6293c1d480cb0b7d07ee0d8800114ea32240fd8a6b102e29647e08a4f14c6032c17385f1007200d401b8345075107ee0008a751002176c5378fc1149e32245318035006e07ec4b788cd244a294c065812f068a17c65f48a5683f7413c0d8d22514a500060008a6703f606c463f8a63007200d401b87fd0ff60d0c2f18a4f184e36b452b8a5305ca3f222dfcdad14a507ee53d81b10002299c01c803b03f62a0c2df8a4f14ba203453c86e90e5e29441b982e30be224344d487310e5a1e643a28741214e1f8474f8a6114e61e242b3947d280517c652b8039006e0ccc17685f094a30d741f88f1a8e5f000453381b1101a29e4374880f14d61c6c3978a57068e294c4088041100a130c52c8a6114fe29cc02193d305da2fdc9648a63134a46444cd844f140d1cbe086872f154d16fe2df8a7a90071a8c94f472f94061a920fdc1fb14ae200c527834918d629cc01c803700761cbc53c8cb5135a244483f8ab714b2294c6218a5c8e5f1e0464e872e900707ec52b87f3068e294c52e80410986298462d8a7283f707ec6fb8a6083f700045338803021a07eca338a5c928f0d8468c41fb9006000453385e1177a12741b091212a3207ea401ca4f0b7f16fc397cc3f14a516fe6dd8a73098629720d8c00514f6294452e81b114a6130e1b38c3d083708bc1dd8bf2857f174c6844267868e295a0d8c00514f600045338a5d03620d2c1a38a4f14ae099c3a2854714c1099e00287ef14f506c600287f314f500164368a5c80030004541800510aa06c4535857b006e00ec0028a8d0b7e25ec48887fd0686309c6d693c114a500160d88a6b0af63fcc2618a7b0e8229cc0008a83000a29fc15f82670f1625cc20d8a53001617c64088a58883708bc84f836714b90afe42e8a5c84cf001453f84c30e8229cc3a28a6100022a0c0d88a6b04ce33ac53142678b56282c3158973189a329c2278719045e294c6b9800b14ba293c52c90a705c60fac03987bb264a3082002c001100a2a0a001cf83045a3942000c4c3036229ac2bd8039006e00ec33e85bf12e625dc6268c91135232d453c800114f61d143a08a6114e61e0464e8ceb14a6298c542862b0fe626cc1838822800300ec01c81b114d615ec01b867d0b7e25dc4d48cb512e625846488079000a000c00089f904ce29bc1318a7f0c4a184430982bf1d0a208c3bd8779030a3e6215fc1b114d615ec01b803b0cfa16fc4bb89a904ce29bc1318a7f007232d44b98961192227e45484267807600e40d88a6b0af600dc33e85bf12ee26a4133841b0e61) (ReplayFast.packedGroup 6 0x28445818b072972163c52e80a508a60c743ae887920822b8a1bfd1a90cda15d431a896512d224c44f2881f10460a7430981850c22142c420883d276a0dfc0dc87530a7253d440a932e90db313c46a91a90b0e00bc5558ecf102e4a4c43688410b3e4ad431a8a0113be24744f288ff29ea0524580831d24d22b9c29f91b526fd2aae43691a90c6a15d43368b3b166238e44b28c4d12d224c44c789e50c261ad440f8823035e0a749da8a1914a521b631a89f1192228044368ece9403161c4118149102e0c74934486d8c6a46a44f88c91187a1d3c411881f053a25844f989690aea19b430886130a16061471d8a31155517de40a8c3c8bbf032c3e640dd902a3f32017cda50bbe23548d485870bee205c767866d17a20bdc06e881b0c6a0b8c436802f1bf21e6441e89f313e225a46718a009b4b177c5e88f6f1e31177e79788d50bee205c7678bd101ba177c6d28b3b167a1b848da85750c6a2b2ca798b009e5f161c2fb88171d9e15d45e880dd11aa18d4693907d189e495493e45f797a223548d4858729ea356c4f885f71e5e19b47678e6f02913cbe2ef91a91b4a29322fbc8d517a246a474989e512d2161c6ad89f1131e25cc17b86351dea27bc97e93430bee2c1a5e8c58717a20524627831d15cd2f466278ae711aa46a4767866d1ede18d462585df15962c045e88b3481bb3dbc62780dd189e489457340dd8dea23548d485870c6a3c6406e8ecf0aea19b456594b314322c04065896512d20b94a438c4512622794774883d0ea22a4278cc2f711aa18d477a948c9e2f19b470589ee9e2b098c86349078662241c0974f0997d623843b0876305e63c0e27484e504ee2ae277fc87912f62112698c5750a2d2a3e4b98ce3189a27cc653859108b22a3a5e9c9f317a627da603c9f112c227cc4b4862d0b22060c309425386c616ac2db90f304de08cc603903b07a2094a299c5331a613bf69a68f109def153c19e81d50105037673780dc9113215442b87b51112345439b825f2329112622487109deb313c2cf4eef91e62272776c0c5019a2ae2775c5410ed53b9633986692352203c76749fd85c627f439a4ee387ea4c9270bc0d7263e054a114c0e104512efe70b84a10d4251a24dfc65d17951c964cd870884530dcc11442bb80960db44df82ba893f127c39245639ae6124a235c109177d062e02583610ac601b40a3846b21e60914958818a8ac711cc2b184de9dbf3b3c3f78b8497a725a46718bd29c67298c4114d7fa13635fc7194ed7a21220fa767cc4f166d3ac6048808d1ba508f644d88ed04793a3e8ea91c09cb307a482a814e800b44440024e35a30a1c4a710c96112e521be7da8fbb10dd383e6318f9c8b8b334470b8c250f6e1712002c78910ce2a4c63188b90009372624681be9b6709ec13b8aa09b6309f443a4dada1fa071c6d4c1c50675368e0e284269b0b199c30e8ece9aff4af48104d73927a226a6b5c54f2229095e047808d095a007c12b4d5780b224e26a8c1d51e5d33e62f58cf88f2718ec35a40038cba1e4c0014d3191323cfa692c0870b453466048808d277133862548f50998f169c23c914c997709f45354cad877a03a441b865b011531f62538f0898df038c1b68d24979f11e46374ab5911221543da8bcf156a1cd2151c06728420a8c5f943ff87fe4d6263dc0ef1e2131de07081aa98df1e2c38c42c184460b02633ce9d007931966dd90f898c32ea457b8347162130f6021881e84c30544130814e98732ebc6d48b9a865b0cf419d8235065930be3ff8840985b133c4704c298eee1dd44004c1f97222ddc8df8669101e2e12605cfb51541189e30c861514ae189c4274bf1975e39e47bc8af897d30fd49348d8497c74c7c2e44bd3932623da5e1c625167a2f0c5734bd18af603e45118a1919c6045a5e2c34505ca27cc4f889f7121632444c980f51aba208c52983dd1d6208ec6f54bc385ca15ec7878345024237a455e8c7912e61b8464889611521099e4c8826695834ed444d4abd8af642dc4b188e307be25cc4c789f11bd2099a18ac317062a09ca196c3d10659045e4c089e513e6184c30889ef022d2ae643a88008537117c5ff870505362a0a558c89910012abe5768aef0c362ba2464c36f11910cb691590da812f44e4214400180020cb2027c04f012d2ab60278bc49557013c6b54aa9809e3b923e6c001009e1f32079c001009e03ca4abc001009e255a220c001009e1102550c04f000244d222bc04f0002115a495c001009e24aa54ec04f0002538a05ac00101692a6e027944e8013000402780089533013c0008ed6952f013c0008e34952b00040278efc951f00040278cac951b00040279066822f013c08b4a89809e0004a204a85809e0004a094a83809e491a53fc04f285500ce0278032917f013c45f4a7b800236ca53cc0011dd929d6000919a94e7013c0008d7e874f013c1d34a71809e00049824689809e000434444c5809e000426243e3809e00041f14a6f809e00046d1438b809e00041c543d3809e00041e94a6b8002013c77f48778002013c43b415b809e00040ad4a67809e3fc2531c04f22612986027912e94bb00040278d5694b300040278eee94af00047984a5380024232527c001009e2aba507c04f1555282e0008f6093f3000479b49e3809e3ce229fc04f000214fa4e1c04f00023d624bdc001009e)) (q (ReplayFast.packedGroup 6 0x269440289b9162a1dd43b0460d8c1a3c1a604c85b101e2f9c5838b0314c62c4c2558b0f0fee1ba43e08667134a20144dc8b1516021ddc99b820d0ec609dc57f44c7901e2c245e885e9158e298c58985d1160e2f9c3578b03142201644ad8c09128212ac5878745091a359c60a8561098e04a43fa44ab90b6298c58987b5095530265e88a63162620345888b030ba22c1c4d187c1161e1ed442d85e90957013458084ab181243b4171813701121f7a604ca630fea2c4a3e0c7451be912ae42d8b0314c62c4c3a28b0f0f6a072c1718a4b0e6a1f042554be194c637dc5894bd194c62c4c58187ef16021d1442e8b0f17871ed44fe4aab8dc2336c064823c94c7313c58048a9961e130c632450f932227944f98de50d66207c41188a90a1e298a552cbaf162a32dc56f4aa38dd21cd45d14a7d99ea4042521c60f0ec928be51e8af9073a209c4f289df11c624742c0858307124aa40af827d0881228647188a0942f3c045b347c18f8200f209bc5690ada21c4973914d18d2071c0f88083026d2806569856f16960d2c43887f50e8e01745bf49dd8bb212846e894770226172a4edc7bb0ad21f82106c3eb2a261eec01e81eb041a1b6c885865105c251aa4e8c2e52065235611688d38bca442c7bf48d183164fac01e462989ca18a430848c586e63b42444c3530ada15a4a8c951490db21b441688671d4121b6433879905c60dcc9858e9f18c521ae9048e4e90af318c3eac2e325b91c9e0f986530bd20b5c97d914b0b4519c621387d5085517d64c0896112d2263c6d045ef845a3e0a06ec5e30012206c59c8b33167a013c8a191a901ba2cd42fa80b72792002459985f529be450c8d48b39016e205459f8c3d0bde46a22fac009166617ac67845ef93be311473b85ee88cf18e488140dd80122ccc02785eb19e2178c0048b33009e450c59e91a9167227441a18b0105ca3b9450c8f6f159603e462b80dd13e6242c67180f5156e3674338857f0e5d03760048b331ede2b2c5808ee5143233ec9da883d1d5e22648348b3b01ba324475b92c7207e200206ec0f9121225cc55b872714f9013e59e80091666178c598804f0baa3bd459a848d01ba46a423394f50bea25cc4f885bd149a21040778363145d119e23385ef902e3b3a233c0dd2352178c0048b33009e175459a8ef50bde2b2c5988b3d16720bdc3f6857b1b2e53e45e18d011ed625cc67181db0bea27cc9da892a81bb0024599804f0baa2cd42f18b31167a2ce44078ecf1b2e25cc4ed8466809f2cc40048b33167a28642f18b3905ee388c86a91a919e22b2c5fa8b0105ca037430f86390c7635fc2d18ef5166a02fc246804f25da03e474c8d6d11f62314671823b07be2a9409789f3074633ec46940dd9c4603747678cf100122ccc58082e50bc62ce459890d515962cf48d482f717ea286442b8ef5166a50ec246804f1d3220546b689df131a08ec59f83df1046488c5294857a352205c05b40dd80122ccc2f18e2319e22c0459e91a921aa2b2c5988a1916720bdc312866d28762f1406e47fd983a3a9a2f1cc050bb70024599453f8b2a0c04413450b90fa253a0a4d029144d00260a493610011111601e869318110de60d386de86cb07a4084815486b300f42b486932531066600e931e829300244ee819902920d6474380088333002442b91a906f221ac0cc87fb0bb60d944098ece833306640044379801206640a485870012215c8d4844506ca0de47674445988e00220a4c009188e11140a48ecf0012215c8d4937303320d92222c9dd0011052600493730b0e205ca7a814906b2215c8d4886b184e1ff42858799088a396a285c7370e6a096c46e444593e2356c573436595ce2b2c3158b3512fe2c021acd07100130d64726800886b3002464d836506b2002440785871036388c40885e306ff2fd45514365888a00241b28a1716690d96222837f06ca002450b8b3c86ff235422281211dea00244078ecf0c6a142c2df802706fd142e004939d142e2cc21bfcd970f9a25ca1b2c31d06ca0dfc222cef506b2235431a948d193600221bfc0091112215465e4365801221546f34359a9ee00266278008805f20f440a90f0801300bc2c380091d9e4edc0a44009943223548d486350aea19b4004837b06b231144988841107a4ed475686110c2614e40b08383113a23843ae844514ba1bb443c4359805e235431a896513be208c935839706b1002646a91a90cda15d401783230c6a058c4b289df10460e5c0048ae706b30d645f0400991aa18d48d489df103e161c411829d131a25943368575143200bc82794b31d6e0d9473e8b311ad2002435a89f1036a2aa20b1cc45126221040b1883c86ef19b4622893110824ed44978613037224aa0b1d3b50c22184c0dc85391255029657480cb159900be2c388d5005e3b3c40b94f5029246a431a831d189e50ec93592691486167c4f289df21be46d447f891d17ea14fc573402f805e27cc4b489f10aea21b446a86350b1e18d464890b4805f23548d4866d0aea181443685870c6a0dfc017858f089e3ee47e68c1b18320ddc7898e75295d00be46a802f10da0dfc8d4866d0aea161c31a883d0f321cd439b848311ba083c60691a90cda4ed441e88410aea18d47429481106627944ef85391262184c0dc889d11a202944f78591014e060c0b140a58f321c6c8d4866d0aea) (ReplayFast.packedGroup 6 0x2ec2500c4e909ca2ae2158ce510561276642390ca938f17b468446a3a8b60ffc08686a3299d221e07191e68f2b003446b45118a22118a285c50b09d51a7e10d887c84330bac43e403b966e00ec10c9179170100ee7678b8500762bbc7638b0887fb2aa435c407186b601c210ccecf170a08646dd8b7e84330ff45c388050d3e0ff45c3871b0432221c5a5880710ce1e2417191f9214e54ac67482d118c601b4a6388368d3f1e5434f48879d9e37dc5c2479587fa44445c3437f919a1aea0ffc1ff044100ee76f8ecf170a08643ca8b6d16fa2e0c4058b2106fe2c2401d8ad313b20d2477e912486ff52541bf47d190ba2f0a3d5c87717911e5676f87950f561f445c1403b9d9e2e140208b4b0e8e00ec5bf47d186fe1f4439a837e8fa33b3c5c28867077a4a9c3f9834915a6079c63447ab9d9e2e143e884a116960d9c88e87aa8fa30dfc76f47958f2a3b7a3e5cfa30d491e561bf8795049a2c223cacb091dbe4b448be951919c20dfe767837f1709196663587410686341c8ea440f8e7e1c4a158c7950561086659b8a0104322e0c1dfc7c90f9621c43c78bcb18c619647c942198432447c5a542198432271c5c38bf110e2221c5778ecf170a0d1c1a58b0915a61f440f983bf2a32103c5f44bf197e22dfa440c8811c1d2fc6767811b17092fa64388ebf1c1d271e7678b8516fe1d1c4e3421990e23b3c5c2805d170e08643f94be785c6339a5e8c87100b92e262b787d8940328045c1c3fd170d1f5e43887d718c6195c2b6878f0db6107c3ef47d790e22d748618bcb0fae3a5a5aec87110d620dc9938bca877f21a432986591c9e195c1df8d2e94ef0b8c3f04a0185c621a43f08a010ada318a500c88715de21a47678b850faa28021f3c3e7256d284600594a8938f08643f8437f9702130c1bf4887910e0ff610c83fc92ef0b8c1b38428928305ac0b348d18ef2211a443cb8711a2221c5c349278456393a443c3bd25be08ac44348d1877a439a44bd1c721e9106e0458651111221c480b86d5083610446d3884999423492262c3170b45106e04582e30852546499f927a84333b3c10c8b85098a2dfc20d8b0906922cdc01d8ad2883708642628b7f166e08bc20d925a898b08641a18ecf170a3b7c3a3874116962e044248b0922de13147ad48499d9e2e141a48b3700822b4a3d5cc5b16fd11ae02082bb8bda0aec98442199d9e2e14577834706962b4c10c8b09166e1eac114c5ed045211ac412c5ed11a111ae0f3846a8f572c2459b869f00722e0234fcecf170a37dc5a5460d8e0e0c1441044c787a2540210ccecf170a0d2c569834716122cdc26382188a93471c8c644c79d9e2e143f781b317021d142a38b4a84333b3c5c2834716122cdc5b6821916fa131c5c08bfb1642002c4f8914119ae4dec5c442199d9e2e141a58ad3068e2c2459b83430431133617194a6898f04145b68b5d1d9e2e141a38b09166e206c5be8dcf098e2e0c37483a713ca27cc4119391072e2e24171885d29d9131e7678b7d170a2db42638969142636ec2278fb916fd131e4f2869f102a2c821d3c96911c60bf46c7418f831e0e9a1fececf0fe62e121bfc74116fd097e1b980d3029902863da8735093604740508bb7045e46c48508849297d028684780a1038e074439a849b0e6e091c08e837f00960ff423a91b1099a098499e80d304be508403643fd8e6e423c05081d1038e0fd408e83fd06fe20147b791e30096389426380bf0e2a096c0aa85f307fa203c5f487f317e1131ea0b814c86ff20141fa83fd101e0dfa08ecceb0f0204720b3c927072904a63f99436823b33ac67a84c7220e17ac23b8bb70f122a4c89f85ed29be483c3b68927149618342a487ab0936036c0b394d7200e02f4712861f0c9e03bc08e81d110321ed439b812922b208d48f18333121232444128aa48f5711dc38a8ceb0e6a1cec3e48dca8a93205c2a493e501b605ac05e81d10729183695380a08a93152427f44c7834a016c80344c5866e3582255c22520550e2e3d687dc856316842d1847301b601b2106c76d19ea207c742943901c207b430f909d16110826171851901150656171842918d2429c0e392a6825304a42f68a6316262b1c580885d187e2b8c17188a901161ed474f4129901e2c244068b111072298c5898a1116062f442f485d1158e2c1c5f381950f3204a45f5891d199e225c4028b15041a2384104879f057a0adc1588b0f14ee20443b28aff09d21394306838a8413333c6ca89a300fe271c3d58745091a082439642b18f32216c158879f0d32544c587881115261cd47128c8b221601b407285a708e247ac8ae932723ed083658a8b07101e2f9c6ca879914221b8c37886ef0dd21d7c5868b0f10221cd457f84830b7603cc15e92a9160252f4571420991c2082411e4129901e2f9c583804d158e1abc5818b0914c62c4c4cc894109562c3c3a2848d0dd233043cf879d15c6201458a8b010fea0d0c26182e3161a433410b8269046a386c82b867f025213120cacbd10ba22c1c2f48b03101a2c445318b13032a25dc4d484ab0f822c3a0cacbd10ba217a44068b1118123034263885b101e2f9c5838ac716062c245318b1309562c3c3fb87451ace1f0433389ab100a2c5458086310fea4cdc1068127024a2bfc0ae83a1032930364078b0716062c245318b1309ca12ac58786e90f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c2004c0091f1928be0048a2e954b00245524129801204a2551c0091545285e0048a1697eb00246304bf18012478a5d8c009183d2ebe0048c389753002461644cf8012133a5d1c00922fd2ab60048aac8a47002429144078012101a5cdc0091f6d2e4600494e0970f0024a144b858012517a257c009095d2e0e0049436970300249274b7f801250325bec009278d2dde0048f4696cf00249a54b5580124a525a0c009182d2cae00491fc9643002490d4b138012474a042c00901092c260048f8895f3002469d4add801235522fcc0090bf12af60048b908bfb00242fe4ab580122ea2559c009162521ce004887294c700245d74a3d80122d52300c0090c0128de0048b768bff00242ff46038012180a50dc00916cd275e0048af8938f002456e48c980122e8a443c0091735215613683730099210e9da88be904b28c46dd8a34902f2bec3128af08a0b1de48b19481131e1412407ced50af602bc7be895312be184a3fdc0871a4a54242d247ed98b62c0a3e1c57b1bfd189e2d185a70ba641ca0b1c163232d188e02585f32095176e0049147168117560048b1316ee4fe4595440980122ddc5aa8b671c6e2e6a1ffc009101e00ec5bb857b183e2ebc73c861087f7324461e43c780122d021d3c51f1b7215c21b8c2eb14010c7606980bc85171ef401e41a380960d84407856f0be61a641b286dd0daa137c0d18525104a198a131c7b519ad07860048a3d16562ea40b0815d1401058e8c88525110e2acc7d390a32235028e9f5804b07a217cc2f085ed0146058c58c83fb168a159c59c859f166a2ccc9d684830e421364421844f13e625a4405925882c700249e78ae727d617cc5a0837b0812058c3f941558bc22cd42f68b330ae617cc59c859f06c2510c59e93cf15ce023c0aa83d107fe0fe45a28b1927161c8438f8f0c82ab0d8419d41478096510c7b393eb028e0a2c12282631f86055404781e1209615aca0342638212098a145c04b04de0cfc8c0822504c7028c73392b0828f4fac025933d01463f0c2b38147066e1374223826f044a4ac2129c5ed220d058e00493970f862cf44078b39100a2d0ca258009272e203c01d8b390e8a2cc47b3804b166a167c0b1881124d1058e2bd874516620d0c4118dfb13ca07646718d2314461c7c07783a702aa17b459941058e821d1457989c715d10376a5d88368013313c00440b7801625ca023c48d0af638b200aca6b0bd5002613190c700122ccc05b94f704c6431c0b180b710aa31fc9de9143101a0a2c407803b0c4a041400a926914c6389455a8b3b0086209c02389e4816f098c86380091666058c9db91a9002a098c86380b701b9058e1318163218d037608280dd002a53d477a8ae70baa28da0b1c163020b098c86385db06e2041413190310fd904160828623063a39348d483c71f9a27cc67189a7244a094c59a43c781ba167a1b7c80f007504161b7803b161204121b7c31d01ba4efc9ad4105820a33e43fd41058c0a188c18e80dd002a0dbc9df8def159e041476c83c68c471fec9df8263101a188c313836f190d189e1b78c8910aa188a129c04d05162cf45658b3116764bb4246874314c64f6c1294623a18e037477a831d23520bdc1458b3d102600ec3128a19166a2cc46cb8ce30a1d17ae31386230c29178e3b18db30ec1175600589f0878719dc4f0428b967203762f18f14805f27cc4ab8dc4802b3c5406e8c4f002a3c540048ae711922cca00acc4f0baa098c8638ef50012005440a802f14c62cd459e8ae716660a2c40783c323520dc45988fcb159627cc67192ec85172ce400a8b3d102a2cfc50c85d5166a098c8638ef506f600eca25857b05162cc46cb8e0712e632444b091630c261dd40c08e328517098c863800916662ce400a8b3d102a2cfc8a185eb23521e6c6fe910700850846108828a8287050ca42427f9dde09fa2eac817164217546278c4b15cd205e590926d218e037600a8c4f01b91fee13187ed8bb6431a2f3c8170075011e5be8b34802b0c7462782630bce20447378b21180a2c8463f85d5005e011c5498d15102e292c4eb801508e2501c3f68247044a462c39b47ed81b6089a2f3cb2121aa00bc13190c7157a1fec2f38bf5166a2b9c01788112352167c59090d5102a298c3f682e518f2286c4f98b3f107a255c59c4a1b9216338c50d82350e76120c40b8ea700752af65908c05102e2af459090d504c6431c40a803b00862db45bf823513be31142cf87ed0e6e1e6441e881115a52dfe40a90c70076010c5bf8b6c96fb338c5be4b7f93ca242c0178bf514c64e0450d4abd80762c8486a802f14c6098c863859f102a21548d48b7f046a2ce45fa8ae705ca2cfc59a862514362424a228abc96ff047439b8f0b0f8e38225bec57b1bd2238c3718ada9697458c4f84aaf9666188459c4a1b86664e0c59a451b8a524cfa1b1c57b26c616e20b1c0dd15cd013e28d85a6805f205c4088f15189e00bc50d93b716960dec40a804f0baa33c2027c03b0b3e010c8d4832316da277c622883d02c63d8a017ca1b169641a459c91a9007619b49db8b4b00a20d8c644804f15ea00bc60e8aae82c7189459a857b02c52db67428b3894372d2c50d85e29697098c863800919562cca3fec7fd144d2cde5c6926f16c52c8613190c700124b92584c0091e290346068831095df53d45954ad3a352) (q (ReplayFast.packedGroup 6 0x1cee2f68cb28e2b1fa4307838e802b1d9c308827d0b02005236bc7a10f461d4c30a815f02ba2ac2363c961123e3ed40ae93dc8a5f1bd44028b7c895f258425784e90c2112560218edd008612543f744b7891e116444544af92c2258c80a82f314d512563a08805174911d69f687ee8897030c015436594a2457c1a9885d094a1f2a07fc52f0af6125449f88c301fe3df43094215842a2b9a165c2df27aa1f6c165822d0d8d0b2e165828e84c32354469878d1f0508564eb87f304c2112c42e821513ae0d0c87682e3009634d466490d31f420aa42144261889608544eb82610fe643b41b282e30f7a346a1b2c85d06860b8c8538d351d3e1e247d0940284c3112c42e836513ae1ed4a128d2d1f421fcc1308850889721741b289d715d237dc5e18af4842b0d944eb844b0fe609841a1821510ba0fc499b803d06760714649444b86ca085442e83f113ae29443f9834306763e8c98e436586ca0f261f8885f042a0e4e1ad82e32072325c217436590be275c1b2840507260594574874515ea1ed41e44405aa0243b21c9c7f513ad0d96171885f13b63e82130c9d701023ac41a1885d04c243b41718ee318cd09861f882151ac60cea10ac85d0f7608542a28a76842b1eec8af41a785ee0d2c60e800b15bd053e2ba90651369034e51b8ab315de2e6c2bd90508143071c0e8808f24a2069c5f7804b014210140a785e7102a0e4c10a8d1f09f6501ca6e80d2834f49449e7835f038e07340ea81d1011e09841f483f506e64cf40a8844b0f121e0467a83650d52069c85880a288971c4c388825d27850d961718cf50f8e09961b98431034a0542130c1d1038e09841af81cd03aa023c1e8836504ca096c12e933c84cb1c4c6ef8715195e23745f9876d1c5e1cd40d387990f6a004413280a286cb0f446888f0b0e761cdc202844b003a47ac3cc87111016179c0d3876d002209966c284af19222db45a1426182a2053c130826512e10d8650d8a370af619f455e8621194e222c9b6896509063114551879910890c7e0868bbd1dee3ca2166c2e7096d07be2ec91c721ea00f20c5c09f059a516a064cae701022fc41a58acb01920d8459a40c981022fc41b28b3d15ce0d2c565831f068616ac0648b310096156c2f9856f09be412c2a8849714b630549e8844f03462d1423a81ef0dae062c88593408daf2ccc7f2888a83df17cc02581ef09bd11d6565856f0be6012c26f867d03df07bc03687ef08ea4fa20f7c1ef0c921b5a064c3651bee2cf2003c72d019208f400388be863f120ca83855b063e2cd254cc2ed15312a3e33e8a8e903315d48a446ad90fe11aa302c6050d59198630286608d53181440c46638c0a1aa232fc6050cc513fe302865e89f7181427f417b8c0a13ea0b9c60502f500ee0b9803a81d703ac01d416d82da00ea27bc4f70075192e325803a8c9f193c01d416982d200ea0b7c16f007505d60ba803a8c9b193401d44f589ea00ea350c6a100751a46348803a8d1b1a3401d468b8d1600ea324c6490075191e323803a8c8b191401d46438c8600ea27cc4f900751a7634e803a89e313c401d4813902600ea54cc7e915312a161738a848a0b18e42824a8f8af62a3a65bc3450fe506561b38194803f007c71a44579f9e115a655c0911c81328640d92ce94e74b1c5394c078aea301a20dc36708352efe5df8f20831717b40c54c9b8af6372248bc2e7122d105e4388416801f175c0074c8b8bae391a0dfc57b037d3226156936a8b3b111c2ce48258ede4d72358c82518a10abe2f282ae8a1b143474846298aea18a2013c0271dd903ce35880f2990f48a446449cb894a272a618c66d28892a3643490d095070d9c618402b80562a32014c029150529e60158a789907471c8f840a19bc60282553c85d154d059642e8164894b216c2524c7f90be47d20e4c5d3039131e61a992ba98cb1edca874c6186aa5132627c05b2985312e4a38ff6813321a404c4c4786ce464a61cc65b1fa928ae34b8a2a985b2f2ca524c27a7fa2af260fd415146d307698b8aee98374ab451e4c19a442221a60bd2ab143528e68f98ad29423111c8d8480993920f1a30ec1c722d511a6236902c86cb2fc4112834317e22b9c1a58acb0212320a0aac04b0be60d940aa4225a54e335a0aac24d0096306a040cbf115ce020459e824d06962b2c66b81b30f6a4a9c59a859f168a460460c8469168502060408df71661028e30e803a81032fc4573834b159608941248245010204246ea92b1092e012c2b384d908da305a040c08115ce2fc41a58acb0686023c0258fc31b761fbc59d80a30675051e404803a810308945f8824901022fc4573834b15960d0c6dd87ef167605540a3446987a20fe45088b1884df28e401d422595ce0d2c565834317e20cf49f5804b04de04246ea8567182e012c11292b1092e11a260dcc83194648ba60ccbf106863064a218b3c983320145f8834b15960d0c5a28df7166230542f68b33182e04242d5859f0ae630644f98ce31aca1fbc59881551829306659c93911df5305660a8147182f36ec59d4c15a7d6012c1b2856f0ab6219401e85510a9e1f6478f93d10daa1e0c6a34361a31a471c1248360981b37dc57441a3a7d6216c0d14361821a0d8419e4c098fba1f6416d8872980b2c54944881e863b4c7c18e48a9a79631943f988a906922b62105c9ef0416) (ReplayFast.packedGroup 6 0x19367218d1514963c7401e87dd29ae1e645e48ab2857f14bc53183c7002a221c04f8abd0eda0afc54991391c12007c68a83e705473ebca038e431281007e7048a932272047455a8c51146e007c5598c431f5e0b8ca038e4313ae39540b580db005e059c05e890b07a20fa40778f51046a0cd200fd1390e260f9468c801f04220e5408c816b254e4ee403687350a860a8a15fc52f078e005404f8ab500120afc2f3427f856a09fa15fc8c914c62af473b89f1139a3c942bd8583146e18944648e7713e23244411839713e6269c374888718a21db426189d71d6e30a453f887512f207f43268e09057e1dfc35389c70e22175c06b84790b46522405e477f947a1d3461142bf8c4a19b44648c510226490c98f8ab3057e271c5e28a3c8d4f27dc4c986250cda23246288bc50d6a2acc0ec83e5250519360358067280d14be1e38015000a221a257c479280d0e165778385099d03ae07580bc870b0b9c02889d6813f027c1e3425590222bba0c5c0590efd027e3f487e7002a221c55e8ab518a214bc090864d1436214c57784cf05ea0bb417389d710be298c3bb87750c6a027c0c58a37176212bc4b9898f13e2288c0778ce50f962b4a0c5cabd14c618d417389d706ba2944a2d8ad307a219b44308840813f298c50d836f15a62af431a82e713ae0d7417682f502421fa43f386a710c225cc4c78ead070a3d5c421945b03161ef404f8e4907a209545eb88c890871fa451b8bb1108616e242fcaef05ce275c1de918290a7217c55982e510a6275a42fc85f0bcd21863f487e713e627c44b48c910d4e1644411830113ad217e4058abd0c9a286c310852f140a2ec451b832302421fa43f38c5114c6204456987cd12e6263c4f8880f1e921f2e9da8f57217e22fa326c52f0fd200544438abd156a31443b6864d10c2217c93a89d705ca0ba41758ab3140a28dc5d8880b14c620443bb86250f9521863268015110e14bc2f3885f95de133c173835d13ae416c0718cc68c9b14bc42f864d0c96179c57784cf224e0b9c4eb485f8a5e0054443876d10be2bbc26782e706ba275c540947090bf187c29787e9002a221c55a8c510eda49d44eb82e505d20bac5598a05146e2ec44058a6310221ddc3e5cceb0f9628f46148a0110ea18447108fd68a5f14bc55982e513ae133c429c0151886221a38ac66d0a1d14be29788530e2a275a429cab514c61ddc4e387e9157a314417382e905d62bbc40885e715a6189433687cb140218444b0895f131e27c44f4883d219e1fe23e5ca630fd23a541d289df170a24c49264715802a4f84443452f802a221c4058aef05ce275c1178860802b1bd45be80150737202c577427990ce0ec436b908b106e1edc6c942378dc609e410d82371145005637a852f16fa0e6c00a461991fe278c42387151eea086c505439b957a2b4c3368146802b1db455a87710ee61bd45be852f002a0e6c30c47bd8d421a7401e478d8dc63f4a38ac0cd12d223fc2ca87031ee9186630c8ad28daf219c85346198ee61b8c55e86190ea619744718981028e1884308465d8aea051a30ccabd18a2051c2ba862111c63f4c4c083d907b6302c308439b86f62ad456986e318a21fa426782e713ae0e6c00483c710ce0ef41a9883715f2051c30f84af13e221141e88022870b03bc086838487370f1c17389d710ce0ef40ca43859eca28da00ac52f0dea2df455a876d14360f1c433880b15de0e1430c88371ca20b8400a84cf05ce275c8e4835301b9005637a83c714362df4433876d156a14bc1c28619106e3944170861f10162bbc0a38af915a61dcc3b886e3157a31441cd89d7239203741a98ab307ae197442289f313e2247c4b089b9002a238c3ad87148cbb0b84433876d0f321f6a1cdc6f516fa0f1c433876d156a14bc1c28619106e187c50d880b15de051c57c8ad30ee61dc4628865d073620043c687a10eaa1b5c43b8929130a057c492838e8f1b219c41b8e5105c2196c4058aef028e2be455a8ad30dc605dc9c48fd30b8a230a32ec8670eda20dc32d861f10162bbc0a38af915a61dcc3b886e318a219745698c5102ee1f2a32ec7a10eaa1b5c669865c8c33202c577814715f2219c3b68397077a275c75086188cbb0e341c3815d125118661738ad30ee61dc43718c510f960f5c307d17915650e1637a8b7d14360f1c4058aef028e2be455a852f15a61dcc3b886e3157a31443b688c900121e3432e8397077a318c4eb82e70f7a2acc3e583d107b20f6c307943511c6257c4dd8fb515421d9c1c286188c1f1dcc3b886e318a215ec51b8c39147a1d0c30789a510a6436a307c9611372217c30786090029217e4b0891f071a1d6c13e85ea8f9721147e989f10b02247c1c48cbb070d1ef68d983d713e23f4c363891f1e4e160c4008db1070d1976569800910ce2ad441b8e5105c21974046952a8cbb219c41b8e5105c219744058aef028e2be437187bd01221f2c42f835b01b9230e2bd8a3690bf4724795835d13ae28dc21482e70af64c023e5d05f085a10a41b981f68f7b219c41b8e5105c2196c32e880b15de051c57c86e30f7a1f2c51b857b10be2acc445c4cf1fcd217ea8c91a28f97174c2e485c7007a40e4853950b1842132c0398c988f7b0b8443393888f1b1bd45be83c7028e14bc433876d0f1a198ca5590a68f1b0b8c93d45fb956a232400485fb2721))) (q (ReplayFast.packedGroup 6 0x27c44b4891f071e0e1c0c2881d0e2230a42278875014e165226ac1ad18a21fac471892513e613541eb838f070e06143d58c28884b0a745778ab315a60f5c55a84cf1dce232214ec18b14c62df41e3801510e2006450d8ab30eda15cc51b868b0c2e1a046898425171248e414e44258d161a0455991ff0539107e8a6856d25310a763458aef15a60f5c4388a1b0e261b4c0f994070c8a339c051841f084a02e414e831b13ad1b4e438907b00da0b849a787db05a254aa340c8710e2228fc0f5907b280d185e00a8019143615cc51b868b0fca062c5318b7d078e21c42678aef156a31443b6817f03e219249938c290db215bc4fc85dd0c2e1c4451f91ff02d2028a30bcab504fa2acc56983d71192002411c86170146056435e838f0b9e248424187ae8c2f13848ff87670e2e26ec10b88a28a27173c28985c68a2b0d144e345138bba03bc4e3834506610a7657781591bba475c2e489210bba23fc72289c68317133c577801914362acc55a818b110e2e6c0a385130aea0a72289c3d7052d0a7647189f30fd624943b9877118a20a741c78387030a057c40088050f562b4a14ec4d5052f2014569418b90360f1c00a84cf15de006450d8ab3156a31443b686f5100a051c56983d70c2e1a044e381f3052e062c28a85130539135647189f309a90a762ba889117910a5e3b68291053a0a5c727838717d2247c3338f408d032bbc55983c7002a201456983d70eda206c0a386f5099e006450d8ab518a21a040c58291053a0a5c727838721c224844eb88ff00bd1a063b68015078e21c42818e0f18c60b2c72746178f32430a26ac7551791062e2ba818b0c5a05741c4892113020e3c3ad8616890b1bc401343898aea3d2c47186f10eb21d5c535942e84bf24844f98389070e057c0ae875504f620044228681113100661e3876d04be006438843e1919212346c68973098644dc4eb43d58dd21234a11409f90e22f9a00cc25f013e28f4559801518a21db423c88b914c60f842e885e9146e271c07c84d5072e44e48a68aef099e275c0058345121225cc9338bdd1b9a121456983d506de47642bd801911923cd439744d58bd2271c2e88a370b322acc17180f910e23a043ed87e31c5e1b14369842d08622d9c1f382d106862b4c577803d24ce0734487912901450f8612f8479002a21c43b683e109aa2b4c42a869b18fe3fbc01e485590e20b8416d910b00da1a640f886d889ab135442a426d90e21f5417190a7009a54ac167826c90ab20e423c887105c6429ca03952b05a23a5a26ac47909aa1dfe32a940689ab28fc0f588710db20b8c7a143e1802a097c04f876d07c211e432185a321061c4a1f0c87115661db41f08ad3201a11e445c8a6323b223248a689d722722bbc0058973147a13544e3877f0b8e28dc2bd8d808eff33f43dd917089ab21c446d82a90e250f8623c88b914c645344eb913915de002c4f88909156627bc333867d146e3e944eb8871156641fc788823506860d1417183e1138d097e04f8ab3002a1db45be8b9b100a194c6d7880b15a6051c57784cf07ae0f1c3938e0f077a271c2b689d7068a336451b85d120da168494d854f238e33f43dc91de813f00543b685e5013e2df432985a108e6383c1e3409f84c2005204ecabd143618842ba88c918a228dc5d88b7726da315c4c088e1008e40544b284b10b2211940c18d56802b027456984d5156a005404f825f0eda221c46486e9157a0dbc50d862106de15d415f87108de718842ba8ee889ab0f1c00a8887013a2b4c42e876d0995011e5d88a3d008e28da265cceb05c61bcc38842bf889e4db212fc015110e0274569876d0e2634443da87110e6a0afc2a1825e857f09643ee425f89963c7212dc80b14c5084662288e10ea220f20ffca1f138d04660f6825e813b0054443877f078e1db415f8a1b013e2ad40ff809d146e2ec42b988870eda32744eb8abd18a21c44227821114c618d43ff811926d9084638886d721161e643db8f1d09aa051c41e862117a504663a88dc4813b0f4450d8abd14d22acc1eb8aef10aa1c44389880b14c618d404e8d1f08da44e4151409d848e210c68a803d05c63274108825b04ba027425394730c0620d40f3810b075e00740a6409d8232179c1ca8f1d0cda0e5c04e87dc90ab2af439b8c030f3209e453186350bce15d43368c1290a70b8c42a8c3a83ff1db44438843193a275c50d8abd06c218d44298d1503fe00f48ba8ab290a72af46288a37176230ba0ffcabd0c6a0b8c443876d193a275c68a803d03fe1e643ee8cd11e3907fe3bb8c51107e437c4f98397073a0e9447f8aef14fe0fa44748835138e0d1444681ff1bd50d86171888714c61b5c84588670e2250f43db8147089e2844a39836090871ee412582d90e721f7450887108eff027c15f877f0bce0f1c5778015110e027c15f877f156a2324374800914362af40a38a630c6a130c4eb8b21272a0e744f385790aee380486f88a70cf219dc3f3c3d90f972214556895127091dfe55a88c914362af42ba866d1e1d14be33685e6857f00544438ab50eda0f1c2978a630eee1dd415f8aef0c9a298c55e871108f2232462884c3280e275c0bf800b108e27c45eb892f12f51a9e464939113e2002c26189d68c9b2bbc5318abd023a2a4c704808b05c6501c72189d701b6002c4f8864d146e39546878bb91565) (q (ReplayFast.packedGroup 6 0x2bba14fc6af176228dc42093a113e20e5c183839d19222f54577881f143605bc30f8c76851719b46fe8009126e345451b41e18a5a1db41a1836f042a21743dd8347280634d43f08c5114c60f441f58a3d0aae15a45778abd0c4a3a14801918f13ce09f413b827b03c205840af889d155a1144423402d97e20d0c5598ae321da0d2c3d782e3005a2c5c1b7880d10ba2fd4771819b0eda1e2467a878b280605fc1e883eb07e62bfc01e852d0f761f842ab828b082e2c2a145cb150c4a3a144f49003231e264c13d815f06fd066e42e82e3214e3a04145402d8f5e2fc4171802d053e1abc0cd847b0f321f7434d8b0f1e3a066c5f882e308f61e6439e447b833600b460d8ab3053e22e458a87af17e20b8c57190ed068611ec2e083d1107e27c40058df715fe2c3c1f383e9254e1cf675987dc88f72acc8768bf103ce07640cd802d18360a7c35788b910721ebc39e847b108700f4953884318122a4c2b8473d83360a7c3578bf105c61a6c58787b71a2a1f7460f873d0aae36aa34dc02d17c2306a2e0c6af15662c541718ae3084e1a6c39e85c11a2a11ea34dc3970d5e20f470089f12512002c57f8a93227117063578ab30cce1cf4336820d08f737dc587420d949600f408581d70b92173c0ba81690bae129c8d5806d08f640220cdc29f156622e458a87af005a306c8768bf10eda33d40f6820d13be31146fb8b0f11a6307c68a8a4b007a042c0cd883f1bfa0f443de869a83371ebc55988b9162a00b460d829f17e243b46fb8b0f11a6307c68a878117ea33d40f6817f0eda0b8c1a1819b084e0f441f385c091a72fc455990ed0f5e22e414f820d13be311467a81ed05c60d0c6e28cd503363832106c76d0d5e2c541068c048b831e8c3d08ae31c4a2bfca1c839d1f36400c8c789df27421d7c0dd88e1113a02cc4c3419b86862fc455990ed005a1ebc41c88b9053e1abc67a878b0f320f143c08bf50f362c3c3d187a103da05fc3b68b1515c60d2c1cb8413034a066c1d7882115fe27944ef89e919c631144c987ef1d5a233444d88bd11a6345439a908f020e00f40a885c103ad234e0168c1b15660a7c3578ae30696307c39e86b909723e3a1e2c2e3280623148ca83af24150a7e55988b9162a1ebc5f882e315c643b41a18b0b078a07cc43894a7013e0f4489c829f1c4a2bfc00589f1108220fc33387990db23ff485385dd0eda1e0497e943920062fd44f288bf8ebe238a45cc8390f5e2fc4171802d15662b8c87683431f621e243ad8e8111722c2c1e281f3103a529a45cc6af1e3922461d683af22c921862ee947690bf316c60c48558f661f7240ec87118c60f041d88bcb273e15b490582c3291e2fa23d7cc19005a306c62d8ab2828b169c0a285a08eef023404893a8853f0e5c30f8a8d00b62c54a5087da841f0f0414f41999b060662016cab321da1ddc0258ae317e20d0c171807304e6083c3d7881d19ea1c3c0f688550ce223149b387d3005a040a42acab321da1ddc3d7825315c60d0c5f8881d0f121db460289e519c633d40f68c17034a39a474585e101de2c4c60f873d0b7120761299393059e01cc02582e304e6083c58590a70fba219c2ab85670ad62c54a28810300da4d9c0f68427034a0ebc7348aff0bc21cf47e247af97e22acc87682cf0686012c1718c190f5e434a167c07305c60b3c68d87b702051ebe02593d10ace040c5878dbb1565090617180910ace090468d47ab83ce4a9a3bbcab30ecf43b45f884052586156c6a880728eb7219c171908b0f1e2f2c63188c48b87012c23681190b8514f62bd906f276a42fc29e8d951ae51d6664881a7103e2bea3abca3706962b42365c5d10d951d5643e895886ab187c84386468673186c51b425990ca20144058c1101220d5419c833b2a560d542b48259084a485436d86d5027236b23a9c24910ca414c1aa856d05860ce238bd09514e91bbe03580670cbd1b4e00a83c68d97326c51b469b82d2075a1cdc2e707351a06322864900d919d626e85512095135602689ed00d9006688f804d194654aa00ac76d002a006443886ca8033005426a80188c2f1c448f58bb88b2b07ac95344d5aa3221c41c94485a072471a212c5690aa61f621c7d17905c6029e81c952a8033029c00c85e6853b15a434686da84bf275c4388ab3068a0b8c4e38e8107ce54020c2c6ef09090066053801904b5019606690368033061451b80430032029c00a876d00ca210c68a803d078e062e43882e303d6339ca3540658086062c05380150eda0f1c43882e3223e339ca95913900ca09b40f88674830b010c0c58ad300322ad400a867d04be2b4c33e8a1b0c5615d4559876d193a275c172897f138e061430887571fa60f44a8083c6830b286c31587750eee15d43b6898112d23d2c47186f1004e061212fc019143618ac0218575156a2acc3b687510ea6327430889d7159226020c5c811014f006450d8ab3002a2ad43b68aef099e0f1c0c58b7d14c6029c1b791d90aea232437488e111f60b8c261869b13ae2d9c7229501138d029e55a818b14c61dd43bb84cf15de006450d8ab318a22b4c1eb80a70c560e244f9825f07422f244f78cb118521e8c3418898814f2b4c0c58a6316fa0f1c2678aef00322acc00a8ab50eda0a742128a3f09aa1bbc37887510eb20f5c0538bc8830b286c80e8594814f286c628876d13e6) (ReplayFast.packedGroup 6 0x2fc417181e1089e2dfc09a887103e6529c2f4869b05ae016c75a806c826b02841a181a517e20b8c0f08b7f089e09bc531802d13ae0b943b68abd026a0dbc4068625173641640dd85d7035106ee3e18a36835306ec1b7413586862fc40d280a1005a275c17181e116fe2af451e8c1908ba113c1378a6318a21db40908a39046e175c156813505163af45fa8b9b068a4b8c08c81a913e212cc7968eaf0d7218ec55443458bae1d0c25d88c91aee292c3de8e46851701a40f680e106fe16a44208b4b0c9d04d60508343034a2fc417181e116fe08dc2eb828b0fa61f1c51c8abd089e28f460c86670cda391c4648743026a120c40981a8826b175c2e689d50a36265c036813527a10ab60508343034a2fc417181e116fe08dc2eb8a39005a275c55e8a3d18321174227826f14c631443b6898f131a32444dc8c45207e207c75b8e851d5e016430f89510b52038475e8bf517361fe441e85ad0ec108de51c834317e20694050802d13ae0b8c0f08abd147a306422e826f14c6314451b8bb1046e26444c7898d19c6324462294ef207e3adc66a93b5108e0ca444e84890b7908de5d88a3714720d0c5f881a5014200b44eb82e505c6078455e8a3d1832115422e826f14c631443b6823703b207b43c986b91d7a12ec5fa8b9b005e4b8c471899d109e15fc34f8706846f2fc40d280a1183209bc4eb834305c6078451e8a63157a00b41728a3917620ab41a28a3708aa1174628876d024219c41e893a119aa1ff438683a3074a27cc14f80fd01f6213c4008ebd155221f45fa8dbd046e22621a2ca370eda0d0c25a84b31aee1ae40ec867107a2335414f89f11d7a2e6c08c42ad976228dc1458a3906862fc40d280a1005a275c17181e1157a28f460c845d04de298c628876d02420e5c211882127420dfc4f289df13d20ca41ee83df0f0a26746718c45132616f45fa84b51e5a2afc31d890c851728e41a18bf1034a028401682e303c22af41378a63147a1db41458397104227944ef89e919c631144c982ad146e2ec466a83d106524ecc2de81d91ea90ab61a18bf1034a028417181e116fe016c2278f2285170d0c5f881a50142275c17181e104de298c51e8c190eda10c421488c503b2079c1e88ebd17ea2e6c14582ad11922f5c3a1811913e10ab668a93a885172af451b8bb10bf6335495389f70fc2264c75c426f85c62f2c433828a8443011c46441e18096434c15582728377146c33085a0835306940d48a6301422e6c5fa89d718321db45f88343147204644d289f1150e232472f8d151496129c083803d0b920ea433380d7107a091c48241a9937e3c8a0d2c02d21da14544eb413b9c32266c6488963207e20849638eb70afa0164182893908c61c2a08cc99b19221832050c781014103460258e6917de12ac921849b08d1028609d802d01a20d1c10a8afd21da07843b68bf1068643c4171878919ea2bec0f681a902320284213840503320e5c0d28ae502a20f5c9d08a29020e397a050c0a1275104661a18bf1005a078406890ed068e085409d8afd21e21e2457d81a9182e33d40f6817f02061e2c5fa87a30f420d240dd803d035a233408c8c17005a0d1c5f882e321da0d0c2138405072e2bc42fc8635055a199c6fd4119820646643c58cf50f120b8c3cc83e703a238945728221294e17e439a94b90e6e237412e811884430f4457d8799042a1db41cb841310420f144f289df0bba247457683870ae622fa0ddc0d1005a0d1c10a813b15fa43c43cc908e835333d40f6878915f6040c3c582e3042a2bf43b6805701c22bc40d485d715da11444f88c9122c6208432783970b4e19c463b91eb02d2443a0d4ccf501c207b40a881a913aa19c438781d1010630ea09dc0d121da06ec60b813b04a6306a09dc1bb182e00b4068834721da2fc41a18cf502761704578413b842a2bf43c48afb19ea0384171876d07e637f432785a70b461c3c2388c3b04e6091c09d826e837700b4068834721da2fc41a181bb01a200b41a3821515fa0d0c5f890ed07a20f5c572819999ea07b41d7867082af178402588b911a6055c01e8199034a514a0ddc21515fa1db4171878915f620fc68289f10c6a32445788821072e529a068c1e10dea00b45f8834313ae0b941a289c70f5e28e4171878919ea1e2c3c08a6303da0dfc5fa817f138e31443b688d507ce2bbc005839d21d2463c80189f1274227940dd827704fa09ec41f8cb111fe226444e875f116623944718221141602cc06848d583da0b8c3b68427085e54041cb83af0f8e20849d08aef13be199c5d89003188a0ab413a883f007a420400448d3821622e62f08bee8f5f1e245f881e116ce0d0c171878b10ba500a156c1e7106a042c156934503ad1a6e16e82ad25b91706033926085170f0446241e18eda00b45f8834305c61e2467a878b0f0205fc5fa81e102de0a2c4eb8abd068a105c4e3428b97e20b8c016834321da0d1c20b8af082df28e45fa8bf105c60244016828b21da0d1c57d816f1a2a346c23dc3f3183505be5f881ed14720244047802d06862bb422889f11922207c41090dd0c3e0e5c60b8c77084e102c8b1816e88a3335468783d115ca44e421343f39bee2bd2145c34313ae298c1728345138e07b4145837f053e1a7468a88c900122f5c3748d0513e24acc30f800b09c2028c0b78aee86ff0f441eb84272272)))) (q (q (ReplayFast.packedGroup 6 0x47a106d2a70e69077e0568397034a2fc41a184cc8303047c05081a5020a2fc2068c1f30be6034201bc11f014206945f881051836217c08f8bf1005a06940908347042a2bf409a8afb006e305c056839706860b8ca5380a1020a306c0c08af10c6a055c1cf82ed07ae2834421883514ca07343888f1d23fe1f741c58e310f322fd42538bc91a0a1dd46a289f30712028a0c0caf10c6a0f5c5768b130fde4e2c05a84b5194d055e3db873c820b040c0478240806f00b41a3821506f604d408f80ad072e02840d28bf1068600dc0828c18806f0b8ca538a93023a382438894071c8607b407084272416210c0e880370b32054209ac02d068e2fc40d280ad072e0d0c0ab403590d24b7401a8836823f00b41a38af5015a0e5c05081a517e20d0c17187ef0e8a1d0460d8c1900960b3c9c98d1b28a61f740f68d78820b083409a40ad8fde02b43cc811f005a0d1c05081a517e206047048e4301ae041457a811d1f5e456c388847905c61f747828734830300b41a380a1034a2fc460c87470e820b8c3ee8c1b15ea159c08140ad823e00b41a380a1034a2fc41a187ef015a060460c87470ece306a0c0c5e903e63824721818101ae2bec0ef85a2841b012c2f6849f020502b6016834715e2085457e80ad13e22f2441e852f15c902b6016834715e2083457d87ef023e283410a8afd034a324448f88211046205c31d85e7102638945728bf500860f5c5e48e5d14fe30a4129838713e623b44678c1b04f609f448580ad0e8a08fc83f420d805a0d1c10a8afd041a27c44fb8993123e00b41a38a0d042a2bf40a3880710162fd47128ae51e4e0f5c72e838702be058413b827d14d61564220420d9792202c57241df842a2bf488582dd0c3e442c6a990df15ca0f441d6842683530b3c85341818ca617a42d084791c1d047e60b802d068e085457e80a1034a04845f8834305c6047ca538af102ae2bec31a882313be27a462289931eae060457281a9084e20d40ec86bb0aae1f7416792a708f506a60168347042a2bf45f882e3014206941e883e707d2437c120879918361f746fb85430e6a2bd20c0c82313be311475789e9132624741eb82ed1aa639741c38799056e1f7444c855711b21aec0c081de82af0b8ca538af1042a2bf4433930b0862187c0ec880b028e3c5c572411f805a0d1c5f8811f15f6318c5f8886705c602840d2875b19d2147c60d8c5b0e22306208fcc17005a0d1c0d48af1042a2bf45f882e3014206941a186351046277c4f48c451326091c514811f1836349c1678d1b214e02442118156823f00b41a3821515fa206c05081a517e212c462d8df718322bd408f8423082634541064247907a35d4359420d8cce19b4106411f85c6047c85383d1264a4a9a0d4cc17005a0d1c10a8afd014206945f8840510e207cc1e8881d15f6047c4da88230c3e0a741f391ab0fde00b41a38bf10ece306c43880a10e8a1d1c8538af518324a9c388940702d21a448ff80a2823f32144ef40a1823e2fc40d280a118320d0c17181e1026b316c60d411f97e20694137834301420b8c0f08c190eda00b44eb82e5147a298c09a811f157a06a4182836f101a18945fa8b9b07be286c74281bb13ca267412343df81420694182880d1736047c55e8bf104de298c1b78625026a00b44eb82e519fd0c1608f8abd026a2fc40d2826f14c602844eb8c190eda0c141848c16860b2fc40d2826f023e28e455e8a6313ae0d0c171876d005a0c143c28ebd03da0dfc1a293a1073a0f1640a8aee868b19b4409430597e20694137811f147206a455e813514c60d0c05082e303c228f44eb8c5118321db4090802d17ea2e6c14f8247133226845ef899d188a264c4f38957207e4b1c75b883f07ba0f7c486424793fe1c2c3a18217119209ac72f82470496129c8b680d707510a7e55e8a3d05ca31441a18a3717620c120d4c11f157a04d45f881a504de298c1a180a105c6078451e802d13ae0b946288c190eda06a442e8a390612286c2eb8a3717620a7c5fa8b9b060b00bc471899d128a15f42bf870b042e0c1410d8273274221e402283dd07be3e5444e429f946e1db41a187851d7a07b41bf829f16963352184c63521ba27944ce89690b1e165c3f283090e1506a608f8abd17e206941378a6313ae0b8c01681a9101a3af451c88c5075e0ab657794b5102506a65f881a504de0d0c05082e303524ecca01814b046f01ac86941a981422e6c5fa811f157a04d45f881a504de298c4eb8c5118321db401683d10352286c2eb8a37176208dc312836f147200bc9d0899d060a1c2a11bca37023e2af45f881a504de298c01689d705ca1db440f81bb13be0dbc6228cd5147106a631a911713ca26744b4870b0612165a08fc13517e206941378a63005a275c172834301420b8c60c887103e65404a53869b00b606a460b811f0a4608dc75e83cf17360f9c9b6828b8c560a7211bc1a506862fc40508c19005a275c172813505c6078413794a710e21a6c0d48c17023e177451b805b03e6298c51e9059075e1da4577800b128608dc36d855721a63bc402288c91d12130211bc6c50fc1047e17194a700b621c434d950103e6078451e826f0eda405c87f86df00da1e5c89c81d50ad20994406840b010609ac891811f0eee1a2c46485750dc21d0c64f41a983e617a416b85c100d904d61a181a50142) (q (ReplayFast.packedGroup 6 0x4ecc29081d5039a028a017c13506de28e45fa8037003e1e6451e805d003a066c5d88abd146e275c628802d0e3600ba00fc037147a017400e819b17622af409a836f147228dc4eb8c5101420694090802d17e203ec5fa801f11920024017c48d01fa00bc531880b006903f667189a7031216f200fc015157a28dc17189d705ca1b5c3ee8a630aae386450d80fd110e007c32640fd946e0b9455e8c51005e238c2bf8bb1147a338c7eb899d053e117407e85bd091212d43838119043627c443e8eaf158103f619480fd19aa4e844fb83a3074a264c1fe40fb826a204a02ec037003a066c5d8813506de28e401689d705ca02840d28bf100ba1f9408288c91e1e204c55a405d82de02840cd813506de2fc401b8a3d0fca00745d88abd147228dc4eb8c51034a00b43cc883d13e627c46718c911aca16e47eb88c901f61eb45fa805d0de2488c2338eb7157105be0d8803703362af409a836f17e20b8c05090a70fba219c40987131e3a353400a822d02de01b20d8c135006e204c5cd40b5816a284a0cdc13506de007401b8a37014206945f8834303e6447c2669501072e2074531819b0c3e1a0432182a9182e06c4653896913ca209c0efc8130da506c6227871916fd066e5f880a121d600dc5f88343034a13340f9813506de540440e8a6313ae058489c8aef001627c490583d110e2028488f8a390f320b44422803d0cce073436c8ffd0146148c27091ff03362b74388888683371e6401b8bf10686069426681f3026a0dbca80881d14c6275c0b0913915de002c4d280a1223e28f400e8a37005a0b9447189bb033623243d68bf5002a1d820cdc48d28460626195873082c321c432291ab053a0f9a09acbf105c600dc05081a5068604d45318867035205840f984cd2a02318c457881c82c300dc00e8bf1034a028409a805d005a275c1728221006e00745d88bf1034a028409a8a6300ba28dc2bd802d13ae0b9436b82790f321ed45778fe7147101765318867100e0b8c5cd90a70e221d6c74082cf00ba479209ac01d17e200b401b89d701420694090811f147204d4577819b03622af43128a370cfa15ec628816119c610340c489f113ee32444b08c3122c6264c75b8d5d15221de47a641b1834a2fc41a184cd072254020cdc037026a2bbc5f881a5014200b44eb82e5003a047c51c8a370af60b8c090834311c60584a80841707cd05864f98a370cfa2af43128eaf04cd04d601b801d146e2fc40d280a1005a275c08f8a390cfa082a08fc2e300f500765f882e30142069400e807b90ba3b8c0cd401d83622fc4171802d006e02840d28343147204d44038a6304b623240ef84cd2a020e5c00e8c19023e476c2b685692272204c51e87430dc2275c577800b134a30d448483d10b560b94628812102c2095c4908923124a2674471895f13d636d42ba8a1b059201ec3d38180859316042d5812106d60e1c0d68683007a0b243b584e11fc6185430f8f22870f1cbc44d907f117a04021b5c15f02ba182444e88270ef6211a12bc9d715de002c4d28c351212314459592a902be09d40c0876b0f4e05ec44d8433117a1cbc080907e82c3160c0b08a1c823f1774a8084cd05c61ecc3d88d0d0d2e0fa41d485cd2356420c12b826a803b1774a80887103e6096c17190a7023e260c20b87b31a1a471c1d485cd04ca007425641df806e04d451c81df00590d8600583c484770f743d3823b1dad0d1e9638bc11b690c161f4883483bf2af44038a6303be275a12dc2e305da052e70a85191e0a0e2a09aca39036200dc05081a517e20d0c00a825b05da2af4182827914c6052c1a38799254e1ee46fe810b07d21ef409a434786862fc40d280a10362096c182814b05da09e401b8a63157a005451c82e30fba155c11b83e7084e0e5c41089e9132635dc2f3423789521cd20a5c2ed04f20b8c0f392a70fba052c2a286630bcd052e95387dd0e6a391c2548f050296210c11b430586862fc40d280a104b60bb401b8015147206c40168aef068e429c3d58304868f0f5c55e82e313ae219c531823f073a463ca5a93a10f32056433387dd2a0a1cd405185211e090c160168a39006e2bbc1eb834317e20694050825b05da2af45fa81b105c6275c17290a70fc64e249d984310f324a9c2a0851f235614840ea81cd1e46206c0518c1706c219b42ba878c85db0b8ca8090eb082e4a9c6868c8084b728e401b81b1005a275c004825b15de08fc01a42b7914e24743b08763172214dc13d8688806b00dc05081a517e2298c15b81f3006a0b7640e9500856f2fc401b8a6310ce2bbc17180a1034a0d0c15b84310852079c12f42b7806e2af45f88a6317ea232451c8009002a00b46288397028e0f5c374866d236627c448f89b90d8e39740af85e284bf219c208920b081620dc6c982c284b700dc12d8a39006e00245f8801501420ab412f8abc855b37f42f341b197e200dc4eb80a1034a00b41a181b1020a0b3c8538abd10ba219c51c8a6303be00540048dfd047e09062f38aee847f002c85641df902a0ab20ebc5e9234e16820c0ce7b0e561ca411d8a9482eb295c805887c82af17748e3886117c504d60ba81d6823f382472180d706d500de0ef8181005a0d1c01b8ae5026a047c0568397042a02840d28bf106860b8c0ab83e7106a4a9c01e8843049642044e78c3a82af02845f882e302ae) (ReplayFast.packedGroup 6 0x438a2f0c0bf188d00062b98c451d5e00022e6cb25163a35bc58d45c196462c9458e8bdb163516b692e91fa8aa715fc43c4485890a01d2273c67d148e28cc42240d186e60342248c1f327361522231caeb0ae62bb21dbc5751d810ca69be8762864b10cc55642d990f222ec44e810113a1099e11c8283115506fe335826681ff18842c785910cd2348c5118e1f1bda10d470e80fe80eb20144038075078d06be31990c880eb06bc0df87f300ea02020d7c3c7035e2d12118c48f141e21f413d879f129e361a0d7c1bf04620b640a38a1916662ce459f8b3b155e0cac2ba8dbb0fde316c3718b3d0fe60d0c040832518ea27cc4f889f7180e25a447189611372264c2c784ab26ee405430886b30d6a1bf41db84e70abe06bc58c895510ee178a192c7f307a245bc58093cb06520c946938363166911165c78e7517190b660df948b028d0a9611a93030b9d06fe0df83c681fb15d4374874301fa117c6ac870505ea18b4784899884b3266c626896325d21c2a0dfc807037d07d6175802b25d21c220dfcb45037e202c4328789101207d459e909901921fd43a28b3103860b7c16c856f1712393c3e288370aa64b6415241f590161e241188ddf0e22426410b8225089e051c0648b33167e2c64573857505ce07d459a8a2b15964d240658ff883eb2b9c388844f042e19f40fa89731d4e120c5dc41f58aea313447e89611de6164c7148629073206120dfc80908c6051c4058b3b167a2c643a081bf01921fd20dfcb3d167e1e6c1188b330aea2cec50c8ddb10ca06fc59a8c6b068609642b785d901ce0d5c0fa85ad0889096659e8b3b18d60d0c3a08b3f04622ccc6ed8b3108be33b46cf882f1062269412c86590ea64c720dfc7410f3619f40df8491091e31ac1a1832d01de291c1b18ce305e60bd44f98efe8b6f4fac2a445ad8dbe459c41682c286af516c1ab831e8b3315d4316914e8ac72d945b08b6316b62d1c3a08c9a88c720242b189dd0b322cec06484628ac7051c40582310b322ccc59f8b3b15ce2c640648b350aea1b8c173867d0126501408d80cb0906158c5984599a92a202200bccd7049a1e641a080ef002d158e2ad8aca8ab343dc579454596ca1b8c5b0452f96061d1c5864515924e0c62270c68b0b8d132e25093c5243112ee4cd8c4d12c64ba45ff44b38d2200f2255c5751e7912a60e0868889132f2c3298ff50b42067c83986df088e1f2439a421985d2086223dc2e714ae29ac47a90c1109d11c603f8ef888d32e2c3a38b4c84630f1c118840181921fca19ecaf715d22bb457a857b0cfa2a7a158c06705610cee2b4918683f300743f9414d86760cf420081f904ba0532231c11b16611146a368b9e8883122433d8ea4884f41bc41e866d16dd08c61e382310fe5103635984058cd219b45bd43fd8e8e2d621f9cc75144e2dba1efcb9f072336ec5d3438f909201b21c5cdaf179603949424231868608c41e3944300a20e2623a8b3a870f18044248383848a16da1bcc4f5010d021611a80850e8638420b9c173017908c62ed86ad04620caa1b5c7ed16190cae1e382cb976a2cea164c009212e2322154c1f30bd20b5a14fc1c11ed9099e337889c84af3a3456d4221811e35aa0ebc7e90706184a0d8c74f0da631443b08f030ec5069650d85750e9e1b4c62888df11c63f4c453898107b61d8c2f1862d0795066e559888b15dd062650d816f9ab228f208cc7e305c20f1a07ec7431d8900de43288c90e9e1b4c04c8a3d006e187c32386531c9e4e7c50d87910aea3564443880b059500de43292fb01fa04645e5878f078207c41cd89d71016133c6db888906a60b6c9938a81238e00da08cd0e1133e275c1738aee81fb03f43c4809f1c1d03f608c80fd0cba286a07eca3d110e1d0c07e879b0e9e1b4c37481470d964eac2d08a37089e32e424185c7090a41b208cca3d110e1d0c3cd874f0da61ba49b48c9f146e113c95f8b7e81fb219437488570e4e286c0f988650f1e15b432b901717d24384a4b899f0bba199c4eb8a3d15de478451b40ad815a046407e8145a2f2232207ec147015a196c08c835d00a6202c577886700d22f2c41b83bd13ae0b9c39d80fd100e2ad43748046823302b432d886700d22f2c41b83bd003a201c4058aef13ae0e5c0a380051736046479185a7146e02fc2bd82cc823301a45e5851f211502b632d886700d22f2c41b83bd072e1cec07e8119015a0dcc17184cb026a422c138851f028904d69fd87f0823301a45e58805100e219c1c740539e563c6c0298dd681fb196c43481f303ad03ee3698ab515a623240048e750dd2475454389950ec21a3c33c82b3087a158a050c043157a221c55a928b21b901763158d5f103100de0369151063617fc1bc402fa276021a016c62b1cd5007e23782e3214e21c43ee94b90ad614845aa401d806e00740cd8bb1157a04d41b78a3917e20b8c4eb80a1034a00b41a1801f009604141678d1b03521f7443385570ad6298c0178813001100be41e823f13ee2bbc4c991390d720764a29401f80ba00dc00e819b176204d41b78a39146e00b451e801f0f3200bc3d688c9107a123407e89f2805f007c3cc805d006e00740cd8bb1026a0dbc51c8bf105c6275c05081a5005a2fd400a802f11924a9c41e89f1192226e43b084e1006a219c531823f10422bbc1cb8304806b079c17187e32712))) (q (ReplayFast.packedGroup 6 0x1e3c06e413380ea201c00488c9006e001451b81470cfa15ec4058aef05c6219c7e9804719d205da030c3d700c102b651b89c701f20b9450d80cb0ae6258c3f590bd065225cc447829f07ae3cd471e830d052a09fa01ac67d06c5001603a886705c6201405680350f12201c84580fd0136117c002839a813701d4433878901350016056803501fa1e2403a908b10ce0b8c74090a7000a4a9c7d78f1d041e09e207ecbd100e902b6402807510ce0ef41b3897718d2202c20a81c717960c6c41b83190456393ca42814300820d5c12f4035900a00d407e8297026602b409a413380ea0b8c433826f0bae0dcc22f8133063e01d42eb813306be051c405880510ce482c331825f0b8e10c467e88311e4504ce03a8867085210bc63188311e463e1428f81330fbe407c69540ad815a01d414b8867006a0b8c0cf82b10535067e0fc80ad80ea0a5c405886701fa2014171819f04de175c1b980ad08be318c218802303ce0c7c12f419f80ea219c14b8807006a002446480fd100a0b8c187819f05630ac4a8c8e9d2311067e03a880501fa0a5c4338807006a2324004830f06b62be400a88871bb60b8c51e8743065a04541e080dd0862008ca5d87911796067c19b862726ea09aa1e0c075078220c40fb9013085e169c1e8844f19e62112187c9c713ae202c57782e715f22ad400e8ab308a646cc6f080f4852f01d4433829704de117c187803505350c3e01a8807052e01d4433826f08be03f400a8ab5157a0c3c464445f8a8e06a2187ca1b110e28f45bf874313fe268462f8bdb028d0a5e01a8805052e04d65698afd173e2b8409a8ba6852f0a5c0a3405f85ca032c62688fd00be0c3c71e82990e0227e498c8800873701d4171886719d2318c853952b106e52ac16893f4852f0a5c403807505c6219c6748c63096200d41cd8d1d006a376c07e807505c6219c2ba845f06b6202c218802303b20f44242866d0c42382c63a448597162bc49798ad517ca0d2c049445f8aea376c00e84bd0ab2117c5c58ad724fe1bca22fc741171a2c3c0978ad8873700d44038ddb01fa275c50d8abd138e0e6c3794297852e051a1f7cddb18a2221c4eb8a3d14362dfc00a8ab5138e2324004874313fe145c0658ea3133226842bc85770916268c5f58c5f14aa1d8c3b08f4f040e14242854297900e00d403a829705374fec3f742979bb6221c4eb8a3d143600544e388c90e8634c2110caf31b762bd207ec03500ea219c04c829701fa194c2e8886325f6168411084851a9234e2110d06d044233f214bc07503e609bc1b985dd151a405c70740fd80ea026401a880501fa0fbc14b4135869631aa07ec1470a82121401a8807006e03f45b08b630bda31aa07ec07510ce0b8c1ad8355006e026435784ab207203f401e87d70ad221ac5ae861d0db503f603a835b101615d404c803727f6376c02682e30f3204d42f18c1d05ce0bd41798af3141a2ba457a845f01fa1dc43b984c9134a266c626829b0c5a163a264c575150e2954243823510ea09a440082170c5a389a09ac075013204d401b425784ae2bda255c57527f6376c4b188e1128626944cc89650fea30cc2f184ab172e2b5c5798cc1169d12ae2558ae915ea2ffc7418a54895712ac55f85990696211c566922d0991178e2fd8af68a8300d403a8099100e00dc9fd84bd803a1fd201bc075006e2ad21f7cafd16b22b846608ba686ab07ac1f7842e806b01d41718867100a0d5401a85c5149634544fe803d0f3206b425e8c8b03aa4c9225ec07522f2191c0fc845289131b9c5cf4453803a051c405807518a2275c5698015156a2e6c55989c715f22bbc1eb884513e627c447f89b91af6178a01ac35500ea0b8c43380351a4e12846748c6304f24a9c3f093c525b509e669b8f43174504be06582e512a61fac7748c5f1196223c31986370b26223410e8a4f004a03c40974035806a01d4171865b03f104f662d8ae8814b15d4172813d014a024a01ac07505c6196c00e83550c8e2014433888713ae2b4c50d8b7f002a2e6c55982e508a609bc3ad82790dae150457792a707ae195c2ba803488a701d4171865b15660b9455e8a1b138e1bcc0a3435580ea219c04c83550ca61744244888086ab01d417180990cb6007432c835516c2046c5a3435580ea026425e865905c6196c00e8647100a19745188b9f161a2e6456b927f15e62d3c4058b25028e0f5c03a80990aea114ca2b835488a71fac828888f0c990d5603a80990cc2032c2ba859308a61bc45258d150fea00f40f583548cbb196425e807505c6026432d86470cba051a25ec07504de0dcc176439987ce10b21aac0cb0aea01d404c83d70cc2164c2cc835508b612f45f48907077e03c439b8875046a20046e1839904ee4922330c96512de2f344478dc30c9b223411a864c8cbb00742ba865d0cc22ba40528b0305ca024a330c01d023519767b486e316a61d1c12b465980ea0b8c04c865b0c8e221c50d8b7f1736196232dc35b036601346a7465980ea20145698647002a275c04c801d15660b944058aef07ae197432bc8df20a22f7c11a870b0c9b085c429464780ea219c3d68783214d18a60958dc28a2b01d41b383bd01d21454870460d9d1a2b62304c6f1150914ce7ab86b30d6a14cc02a88cc831b063446645fb86962b6a2f6cacf06962baa158c07506b6174c4e98da70562) (q (ReplayFast.packedGroup 6 0x114005890912860cbc260823509063dda087c61f0515040e06980dd0f5a43bc1e340fd8ae6454c2cd936c81a7037450d8a370ae62b4c4eb888700c21b4c5cd80d3003a040c5bf825913e203f2081c34302a9034e00180dd17361b4c50d8a370ae62b4c4eb888714c601840698b7f04b227c407e8ab305ca4db41e3862b10e207cc17183732a021f540b0837f2272195c57740fd849a089466b8df12301034e2f9804b093e040c1e340ad90b61ed440685f30ade3b243f087d90d320a9c6a386d4814b1eb43df8e0302ad024e34585c880c3000c056836f042a2034408806114c6286c4e386d315de18ac065839d1516209a030c0ad0f6a01845b085ed16661fd48778747168d01861b785750f6a204440682150126098c00e8e2500c22b5c56d8ac715961b8c87780a480c315d450f8b2516521b8c030409380062e749f38adf165a0d2c06582e7012502b600180d314c6275c50d89c7019602b43d69463003a0f1c43890a70eda20545c140ad8006034c4e38a1b0da6043c55989d7015a298c5cd82e50236032c00e80fc823712842ec856f09c231042ba862b057d043e0698075078d03f602e85e71705034e06981f881db1a2c5e340d3815a034c4ee93f1187e316c56640d3815a277409e8af2815b000c069801d01ba298c4eb8a1b138e2b4c51b8ab3078e21c405687ad05c6429c87787e11d7a2dfc2b481f101d2252457740e9875e0e62056c2e5143628dc2b989c7110e1b4c55a8b9b015a258c85e883b217103760fc80d380ea029e20083c6813718fc015409980062d0a03ac87105c60d6c1aa822480c3032c049403787ce00f40f5842a8047008c55a403396ea2c4433980008047232400486e9034900162c0858310f2227c50081bf0bd5000e00280fd004601d400287892116390c433880705c63a048538147013600dc67480e918c613ec40288370736000c27f80ed254e53740ce8d370179008e03a80050f12422c43382e31d020d6ca8c84291a9a318a002c061000a008c03a80992232013406e4023800a01d403080990046201400e848915a5001603a80610132008c002835b014e20144038ba71bb62b4c5bd8b9f16b21d040a3857b006604d40a28b6a806700145bd857b014e2e9c2468ad3175a04cc191810f15fa27343fa93ab00660f544d2834b0f3a001e33f800680c3008c0028061006e034c4028b7a806f201401b40d3900a034a074c07510ce09bc0d440d3800a034c030801d0046051c403857b00ea219c5cf8b95162e2eb457e840505ca1b8c4a9895d26661fd413781a907f9034e0118061028e201c2bd800500ea2b4c5d88b9b10161754137811e80c3008c002880516f6008c002807505c620145698b9f014e2e9c3a08147172a101443388071bb600cc1de8db712ee1054a8c8bcb1d0100ce09980a715a601d41718867021e2bf41b180ef0fea280c1a58ae104de54aa011c80b0046034c03a8099107203a402680dd003a0014019806116e2046c5a440dd80ea219c1de8c6912ee105409b81eb17960b0c82f4061828e19f42bd880700ea034c04c80051072008c074803305c6219c712814300c238b406e8483046a1ce47a88799077e07ac7e9908b07a215b4631842c80c3389400e806123da2c92030c1770dc62c340308ad682ef2c440308ada81bb389400e857b006a258c06e92128287376c9b187f681d301d443380e881bb24246e1852f0fe9034e41c8023006e00743f98032806f01d443383bd06ce31a44bb84151016071c5e5825f00ea0b8c4338ce90352318c06e4023806601d4171800506b6034c0998807014e376c01186af01324fec0a383b70ac600dc5cb8b73164e2d4433e8145067a050c173886d0955051603a83bd19d9050e2b183b70d5e376c171833d05ce12ac2638fd28047029c40380d300ea0d6c019883905c6219c0028147006e2e5c5c68b6316e6470c3108c5b151e2d4459b8ce901de318c50180232a560f441378c750bfa2f4a053d17900e900de0a3871b100e04cc03a835b006620e41718867000a00dc1de8db7261e2f2c05340378e3600da099c07506b60ec41f2802281a701d41ad803305c60014403814722f2034c04c86530e4e4fec97d8135067a04cc306413580ea0ef41c5413387064fec19e823304d608d4099879b04ad04ce74789ab135225744fa87f509ce1d5a069c075100e45e46ed814706b6202c0198005026a00dc57a8b73164e470c2bd8f0d10da321a01bcd331bb620e401b8dbb26a500de33e857b1b762bcc7868b24806720e403a8867000a28dc40388871736034c50d857302662acc01b88c90066026428a8b7f13ae0b944a98c5f194a271c074c1f305ba1f52019c03711922acc0028a37143615cc03a8c5110ce2af45d881430f32429c13780e9138e275c6cd8032828700145d88a37143615cc0a14037800a28dc50d8573100e2ad438d879b006e2ec40a1c80b033504ce0698a1b00ea201c5cd8887028a01d41ad8005146e15cc4038ab5002a0b8c433871b0f363b4c01b8a3d176233a4631802308620f441f295191fa62bbc74082e7179610544eb40d380ea201c5cd8005146e219c405814715de15ec33e81431566133c1eb8133119232b400e819b218a034a099c71b0265050e03a880b15de201c5cd835b22f200dc09a89d705ce04ca09ac07505c6219c1de91c90116) (ReplayFast.packedGroup 6 0x15dc47f89af1c7a21d2082c00314c62af431a8bb117b228da050c06f0262041203dc00314c62af431a88870da62ad45cd80a1104a37fc2bc8a4e80e300943f98081003a01ec14d803980e200e402641538006316c5ab407b804a1fcc040801d00f62d840378e7080f7000c3f9801d004a02040a98b9d23762e2c579819f06960b8c0378ad7172e151c098817700f62e7a0bbcb71171628c48de87ef0ffe20f4390871d22a5054e01287f3010200741a1815306960b8c037817710ba0fc4a768da7224633240d9cdbb15b105de01287f301020074037816107221fcc0128081003a054c037834b02ee151c0d2d3f315b105de3f9802502a6020400e834b00de05dc0cf8dbb0c6a0b8c56c8b73238604c42b986f9131e27c4123419f8c6a0bf417c8cc5262905de6dd8b8c82c3000c6dd8ba482a7088410a8afd02a62eec00e415380062bc457d8635141a020400e8a2915da143c6718f6501de45ea06ec87101b904d617382e515de28145594101861a337c413409b85c643bc438835b06aa09ac124889718410186098911e808b21c41f2911f21de0b8c1ad8d4b189e0d543be8c20804b0184443804511921b8450d89d7004a28f45bf87430136047c5698101003a527c2b98575146e1a2c8c683c710260fba08fc00314c60dbc40685750c561b4c6ac4101800623243a186e114c631443578ad3023e15e42bb8101026a086c43e8153043a055431e884e82a70e9431f9076826b31245ff410180061abc6288a6315a6047c2ba8573146e1a2c2bb85790e86032c2c589c70a463ca45598abb004f032c066877b0ef2211c01388bb0b1a08e44848ab7065e06f4080411f8e861b8425d937100ca238464f90011286269431e89990ef6031461a8bff0436047a04dc7430dc2286c052809b00aa2b4a052c7e905f60bf462e409b8e861b8450d87e90976269461a894305ca2acc04d8bf918ba1db43698217014a0f1a04dc00305d60ba43f487430dc2286c5318c510d5e033418183011c4e411431e89e5207e047a012c061110e011450d89d7004a000c02a8a6306de18ac2ba856f11921b8404d80cb138e17cc02582bf09bd026e001805506de15d49918a6280ab0b9c12a4025808a01844648a1b13ae221c0128343003a015404d85730aea28dc2ec80e709c2024c24c849d022600f412783ed078d026e00e83431436275c04d80030dc2238447d8a63026a40043808311078e0e5c1ce887105c610a409ec3e515dd04d605f80cb138e17cc025855b0b6e054c2418a3701de508a04dc6e111c226644b189a5078e0d0c370911f21de0b8c3b687990e0e3a0c86d40558006286c53187e905ce0ba417582fb05fa0be402a877b1b7e090202ac00311921b8453180550eda447c1e3405580aa2794413863f0056370202ac99d12d21c2c04d8590804b000c0228061110e23243708a1b13ae298c02a80250ef60e8c10e830b120223ec47f8bdf11c227943858589104d009602a8061008a0094443413185c60dcc0f0402591922b4c3708a1b13ae00940988575078e000c3458a6310e2447c87792c325821db43cc89c70c3e1a04065881f1a0a1e1c4ba89e513ce2ad447f88a70d822fb43478e3d038214dc13f41318006286c53183c710e2447c3b6802d1bfe1a2c30f92c0804b000c531814515a612c446486e118a228dc5bb85731ed627cc4b188e1118e25cc4d28965217e01244238025113a0f1c3d393b5107e199c15c92c30e62271c2d98f8080ab000c03080451192221c50d856f0dc2275c53180550ef60e8c10e903f13ca267447f870b0626113c06589c70be639fa02ac06113ae01140018c5114c6221c50d813105d21fa402a8d7d0c7e033409a813c8263221c46486e114360f1c00182e905d600ac1728ab305ce2bbc3f484b110e2447c17183e506b61db4a789403085e09644e3850303b2231c0658025026105562bc89f9005620042cb8c592589051e31e906a828b0e9431f80cd1ef104d61d2863f026a16420a1c3a3043a1f3a09eccdd14dd01961d2863f00c904d64b78969111e27941898703104d02b60018a370ae62b4c46486e114c631447b5813312e626944f890bf105622640568b7711c227944cc903f1afa4b1440040ad98a20b9417480ac8267266c6268c910b1a258c81f8d7d03e9047e02c880112b621d42b08455090e12fa081c1030bd902b61758a0f15550186022829b023e17640228061015a15bc5cb93f30096156c26f84991a8601e459d411f808a0184056856f172e4fcc2f9804b0cea43bc59d40ad808a02b414d411b90e2124206ec1f3234a1522056c045015a037408d8741023d046e08d80ac823f17cc2b7804b0ab6137c24c8d4300f22cf208dc1030fe1037605681030be615bc02287f10e820372081c0c92586156c0398d512a010376025867521de2cf2056c061008a02b2069c5d90ade4b0436f86cd238d02b63f787412451029643882e306b60d5413587b304920dd48ed406184420116001806101ba298c4eb8a1b008a0dbc4068811015a18ac2ba86d315de2dfc1ce8e05104d011606e8a1b13ae01840228d2716fe06cc55982e5000617745318e5f014a041c5cd80930c5633fa022c0dd15a601840698103147a2dfca31801d15660f1c00189d705ca1eb4531887103e60b8c1b995010faa480420b837f0fc20f9c138855715de))))) (q (q (q (ReplayFast.packedGroup 6 0x2de215fc0030cc90af600183ce8573000c1e642b580061e5a158c00317390a9e0018b2c8523000c5698abd13ae298c38d82910da62ad40048dfd052e090214cce751c2227c48249276852f1b84005839d047e26944f887cf132a29544158ead043608f2148cad3157a161c3a78815030509663368c45108224c43bc877b0c4a016413c8951113a3abc0dc825906ed0a2e42089d90d6e22720c1c0030dc2275c5318c5115de0b9c005839d134a27c44ca882b1d5a226c03f889d116e23e4145829110422e0c3e789e513be403c471891d246a060c9864291873a0b9c3bd82791d6e18ec4ef8f7919de24740c192ea8517000c53189d715de0e74628827104f220845c187cf13ca030410e899d08ad09e63bd88d084e30e74173863b018e3de2137d11f227a06fa133c3950d7a172212fc043192226e474a8c3d24461d84317884f09d2181c10c896283f3190c43885d103f104b62e982e30259096e17286e1109e216452b88f90436099a080c5a10b4a187c05f810084b3160431284ed0c29095e312837684870d6c1f28f450932274a096c54706e601cc096804b1a36090c70b424f891e0862119c77b10420a64383420f9922224c3a086e1132a140454e8929197d07e634581c11ffa424c19d86d483eb21c40fa414b8ba240e40a541f58faa0aa489c41e1804a034c171835b038e09ac4148217139e4f7c5fe41c78ba2171c8e386cd273507062e884e081a721c4069913d223d06fe2f290ef246e1eca015c8710f661f643ed8569005506f63339092835315ec2be857f0c8621e4849897b19ed05de3da81cb05c61f84525837482ab08d4429403581f200d20a5d1c70b8d051611a80b1156d047e2e8811e826b086c13f413384361bdc17f8a7b12c504c636a8ffd0db2129c2b681f108fa404c2d4412f8dc621c41718bed0eca1e6413a8e9f210244e4460411fa8ee1eb470a87bf1c0645b48e381110b9104163b6814b008503ee6678c450af619f48378ca9217e4ed423840f58eda010c3d690ea81d317942b7947b295a132c6128111254d0296375859521dd01ee2b4807183e203a2037c8130085017e74285e680570b6c01e402787460874823402580e20f1c0018027003a0c8c0388a631436009455e863513ae3144015883906de203440885750da62ad45cd8aef073a209c4f289df12d224744988d71138e29445d883ff0796296430985392552057c15e83e28057000c013801d064601c45318a1b004a2af431a89d7110e3144569805f11921b840158a3d16fe2b0c3a180a5293e01bc3bd87790af215dc03d89c7069e281448a8aef164218644f2407b80061b843a183c314c618d40658f4f12ca25ac6268c4513462f7c4c7882b17fe433c10d8aac8057017c03888c9004a2b4c013801d06462af450d89d7110e01bc2a385ab0962221c46486e115a6007419189d7138e00ac379881300f502b6249873080f7000c44388c90dc22b4c53186350da62ad461e8009061227944f389df0d8234144d388a7188a19e433b80fb0ec61c0415a8917125501be00186e114c62af431a8c51176228dc2b98a671ed64e5442093b5083a24aa02fc027003a00e4013806f0039009e03883c700e2286c012888700be28f4013811f0fa22322013c003004a01c455e8a1b00be28f4531863513ae221c62880f511921d0c56180ad0b56041455982e526e215e42bb802700f504160018a63157a2b0c3bd86e115a61d0c966863518a204140a29371037e20044e389f9140a086c0108aee820b04d409989c681eb000c012807115a62af450d805f16fe298c31a89d700722acc17280f50b5604143f285790aee04bc09083730262409412d82350eda205440f8aef13ca242c6e141318006221c5318c510da630f44f289df13d226744858c4513261c2c7578f5704360b62097c00315a628f45318a1b157a18d444389c701963d3c4b4866113ca17dc57741058006298c2c7936d12d22e6c4f28815164103d60018a63157a18d451b8105016b15cc05a405f80e2286c012800314c62af431a89d7110e05dc46486e100be0dbc42e857500aa03d477489c7026206a207ac003101a0154369836f14c62044577839d143e209c4e389e514a22dda02fc00302ee23242588a63157a18d44eb82e3037a2acc02f89c7059e04c4025807306e6346c66487dd21a6090c9b382172246155c99d802103b22bbc35d881507f6263a02fc00314c60b940a28ad3110e1b8455e863518a2032c0978f790af215dc1d1807b00be24244c789f101ea3d5c530832f07ba2ab44e18c551c7901ee0018a63157a18d41728f7907460e740a28ad3110e1b8462892cd047601ec0aa88010e9e086c71e823911e222b448041bd8006298c44389d7157a05dc4648ad30dc218d40de802b037e271c2a38a370ae6386437e936c837f000c5318abd0c6a032c3798f79073a0902015c00306b60b8c531863513ae221c3f482e705d20bac57781bf1ae2163c94789c70056012c14890d2837f0c8c4b283770bcd06f60018a63110e2af44648ad30dc202b42a389c702660514379881300f504ce001835b0dc2298c31a87e905ce0ba4175813315de263c4d289f107ca3d5c867882b064a274a0bbc0030e3612c45318abd0c6a275c4438c5100de2acc17281450142271c065810520fa1b4c5cd8c3d00f637fc4f2874b0af2) (q (ReplayFast.packedGroup 6 0x3c401280050fe6275c4098887078a1d3c1848c51001a047c464400d8dc20b9c005839d21d226944f887cf13ca277c4ca882b043a086c4ce88e3123a003496580f281e30094002811f0fe60c2444388130ef21dec3a789d711921b8407888150203275c1848c5115de2c84173802113ca277c10d88e3123a03ce2c0847a81e3221c46483090ef21dec628863104f20f14370800b134a27c44ca882b125232fc44e402793ae1c1c10d8705089e0c24628881115de2e0c1ce80bf0202265c2e989c7147a3aac0608db508aa2ae2006c2e71bfe295c44f8e60800b1fcc55e8309001a0dbc31289d7110e009440686d31736015461e8dff13ca279c4ef857b114e24c451b8005078e17143e8400586de2af41848625101a1b4c4eb80551bfe23fc46480270e8628f41e3880d0da60dbc55a88c902e215ec51b8583157a0c246288811025a2bbc4e38c0104e2087410d80050f3e06c2013c99d101a1b4c382844f0612275c013836f0c4a01546ff857b146e31444088aef17060e7405f8101132e174c4e38a3d04e20862006c00d00fb1fcc1e3405fa07e4b1c75b8846801b01f43f9800d17622af44eb8309004a03cc0ba8aef01e2017c4f8807fa2c6179a02fc7f3004a0c2455e8ad3001a2ec451b89d700fa03cc0ba8aef01e220545cd8ab5110e31442c38841276a20f43d0805f13ca279c4ef899d11fe229c498813315660b9472b88e3126e051444d888500fe15f42bf88b312a223e443e821b1c7a1c2c185806307460e943b2930d209216c2099caef146e0c24191892b0372179c312896680bf2ec41848abd02ea017c57740f3946e2ec45698abd110e0c24628858711921b843a180f30da62ad400493910d8227cc4f886390c76267464889b9077e40fc5f6880100b204cc49c8e9a81e70f143a18a3d146e2ec45698abd06123144173800b04b225cc4f88ab3125e21049da883d045229cc39089c713ca16f462b88ff01e6086c600407d8fe6003451b8bb115a62af44eb888706123144012807d02ea2bbc40a8ab51736060c4f289df133a311486693b5107a086c3d0917915660b9472b88e1113a15f42a941838612017e078805e82eb2b4c4eb83090416183a03ec3090b0e232403e80f1102a055600482ac81e32054369407d93ae0c2457781830ede1e6c14b400d8fe60094443800d00fa232455e8ad301e204d4577881517362ad44eb830918a245e455982e50b8a28f42f386250cda3a146fe8dff22c627943d187a10b061604484898f13e223fc4258aad04360c2c1d18a52828b21dc7658898826b1fcc4eb8309004a002c48490e913ca23fc600821722f22acc6e185c502a903c618486d320fa017203ecad3157a275c18485870e361b843a18a3d0ba604b403e86d3156a00240a28dfd06f603c44f289e713be26744538c450d1e2fb44978e7517ae0b1c33c870b043a04d2078c37b147a16ac1848c51207e4b1c75b885900b2211c47c893f01e227cc4f889a713721a3c5f69049196a14d421e849281e324bc73a8bd70cf2090c44e83dd156501f64e38743147a1b844eb830918a21d3c03e814506f6204c3368e851bfa458c4f287a50f4e1c8c48489f111fe21041e8825b15660b94425833311362274078817511e6086c451830b052a0a0a12dc29124be159c0e44145938e0b8c3a18a3d0dc2275c1848c5115de2e0c173800b21d203044f889e5125e3ab447f88e31802085c10d825915660d6c1358249028a19b42c093b5155905162d585870f2a1ef4219814484b3002c484823f0e46370a0a2d25f23125462055c309001627c4420820b07a2497c559407d8e9e1d0c1848c510dfe02ac409807d13ca277c47f8c45191a096203ec66d0612189462880ab15de1de43bd86e11d6e09e40a2825913e227dc4c9828b0a5a01f41488ab305ca096c4714291948a40e498e428b98a20c244ec8d7684b309e433686250ef21dec49793b513b2096444e898d25a905164c889f3125e4ed414540ab8ef21dec005827113e209e44978ead1252362444e400d8b561fcc5698abd110e009414888c907fa1b4c55a8b9b001a1fcc4eb88870612314401280ab13ca277c4ce890b188a43344ff8217043645e455982e51096238421c81450cda37f42c193b50f422ab20a2c5ab0b0e17143ca814510a502ae3f9805f061100363f98ad3157a275c443830918a200942c38aef17060b9c1ce90e90f9e279410d899d11c627fc055843922f2003446b94b515650ff640a83fc87ff24c452e81b90c2508664ce8db50e0e1c14427821b08aa295c10c88e287fb1fcc01288870522232456989d706122bbc005890922f240941fdcab3046a370a02ec2e30209000e001805c87df000c37743ed80061d620d1c00303450f8e00186a8879f000c32f41a78006069a1e6c003102d0f2e00183fe8783000c55243bf80062eba1dec0032991003e001800e8763000c5c2439b80063f921ccc00321b10e4600192168717000c73243838006252a1bfc00328050dde001941e86eb000c9d24363800647121afc00323d10d5e0019230867b000c932433b8006490219bc00323b90cb600191aa864b000c82c431f8006290218cc00317550c4e0018872861f000c58a43098006298a181c00315f50c060018ade85ff000c5b442fb80062e9216ec00317250b660018bb2859f000c5ab42c38006) (ReplayFast.packedGroup 6 0x275c030802117f62acc17288150aea19b41848ab5002a37f401681018eba5202010c57515a619b4184862513ae1c6c5778b2100160e747cd939513be24241d883ff0ea20082033c7f30162001403083c715a6047455e866d13ae0c2401c8ab3296a0b945778067146e205455a8015126e37f2058c7f3078e1fcc0588ad300c20c2455e8a1b0c6a204c00a90dd13ca242c2f3802185c6275c1848aef170600840658217138e332416a810081631fcc1e387f315a60184002811d13ae0c2401c8813156600540588bb104160902058c0051526501c32783091a2a292c3de803d02d2028c71785e70b4e02fc5c14067952644e4a0382e31a2a205452584fb07ce00f463e806703c60a8c3e3946a80cf2a4ca03806729722054701894080c301843f98ad3078e286c55e830901622af418486351192275c0028aef16420b9c1ce800b004227944f38f7913e2085c45380c51d5a24bc6578ab500121ba473b8bd71e961f9a074c2ff00162c72030c7f3000a01844eb40b1902a00540aa4061878e232455e8ad318a20c2437a80e906f602c451b8bb1102a2ad400a800927221ba44f989f1134e32444dc8eb708ce488c0308763108e23c44d89049053232d4246874c816303a41bd88c9157a314418485870b560034559881505ca2ad400a80090dd237f409789f313e2242c4718c9113723adc233922300c21d8c3b0805911e2110c82488d701620cca097cdfd0dd20b944978eaf17ae05141ee888300c227944f388ff11c6229c2c2876304fe0a4c1d1830a80c33adc233806081d30b8c4648abd06122bbc005898f13e203a451b93911b8a2ad43cc87810fba155c6bb881281d32bbc184800b13e23ab4464892f073a0e142c385ab014a2ad400a80090dd239d473b8bd721d208fc1e883d913ca2acc584888511fe238c92f902f0866235a052c7811c120d1405540a185f60d8c73a831880f7537c60640779bee0b3a030d223100100d66fb8b1a804f0f941ad81991c86382495880d7017a1c440b584ae801b0f941ad8a0513a60fdc6d388151c123aec67a83af2506065c1ca40058fe60f1c3f9800d000a216c01381771191009e3f9800d101a1b4c002888713ae0c240b28a3d0e86009c4f290e904a9009e3f9800d101a2ad444389d706124b8c3698b9b00aa0dbc012899d11fe238c01388c2801b00343f98ad3078e00143f989d7004a21c48bc8ab305ca0184577807b03ea01dc5cd80a5138e00d451b40618fe645e4559800510e2028409a8a3680633084018400d8fe60f1c3f9830913ae2b4c00688c901d22acc12c8aef05ca001401288870e8628f42f286e118a221c4877911f00c21e640988ab50bce097c4f8883d17ae41bc33383d1146e04bc09990848263447c3b683090bce034c0df861f037503a600280250fe6003444388c90e8628f42f28ad313ae03a457783c7008b179402240e98ade0c2400589f1078e21c4877911f06b61e6441e883f0cce0f4462786d4801b003403e40a18fe60c244eb800b1212499c4e38005004a028408f4077804a01dc1f385d122f203a40fa9477026204bc2e486510caa11f480985a482630b8c8e381311a8104d63f9830913ae002c4848025000a17448bc80e915663c446e180ef046a172442991c71f3e09449c3413385420eb4a1886c304cd04c62b693b0825f34a436c86d503e207ac2b6803d227201b41428266825b052c1f282910946497a079c3951f664172052c7f3000a03cc51b80250c86275c8bc80a51566090408fc2e505c60c2400583d712120cbc1988bdd046a03bc4e388530bd20aa496e908322a903ce01280f303f100c6171835b2a3253c4135833f08520d5400d9122801b1fcc569800d146e00c401285870fe6275c62880050d5e221c1848ab5151227c4484812d0cfa41bc3cc8009023e04c4577412d800a21c401285870fe6275c62886af110e0c2455a8a8913e226943698b9b0c8604b409782408263001443887f313ae00940fa82e322f2429c4e38e9f15660ad44de913905420f4484088c0825f21c44eb830905ce43a408f89e513be199c47190930b5e00e4559412d956a23241648e75037a28f2018c7f3001a2b4c3f98a37000a00c4409867d023e0f1203dc7ad10e20b8c85387e100f63af208fc9d70612082c03a8ab282030fec42940318fe628dc0128005110e275c3a78871119200c41e2830902861b8462882e700160e7487489a513e21f3c4f289df25a620ac10d899d11c624740d487050afa15fc51e845d10fa23d40ad828080631fcc44388c90e9e28dc184877b0ef200c440a857b0cfa1b844eb830918a22bbc08082e71e1a18c485b87a5125100c63f988870612275c01280050bce2bbc00589a513e220ac37092d312861de43bd876d0d5e161c171911f147a425c24687990e5a476c2ab803127c60082018c30913ae2bbc1ce82e718a21904754818711f624744709235165615f42bf820707b62ab2006c7f315a6003401287f3000a221c55a86d3173603c4012800500ee1fcc09a8aef07ce03cc2c389d718a21abc4438309151227c448481430ba207d40749179138e28f455982e518e6212c1ee811f074a031c018411f954208644dd812e81e721c401285d10c861a2c07684e10262024a078c58713ae31443578309156a2a244f889a50ba223245438e7509063d12006c7f315a6))) (q (ReplayFast.packedGroup 6 0x14015811d00ca008402b8093254e21c4549803905c6501c85387e10caa07c43b68569007a1814038824b21fe3d442ce85a7017e046208fcaef146e047c559411982520f02049d2a70e6a024c2a78604812717a40f9887121ca236c049856927524d3a032c06500f9039e4eb80e715dd024e389820521fd0196002802b00ae008402d935f00ca1fcc50d89c70612275c50f818b15dd0196076808d2332055a02dcd1502325152015c7f3078e1fcc4648ad313ae0c240498057004200140328a370cfa050c50d862b005628f42df80cb01ee271a015ca1b15a6275c0a2856f146e15ec43888c915a6275c03c92c300560fa40e78815156a1b4c00494ab0dd21f6402d816880574b0c03c85f30ade28dc2bd8ad30cfa21c4464802b0c0a2ad43698009084a153c3748cf500b6135c0ce844f02b627c442283d102d3313c1ca835d04ea2acc172832882b70c2450d862b189a324429f8a16829740a441e414381260084002818b04c2050a032c0210fe62b4c4eb809300ae00140328a1b01ee05164e3814181962054097c309136625945f585751192314455a86d300121ba46df88e10ec20e8c1d282e906e103ce40a8ab480cb00140108057012601942e88891102a03cc32a814481e71744448812f10e2417469485a1007a0f9c23c82db028201c494380f2828721c404f881505c644e40a2865503e24be40a14145813e33d4036822d04d9050e171809f10e200f4a0385691d3a4c9a09acc4d0bbe26ca097c69703d621c42e882d70db248f4a35406580ca17641308871013e0b8c87783cf03e250fc03840938fe60f1c3f98aef0612275c005897311922b4c0498057004200140978a3d067207ac43886970232039c2ee929902161b642b682e304ca0f3a08cc69703d621c408c412f95de0c244eb839d05ce023c002826101da286c51b862b12da04bc4e340ed83d621c42b780ec8233174416b877f0db103b634b85d90db9024e3f98aef078e0014010805713ae0c241ce82e711922b4c0498a1b0c5603b2073ca1b03fe0c22049c0050042015c4eb8119147a0c24005897311922b4c19c802110e2001402b89d702322b4c07385d106120e7417388c920ba16847bd8d29017e11e4256817b061a024c48088fb11fe2ad43698009114e27943748c8f25fd0466184839d05ce23245698261143618ac1e380ed80562ad4369800900461ba430540e7a2160b8432a8cf51c121f8c74086bf095a4242062cb270e8a2c6a049c7810f661dac1438a5e80cb17642b7887120f21b540f891c719ea0b6c0e140578bce1fcc56989d706120014032802115de0b9c1ce8169035a03b451e80570c3e190c3248a1b19ea024c51b8f5d0ae6031406683c706122bbc1ce82e718a204c400a8ab5104e27944ef89691e96238c48e8d690c11024e34083090016242404986d10d9e046202bc02102d21a443f98ad300ca015c4e380e702d601943f98ad300ae271c010816901ce00141e3869102620512073c6910612275c577800b12120e7417380050126174450d80cb061a0f1c47d8871026201d40f5891d0db62acc72e856d07ae05642898e630145024e073809318f62aca02bc7f3000a008403289d702d203b41e38005026a07a402b8691011e04c45a0856d028503b61848aef073a0b9c076811d146e286c0a5861f12da056a0a5c11d01da1a440a5816b878e21c40f58b8682d31fcc4eb8aef000a0194010816902d6192467a8a3f078d05ae03292a70fe60c244eb800b12122b4c0b589c702ea2acc80d803d0612275c00589091a2a28dc9338cd7156505ae3f98065254e0c244eb800b12122b4c0028021026a015c0b5803d20362acc0bacd0b1b8505ae2b4868d16820f1a0b4d2a706122bbc005890915a6334451b91611566499c0adc9c70297052c1e340f790e2027c89c87d481c318f43ba882680af2a4c32185e900ae168c38992ef01c203da09ac5dd026905566c78ca708b606120a5c56f10e24b0c03c86910c921a049538a7c828b190c4388a93280e07c414e811d0287501c525803d02d2028c27e90b10022112209ad475020e024a098c6e50f02260c207412f8ade188a032c5e700ca019e3f98ad280cb019c01080050fe60c2462889d71192286c57782e7001625cc4d289f1078e04bc51e8131146e15cc246898900ca204c55a801500121ba465a832911c20acc13b8965152e35a4423413390e20b8c1aa802a82630c244eb8aef001627c4484839d05ce286c46486af000a16ac4098ab5002a00243748131108a04cc4e380cb061a240415b88fa82671a2c43881f30bba3ca436c8ab30d02370c170823506e64f32098c68b06120e741738c5107b20f5c1ed8ab3231a271c065830d059a240447d88ff0aee15e4453891d13ca1f2c3b18761104e138c13e863f150904be184839d05ce23240978131146e2ad400a85730dd22ddc16689e50196209c10089c6826321c42b787810056070c0f5869105c21a0436d412f90e21a2c960812f0c9233d2097c8710d164b040e182e10d01019e033807c8163015c72192ee80cf008400281f90bce1fcc577830913ae2b4c4648a37001624244f888710c86019c4098ab3156a46cc93386671ffa271a033c2e3013e190c130835b00c207cc0f884d480c321c414e9519085d00ae3c0802a80431fcc1e387f300ce286c0588abd15a6) (q (ReplayFast.packedGroup 6 0x275c002801d068621c406e89c705c60d5400b8133013e039c02a8053009a286c65189ed0196471c01e806d025e15a43409326802f23244438005003a275c0128057147a1d0c18480f1000a0d0c00e80dd004a04b460e800b134a015c026801680570034002801d019200ac57a806500aa3032032cdbb15e5015e2e8856f01a6447c058809b09ae149c15582b4805700141a1800d0192007406e834b15b200ac03e80558ade176488f80b101361c3c26b405384c20644641402b800a0034064801d0686037402940219b762b5a00bc87105c60d543d981c7090620a466d823503c209a45ef89cf13ce49cc3b5400d800a007401089d715a6232402a802b138e0f1c00b8057001a0504210405780422b4c55e88c900aa00ac00b866d061218944eb8005138e0f1c60e8b21073a27941d889690012413c0528a1a802f00141a1801d13ae271c1e382e301ce2af418485e7183a015c50d8635122e085c1358273049201343de80b10b9e0454089803d09ee005a02bc309001627c4756892f073a0b9c4e385ab0b0e0294a6f8ab50da601343748bd7104229241e883d913ca085c92f889b11fe238c1888433018222c2015c0550042232456989d7000a007401583c702422af41848323140a2bbc7cd800b07b20f6c4f8834f125e2264489402b86860f1c015806480ab008455e88c915a6275c1848005003a0d0c01288870dc201541e3807b0cda027402b8a3d0e860f0c1a380ab2266021407940ab8cda0c2431289c713ae314460e8b211f360b9c1ce8f9113ca0f641ed81dd025623fc44c8801043a0c4202bc0b10ba6072460785c70ace015a04ed25f015604f203dc9d7000a271c1e38587157a314418485ab003a0c8c0338a3d04821b843a183c305ce002c1ce89a513e220ac756889d110623cc02f89e513be23fc471891d0b0a2aac11e8a9514aa03040598311043a0a02033c0b10ba6171c81c87bc80ab0d0c7958dd70a9e015433181d51e35015679587bd078e00ae0868a028043001400e832300aa1bd4015802100ce283457e830315e22bd456283cd0cda143c6fb896915d2537c2f685f50aea26cc308858f0256030c283843714f21ad423286ed131a24cc38b825680cf0084002802b00aa0d2c5708ad506022b64504866d0c4a02742f681351bee263c4f886b5276a019a010c0050686007402a802b01020b8c07380d115ea01ec010804d0c06328c3de85c70b9204548f74021800a007404085e706860b8c07380b100420454409811308da005c27b9519007a3e8c12493cd0e220a343e382d281cf0914a66402180421ef42e740d1800a015401585e706962b8456a8ad9013a17b4002834b060218d40cf8a09183a069c74989f113ca279c49794831d5a25a4453889b113a3dc44a680d110262b6a068c79b0dd23d2c6c3827d10f902de3c088548163126424e951924bd0276002834b29be01f66fb8acc80570014040801d00562bd42a38c0c8057001400e8081140a0434010802b024201541a1854700ca1bec01ac03500ef01dc17d40358c4a00d45d38b2707062d8c1bb8f9b0cda38041738575029e277c1ff8211020100d63128035001627c46fb8b592906519403ac00b13e2263c7c88067836a14ca032c94705c604343de85cf1e3654642a884a30a861f7467a816d0639016e0d98ad680af0454331405584420094015800500a70d2c0d2402b800a020400e834300a500860408a0300390016002807c802b18945af4005802a0854002885d004200ac3f98a37156601540bb836f0af6203455a805b138e0f840b28a3c80ab28dc184836f176201543da88110e6a2bbc241805680ab0dbc1848abd0c4a28dc2bd880d0da62ad402a8ab30dea232437489cd008e238c4b9898113ca37a41e58827138e13941d182530139016e171950106e6105ca3e4057816e3a92015c021002a0854406836f1072204469e802b0fe60c2455a86d315de286c1ce862b00ae016c00a81cb26bd016ea1287d08057008400a8839042a34f442e8811101a0dbc00294df00561fcc55e8309156a1b4c5778625073a015c68a8cab16ce1a948ac40578612209c4ef891d13ce229c5778ab318a223243748171175228bc2c1858107a621e413e8a43071900e64018851007a1e640d681808057001400a94df10ba1a5402d85d1266e171c01591870f7634a432a8cf522e100ae5158358804300541f8881110ba0014171835b085210bc19681a1280d005e24c8ec2802b01f400b802115a62bf458b8015196e2b82010c0170072019402b80150fe60c244eb89c7143628dca658ab2802b005401080f70009005601c80570056005403e402b8fe6039a00ac005004200ac0988871002e389402b806500720edc06887d52a020e5c1e8801505b22bf45bd8b6b162e2cbc5d68b590c56002c4848ecd046a214c10b830b11f6240c48e92ff18be4aa413b8154802b54041e8800502621fcc1848a1b146e00540a4401780ca00ac02b80750162335c5dc8e53002e019a058c7f3146d024e0748aea8073024c01c800515260084a03865501624f2c1e34093800a0194015802100ea024c1fc808f023a2a4ca038cd7049a185c32a81e50682074c0084093844a00aa03ac02b00ae518c1f14039800a008401c818b000a0084015806500ea21c408e87f313ae047c5694071a74e41bc5e48b1e8073) (ReplayFast.packedGroup 6 0xd0c13790ef223e17940228ab5183a0b9c1ce802b0efa187c3218c4f0af619f41e888a0805700141a18871003a0b8c1aa8030804f008401383c68043005c0068005003a0d0c0108afd15ea2bb402980c905c621c402a8133013e178c9aa802b00ae2f5c1e8842f08520dfc0f882bd223e43ea02bc0050686007406482e310e2027c01581330bc60c0c4f989f1134e1f045748261223e040c3b68cf506fe0fb40f8810f2a310156010822080a700140648027804e005a010c017001a00141a580c9004e2b645708005069603240138ad110e20b8c00e8343004204cc04f85e30f3600ac0d389a513e21f045eb8acd07a20dfc88f402b87ca025a010c00506960324010802790e20b8c002801d2a021f540f9803f2a31005e006801713ae2b4c55e8a371762009c4e383c700560b8c55e88c90612014c0058aef102a1b4c03f4053946e2af45698309131e27c49c88ab50f0201ec409402b93ae00141e388c918a20c2400e8025110e1b840158743091a27ec4f087a7006a3244005805f15de22742f381db29f100d64b989a513e216f466d884101de08d41e88e2a8057221c370858718a20c240158aef102a2ad4369939113e2324409d82f9077d00ae37082e700160e7462b898f13e2210467d897b14e624d44f28511133a23fc471857f10f2086c3858311018e09e2013c017078e00d40068017176228dc56989d7000a00740298a3d1192123455e830900562ad436988330d4e286c0138aee805712340908abd061200ac50d85730c6a16fc40a938b1ed60c1c0668aef07b60f644668dfa80a700d400680171192275c002801d09621bd40908bb1157a2b4c184832304a601cc1a78a1b046a246431a897d0e9a384455a881515de0e7403a87a7076100d6090800d002e2ec451b8abd11922b4c4eb8c510612221c3708035147a1d0c24683c313f61e9c0298005003a0c8c1a740539226245444c805f13ca277c6718c4529fe16f201ac3c7004a0014114801c802f005c57a8c0d000a003400b8af5006a2bf46dd8af301022b145768af11db60c0c506805308ee3ee42f19355272227cc4fb8ce31326015402b8a230bcd015e0028af1024e1ad41e685e680ab001423b8fb90bc64e444f889b913e6269c60e80550af6015c327864b19ea17bc03640578dd200141a1801d05c6039c7bf900700ae120c2698e730e61015e23b8ceb0eda33d43b0917701b501569c889f7132627c44dc89f319c61ba47b58f0f0b7216d46f980af05e6049c661823080a72bb45788edb0606283423185fd0bda18d43f7850f17a6338c6e287210b6900d66068afd1b762bcc578825309622bb476d8303141a00141a1846315d63dac31a87ef0a1e25a46718a131b1e16e42da84350a1a02fc07787211476333200bc00d000a0d2c00b803515a22b545708ad900fa19cc002834b14120c0402985e3272227cc4f88ce31922069c75b922308ce213c02a857b0bcd0156787824f0b69014e2588673000a0d2c50483010dea1e0467585ed033e18d43ff93b5102a01d460e4035802e1bd4002834b001a020400e806500ee00d402b834b0646015421086fb00a60d8c16182fb059e0c641c88a9e80a7067c31a8053146a2dcc5a891c317421fbc54d87ff096a3714419875122a5014e04d89f100a61fba01ac815002e01dc002801d001a02041a580650fde309c01a881280ef001400e800d01020d2c00b806500ee021416c8ba7172a2dac1de8f5f175a067c37488e311c227944b28823060e1642042c005003a0034040801700ee01cc11a84b10696019437a808506c60b0c16e82fb05fe02841af8319072227cc4fb86e91e1e25a44d389930e620ba417e82eb035e123c53c8592810b001400e808100e6005c0068077046a12c41a5806505c60d0c04983e5084206642f38085131e27c403d8f63084d026e04285e68127005c37a8005069600340498a35171a2dcc5b191c3164e0cec0cf87ff276a01d2049c0050696024c4d289f1013628b45b78b23171e50645af8f6b073a1ba45eb92ff13be35f491180e11251026e497809b29063ab444d893d013a19cc9c8927100e902765ba8b5b0dd232d473a843f2729026e58f93911651024e049800b1646497459491cb033e3c3a03bc073048a012c1a5806500ee0b645d38b9516d60ef45bd8f5f0136179c042840512e6263c7a48fbf081a03bc24185570b86136204dcb7b05b22cbc409800b272a1fbc20289730e3e3efa03bc7810696019437a807706c60b0c16e82fb0722205417f831f05c60a9c40982e70c421fbc3ff906f048e1c74779898e80ef1e043a784b10696019437a82e300ee28d45c68b7316c6470c0cf86350fde1ffc3a48dc5048e4ed44d7898d138253143d44077902a01da042cc4d144a04d203bc78105c61fbc03b82e70016263c4f88813084e01ec1f9871d0e422dbc5af883b22a501ee2028625048d01de3c086f5142a2c7c591925d163a0cf40cf87ff11de263c12340658646009c129802b00aa015e5d38df716b1015603b87ef184e03140058973131e27c4756805316e62d448e18ba11b8a4ed43d0889b117a3e3c25c8f97031a1ae2029c74516924e445a9402b84a6009c17187811f7238243898e4308f24ac406b822d280e280c14494d70f663bac05b4017800a0d2c040801d004a0a6c11481a4801b00340158ad3078e)))) (q (q (ReplayFast.packedGroup 6 0x4b7c90582d1192d015e00285e5223e146c045401d800a130c02b805b003a0f7c00284c305c6017c03a87ef27f639b43cc80ed1b762d840418b7081db2d8c5b980838cfa052a03ac0050986106c2f2829a803b001402d801d09860f7a00ec0050fe60d0c26182e300be01d414d887121de447c3cc80830c3e00746274083800a43bc3cc806510e2020c4bb95190d1a019a041c2e300c201944388397082220844ef8c45107a199c033839280eb00143f98343098600bc14d4065800a0b8c0f984cd00c219148a64057800a016c3f983430986019403a80b9240600fc022829b0c560b8c438856f21de03b488f80570f32052c682866707a2313c9604045960a0d24567403f800a0b8c43885d128de011401f826b2416020c0f582d7011502e600285dd03e6540426680b903aa102c8a6856d1276405a03ac05b00ea0014080c4c3053501d6438807481e31a2c43885d10c8607049608d2919fa168205cc005083e133203fc0052072040c8e3811b00a601fc033861f0c8a17847a74067800a01fc171806100ce13c405180b91bba03a6854841118e1019e983800480cb016c00284c300ca1fba02dc0050226001426183df000a0084033811d098603c43f9940f080a189408086b10a1e34fc1db805b01d225a467189a710de291c09381250d6a26cc4c7898d16c22d8c622820e8203001404587f306862a04033811d0986101431287ef1a7e4fec2bd856b0202376c0218c3d1bfe37f48b189df257227c449881d707e50406002862505c63af408095190fba1e642138e0113ee0e5c4c990631315047600284c3281e001426183df000a130c14d800500ce130c07887f3068604642fe8d3f102619cc08e89e513be27a44b48ce3188a264c6e293510c6a23da08fc21304d504760218c3d21ba39c48dd4119800a022c3258387005f0014045864b05c611cc2d385a1005e0c5c18a826b09a60914043811589ea1132017c0050116192c23985a7005e13d481c844d092e31e4a8c8da3007903c6078800480cf001403381138986043e07b8030821b2c2c1a48ad481ef001426180f180820a6a033c00501e21fcc26180670535035e00285d7011642ac292919080cf001481c810309860b8c1a180b100ce035c00a940f01ee376c0218c3d13be311449883df18ea37f433681d7005a4d4207bc1010eda2d2c07b4103800a4c7463c41018ace1ec43ee40f7800a1db475e8e85077627a44c983df18ea19b41e886b503b219c206bc0050ba6022c2b5847309ad019e0028547016212c426190390686019c3de85cf022a00f4296856700aa010c07b87990a9a035c4ef8c3d1042187c1cb949d0145035e2d58c451346035c5c68b8b172a111482184a9107d035e6228ddb01ae27944b483df002e00145f589a3188a16ac756883f07a20f644bd89d325a2226c4a68433046a24f4249873117422d8c6c3838104fa282c47040f7800a015417187dd0aaa0c9428e84f7188e4bdc92140f38fd20bd417993151dc2163c09584590eaa100a06bc0431fd630f4410838b0c6a49c431c839f1d5a288406b40558f620152078c005098603a65938dbb1649035e400892901ad039e42e81770fa10386318919c81bb00140448c6c81b72c9437185cc81af21dc41f40d3a3761d1c95140d1800a02241b385d705da038c72383a9058a198a066cb1b0e8e2c92065c7ad05c643ac28c87dd1e0a3852064c2090009031e0028ebd0f5a292c68a8e03297200f406c8226802b18ac00a40c5800a15bc2f993cf06da012c9ec84df0a4e0ad2061c0050ade17cc1b6804b0ab6467c24f849b0186035472c40c3a54e455c01e40c190e207ac3488b86816f0014877859525bd02ce0028089223d02be5708ad5158e343c56840aba92a0012053c00506da216c2b785f30ab6012c71f84df088e4f6434c90852165023635180048073001442e8367150232540fb8a6d011a00e2052c041000902869e78004813f4474002409d8f9a2cca007c00506d2003a04dc00510ba0fc46e38ce506ca04544018c20812f47240024093800a33941f884a510ba272c64a800d011604e428d4085993a0012028c051000902065128a2080ff0014438835300d207c43249515053a546203ec52b06f2169a012c021004901ee261800480ef179420d4075800a0d9c34592c1223e32243404073804226d40c789b280cb4fec81c80ed03dd017e002888910e20d4c1aa80578eda010c3d987de80ab13e42aa4053800a174420d4045800a08ac111910b071d00fe00282e306ce17449738977192a15b4328851b098a07ac69491db184209aa018c8a9000900ae3258fd4804f001407191970c9e192c62340258c4a1c52010c2f7000900761e88d0480333a1440f862b16bd005e6158a208017176405884e0800b029c002801d22f2001400580c9078d002e00b800b000a0f2400e4017800a005c04083c6802f001400e800b10220d0c42e83f105c653b4217832d03420dfc0068da903ed0036171885d14a22a9c771927b1ba5002e002801d0686005c0108027078e0b8c438800b0266027c00c887119ea0dfc0f89519007e10c2005c0170042275c0028027001a28dc4648ad30612221c3708025147a1d0c0158ab50592326c4d285e700163072015ca3713ae0c241b089730c36204a012c02513ae00141e3887105c628dc6288309003a) (q (ReplayFast.packedGroup 6 0x5fc06788b5122a0d32013cb630e822d82006c005098600143f9804f001a481400e836f01a2009c022862b101a21741718c3d0fde27943a0896900ea26cc63687b5017e0c9474f8c46809f0014020801d01ce0402013c0050986007406e810f001b001400e89cb000a00743f9834307e2369c67292b1000a26dc724803d00820f2404984c3001a2a9c240854a803b00143f98343223a1fcc013809f003a013c2ed82cb00e3001498880c31d7a0312027c005013e009c04c8b45252600741898071009e167c07482cb149a32744f8876d192246e2027c00500e21fcc04c85db0686013c88e808b0f321eb4021809081170014a5c8e0301aa022c19b91e68117022c3f087d905be031c15a408b846e15c2038c0050fe602642ed91451a4e11ac9e7859f149a27cc4f8896919220204994809d102500ce1cb8096804f0014013809f003a1fcc1a182e3006621c401d920301a201c402681370fc21f8c953805b011214a40f585ff202d01c6002807b01ea02dc88f90ef01660e5c8a685290f324a9c4108071018100ee002887105c601040fd9501099a45342b68e9f26de4a9c0ea8b408067007403d87f3068603b4013809f006603dc01d9203240a0434300801f008a18d40458c3d103e1db4065408b8fe6480c4f289df19c631142d68c5b015e0d24581401f800a01ec06487fb0086007c3cc8dfd00d2192c42440698116001200fc0050112007c045403b813e009c00e807b006603dc17187f3068600ec2fc808f008611440348799254e02441e88835072e32844ef8c450fde24b4066409181b63412034c01d00f600cc01d87f30686027c01385f9011e1144076809100d2120428e80bd0122007403d803300761fcc1a1809f004e17e4047845100d2147424080d9000a024400e807b006600ec3f98343013e009c2fc808f01ee010c22880690a5214741718e9f01da035405180ef0176361404a80190fde27944ef8469019a338c6228a2313de2c1a051c00502a2108c8f34095a96e028a034c09105c600743ee851f0a42042c01995050fe60d0c076809f004e00ec2fc808f00d60a34034807b01ee010c04a80bd83ce02f406cc0f700861134241837501b230f406dc0d30fdd03664f289df133a338c62280db246623ac3f789ef0e8e4bc205ec00501aa41540a84095807a374c12590811ea20f448ae80951b0a028c4208d0300310246002801d00f6027c013803301ee1fcc1a1803b0bf2023c02180ed229a024419282b5188e0afc11593d9017e214c09f824b0e6a19c420590b109060f440ea81cd0146000c5ad87fd08a10246002914d05c61f742b8809124160a3c4c581ed25ae01b2047c00505c6032c75e80df03da4ffc0a887bf288d00ee002809f004e007403d803301ee1fcc1a180ed05c60224064808f0fba1e6495380d908a20014021803b08de2d5430f864b00e230f201dc00501c641548e480bd072e00ec41080719a0601c206cc0050086079c071914d188e20d41e881cd0356187c6828450811f0014071808f188e15c40f6920b27fd023e00285210a3e2d52019c005003a01ec013809f0fe60d0c258804124060344086807d0bfa00cc3d6808e80671fcc04f810d01a2011431a92052406010c61e89e513be27a44b48ce3188a264c04085ad006602bc371834901e63864583408f811e036424d8e1481b300141718519229a03b439a902509a209743ee832101b23af2047c00505c614648a6807b186e34849ec849f042600f403681e318d2023c24d947f08fe1f4c26f408f89b613743e9853080fb001407682e300f602241048043011600142b584730fba1e646fe864b00f9009e002801d0fe60d0c03d82e3004e023c438940b009a04dc69082730fc21f8c8e387ad254e0c9461694da811f1fcc04f802701a2007403d834301da0b8c047804d020a30dc69081110c06011468a803d2866180c5d185cb0f7a129c8b68003039e5392088c113000a032404482e300f6022c0858087007a1ccc088846f07c60452089c00501920224171807b0116021c39985cf07c61ef2043c005021652e43ee80870ff614841d385a682171edc2b287dc811f1fcc04f8027003a480c2e280050fe6011425080d100f60d0c07682e3011e34b435581d1022207149ff8c03150642948d0825d02f9023e0478ba281a30c3c1a48300811f199c83e84a10086023c35586a102961e64668408fa0fa010c04787b70ace1a74a5c87dd290e0c9405f8172804f001400e807b013e1fcc1a180410172009c22880d1020f042c083820c81a3001402087f3068603b403d80d101ef054c15840eda0ea0012068c00500f60b8c02081051a2a1fcc1a180d1254e00f4a5c91950f7e092c06a8c3b063608ac209828d2101034606884a72972173c3cc86670d4237f40a58b5e81a3001402080d5017a05640e6803b106a00641cb89e513be25a448e85c11cba0daa013c0d1004d027e44a801d8fe60d0c00e809f071103a600287f30bb631bc15d82ca80c30e243f98343013d013e3f985db02c6001200dc7b31d7a1f7a009c0050116194420d805305c621c41aa80610d92004c501803d09e2028c0bc80e88027006c00991012486013c051407780ee001200ec005003a0bec2618dbb0561020e34684b2803b00143f984c3003a03dc03a8dbb240901d656c8349161d016e002914d25ce) (ReplayFast.packedGroup 6 0x3b4c51e801d207221c403882e306aa019404180670079007688f807101661a02005c00100e2286c44386e1001628f45bf874318a601fa009c5e7000200540788a37019e190c4388ad311922bbc0098ab3099e204c55a8009003a46cc4f985f100ae28f200ec001001a2ad44e38a3701f2221c56988c90cce1a143439093147a0b241ea89ad0afa15fc488872f20fd004e0678071002500562f38001157a23245698aef002a2acc267801d00520004003800d143618d41eb88870dc228f45bf874315860f0c1a3937114e208ec3bd85790742211c427889d116e3abc4f989f712d2264c2cb90cf008900a60008007001a2af450d8635110e1b8425880a5138e00ac01789f313e227dc4b4890b11c632444c98fe921ba4b1c449802900b21bf44fc895b0b2e08e43148402805f0004003863507ae221c756892f107e1e9c39188851132256c01489e513d225a448589931b8641fc09281270b2e118420140298002001c44392c7005100ae0008007001a18d444386e10476051c01589f313e227dc4d388e31922264c01490cf13f23eac44c402b800e000400688870dc2051c11d83d71d5a24bc4208899110a24fc01489e5134e238c530843f19b500a60008007001a221c7f4889310010076003800d000200542678ab315de2af44438ad31192007451b8bb11a1e315c20389f313e215fc4858c91258e224c7f5880110b221d448d82391b8641fc07c8050803b0004003800d0b0e2b4c5778ab307ae232444386e10b56007451e874310262ad4369800917ae341401489f0803b00ac0344015800e000455e801514362bbc44388c9003a28f40ef8ac2803b00040068007157a286c31a88c9110e1b8456980a5138e007451b8bb10ae6299c01088e31082048c1be8dfa803b000400384b100e22af446488870dc22b4c2d580b120721ef4081852d0ace015455a86d3001230f43608d0513ca19e41e883d9134e274c6a58885086608d449f80ac802b000456988c90002001c038888700d2192c00a8a3d0e86007408c8813156a029c4f88d8b019100760008887147a1d0c1918abd0dc2048406b80c7161228dc0518217091a113c3928034802b01c4017400d80023142003c3090003003404c800d000e00c40008bfb078100360038015011602143b6801d0f16025c05f806f1666521c006401580620204003801700c21084020800d002a010ca4380bf0095020605589c880c30184000803101564f2a030c0df0063018406583890062001c0208001011e0f9406d808110e207dc0e28a4480630004018406f803a02145e78cf500de025a065c08b000d001606580690ca2001206fc015000e010400080cb00d202ec1718089021603541f3887101be059a014cc911042064c4cd870704664b2c014887b0b0a080c4b140df832e0202002c8490009036e4bb800481b304dc00240d5832a0012010c0210a1d034e444800481a3106c00240cf83f60012066c021022d032e1608004819313bc00240c7a4220012062c9cb0009030ea378004817b516400240898112001205dc3b3000902ce64480048053008401440afa7b20012054d2f50009029e29d800481472d5400240a1a5be001204fd275000902760be8004812f481c0024095a29a0012048ce4b0009023e1da8004811b2a04002408b98860012040c98b000901d6634800480e30d4c002406f81ca0012036c0e3000901460108350809f008410f404b86360012022c021019d01061d58004804f0ee4002401d845e001200bc3670009000e1b48004800300044088006800302840008099002e000c3f7807100025022001c003002f00041654003801a00045a2800109621fbc001857516761d049f68d27167219b400a804322c6520459f897313e213a429e8b348007001400082bb166500060028001000e0eac8c14001800a010407b8005000e0eac1b49275008210840008015008636640014015902a001a000c005000e0eac1718305008249d41b484cd10221fbc9fd92a717f603b423480d3084201bc40f89e513be27a44b48ce31326005c2288015000246f45a78e13246500063a38b0325e200045a44015800a52e408380d501d500362f380078fe6003400385db00a2003459d8bb5000a1fcc003800d003a176c7b98474800f00140038c6f045e003400e836f193a02645f98bb70eda4abc2278397002a18ac413903513c900560068b32800f001c006832a800f0014258800d000e026400e836f101a029c021846b16da00544f289df13d225a467189311326009c38d8d270b3e0edc0408613008a23842a28f530b1e3df421d4045803a0dbc1db87f3001a026400a859f0c26517476a8327036e2c2c07f8b04804f003400e836f0132010c5998ddb0aba00b2003c005004e312c43f8045003a0dbc1db832302421fcc1a1880d04c6376c9fd804b05620bfc16782c305f60e642468d9f12e626941ab8441000e16ea025c00d003a0dbc0218b3d16762cd4599839b1c6e2cc2022c02703460072013c027003a098c14d4027800a00747b9802702c20ac2013c00500961fcc1a193d918c200747b9880d27d611ac006836f26521fbc4f28969004e26cc05f8045000a0ae40368321029a042420c92b0808b0014010801d011a0dbc23583b7002a2034006932913ca25a47b984950fde009c6ed8dff136602a419181210fe6))) (q (q (ReplayFast.packedGroup 6 0x18ac2ba80050e362af43368029019a28f44b4907d146e003c07d837b13be01ca004c001078e0024008801500360134438800b000a005c17180d9015e1f8434080c1254d006e004800510260054008800b016e43bc88f8027254e351c060401580220024002800300750046004800528160054026868b10e2005c17180d9015e1f8c3f08681254e07ac00840158d1621c400181f30bba4a6436c856d0d02025417094a68013001c0008015001201340058b7f157a221c50d8005002e0b8c02e881304e643745cd821724f100260008007157a002c50d801516fe18d41b7800915662b4c090801b016a28da00dc121000e00042d58abd0016286c00a863506de00245598ad3000a017440990dd156a2e6c2f389e513be27a457784cf121631144c983d7179237fc7578f5710ee15e44898051114900560008007001a002c50d8abd0c6a0dbc0048ab315a602944e38015146e2ec44e28ce300410056003800106de0024569800b14362af431a800520fa30f44ef8c45156612842f38aef1b222f22007c001000e15cc31a8ab315de133c68786f913e1002e00083c700f600041e3800b01ba0012005c001078e002c00788710082001404480d4801700041e38001000e00340098ab3157a2b4c00589c7003628dc00a85e7001d006e0038001001a001400780130bce205455a8ad30da62acc55e8dfd0f421e8c336916313e23abc44d8b9b1d0a279442089df12622a644718a5703fa1e6403482e301122efc0434013800200241e3400f8002003c1e3800505c645e4044887121d61f8c2b6805a801f000400583c70002001c0028abd15a6005c076807d009a348461b81110c02007a005c001078e001406e8001000e0024559809f15de033c55e800300da2b4c00786250cda27bc4f88c910016208a007c001000e0024559809f15de2b4c1eb80cf001e035c5d880332741003e00081de80170e5c0254009a2f2001600083c700f6001c00088c9000a2034369836f0012002c0078a1b0c560594204400f8016033c0008009146e001400583c91566271c07c836f0af621744068ab51192059451e83d5099e01041f580da8017001c000800506de2af43128009101a1b4c464800b08122ec451b857b156a1ba440880a5018a1752005c00100122ec4002836f146e15ec464880d156a1ba44088093099e175405280468013001c00088c9000a203455a86e90da60dbc408809b099e00240168a1a8013001442e80090ba21a5403480c300d634e2004c001001a001c002836f0016160c17180171192221c0048a3d0e862044007804d157a189404d8ab3101a2ad437486d3103e029c4f289a5133a00e486683f5109a085c04e826922260a92005c001000e00141b78abd0c4a204404d84cf1192203455a86e90da637fa004c00510ba174c171806900d64dbc05e400580020f1c03d8001078e0004443800b0026006c0038001008221c456988c9102a02843ea80db156a1b4c00481f1138e0f441f283e71566001450d862b0aea008c00e8a370cfa435c42240238002062200ec693002e21c488f8d17258230b40484005800202ec00282af0ba228f451b87431935006e000800d000e002c00d8a1b0aea18ac577801310e2232444386e115a6005c171801d146e19f46ec8025147a017c1aa90ef0f321ecc25b8ab50046296417a82f312ca277c43e8049104e03841cf884e803b001c0008a1b0aea18ac438888715a6007426780250cce00ac877911f258214a402d402b8002286c9b88a3c804b0004003800d0aea221c37084cf11c626043158aef033640543cc87a50f4e05740af90ef113a28f413c874317ed0076003800105c6005c50d8871110e017c1aa903903de05ba00dc00100162b4c00e8a370cfa15ec00980cf1192221c37085d500020b8c00b887101a603441aa8077011a28f400d87430d962ad200ec01300a6005c01f4013800e0004005888715a62af4312866d003a205400940159bd2338c01240138002001c443800b157a1894569866d003a1d3c4648aef0026286c2ba8407000200340038ad3157a286c0148a3d0aea19b431288870dc202940128505138e25a4471801510de26cc7ed82f505e61164225887d20721dec4a78103290214b427640298002001c006888717b625a40124013800e00340008aef110e002c55e862515a619b400e88c900262acc267840707ae27bc2c1858113e627c44858c9122c64b1c7f5889304f2200448a887504723b3419a8051024e3c5a009c00115de004c034850300290076000800715a62ad400486c0802b0004003800d15a62af43368625110e1b8451b857b004a3dac67188e31d4a203c6b282f3091e21d443c895512f6157c66a8ccb0819004e034878500d6005c171903902061ec4279876b0e7e047a005c5e700022b4c577800b15660f5c26780131436232444386e110262ad43698009002a28dc5bb8573137627cc5d483291fa61d844cc827704fa09ec3428a9711ce253402780630e1500560008007001a2b4c40980090da62ad400b800b099e2acc0098a1b002a232444386e101721a2c00e8a3d16fe01343a18ea301b2327c503848b090e15e44cc89a317d6295473d8761046a21f4054894f0d0213ac99392a4803b1a2c43890ef2582191402d400b8002004c00a88c915a6204c36980090002286c443800b146e) (ReplayFast.packedGroup 3 0x20445cd8aef1d122e0200ac001000e003c0058bb1157a004c51b800d1566286c004862b0aea221c569814900522a3c8b1829f07ba27144c789f10a65003e0008007001a002c50d80090c560014007940b00232dfc7ed896913ca209c1cb8871000a005c17184cd00ea01340f580d9254e1f82007c0070002003400488870016286c55e800f147a2f6c4b489e50031003e0038001157a00340098ab30016286c004862b0aea221c002907d284a2ad45cd8ad3222e00b43368dfd13be0bc417790050f461e8462284e91d5e2ab2006c007000a03d40008007001a004c369880d15a6221c3bc877b0ede2acc0058a1b0012)) (q (ReplayFast.packedGroup 2 0x440008009001e28dc33e80150026002c50d8575000a005c5cd80030baa010405b4003800e000400b8b9b002a15bc0028009001e28dc33e88710026002c50d862b000601e42f983ef127603f46a384cf18ca010401b4017800a00543d690ee802b0004009800f0016286c0048575000a2ec400a87b5101a) (ReplayFast.packedGroup 1 0x20f1c03d8001078e0004002801510e2000c0bb8ad28007001c0008015001a002c50d80090c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h84 h116 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1579,Z2274⟩,⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3976,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1745,Z2396⟩,⟨⟨Z496,Z3568,Z496,Z496⟩,⟨Z1275,(R Z4064 u32 32),Z1275,Z1275⟩,(R Z1903 u69 69),Z2557⟩,⟨⟨(R u6 Z635 6),Z3737,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1439,Z4134,Z1439,Z1439⟩,(R u57 Z2081 57),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z868 u20 20),Z3917,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1628,Z2330⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z3995,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2421⟩,⟨⟨Z527,Z3593,Z527,Z527⟩,⟨(R Z1321 u122 122),Z4081,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),Z2600⟩,⟨⟨(R u70 Z673 70),Z3782,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1491,Z4153,Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z923 u20 20),Z3935,(R Z923 u20 20),(R Z923 u20 20)⟩,(R u1 Z1656 1),Z2351⟩,⟨⟨Z424,Z3428,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4013,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1821 u44 44),Z2464⟩,⟨⟨Z565,Z3652,Z565,Z565⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4099 u32 32),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2649⟩,⟨⟨(R u7 Z706 7),Z3818,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,Z2201,Z2849⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3301 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z985 84),Z3955,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1710,Z2379⟩,⟨⟨Z460,Z3483,Z460,Z460⟩,⟨(R u120 Z1204 120),Z4031,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1852,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3703,Z599,Z599⟩,⟨(R u84 Z1409 84),Z4116,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R Z2035 u56 56),(R Z2721 u61 61)⟩,⟨⟨Z766,Z3874,Z766,Z766⟩,(R Z1555 u32 32),Z2258,(R u120 (R Z2910 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1584,Z2283⟩,⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3983,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2404⟩,⟨⟨Z506,Z3574,Z506,Z506⟩,⟨Z1283,Z4068,Z1283,Z1283⟩,(R u6 Z1914 6),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1451 u61 61),Z4139,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2122,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3921,Z880,Z880⟩,Z1635,Z2334⟩,⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2432⟩,⟨⟨Z535,Z3606,Z535,Z535⟩,⟨Z1328,Z4085,Z1328,Z1328⟩,(R u70 Z1951 70),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3789,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1505 u32 32),Z4159,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2169 u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u125 Z3241 125),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z929 84),Z3939,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u65 Z1673 65),Z2359⟩,⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4018,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1825 u44 44),Z2468⟩,⟨⟨Z570,Z3658,Z570,Z570⟩,⟨Z1385,Z4103,Z1385,Z1385⟩,(R u71 Z1997 71),(R (R Z2670 u20 20) u56 56)⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,(R (R Z2219 u105 105) u123 123),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3306,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z998 84),Z3960,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1720,Z2383⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4051,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨Z1413,Z4121,Z1413,Z1413⟩,(R u120 Z2045 120),(R u125 Z2728 125)⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,Z1563,Z2262,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3909,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1616,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3987,Z1057,Z1057⟩,Z1763,Z2412⟩,⟨⟨Z513,Z3579,Z513,Z513⟩,⟨(R Z1294 u58 58),Z4072,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1923 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3760,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u125 Z1458 125),Z4144,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3194 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3925,Z889,Z889⟩,Z1639,Z2339⟩,⟨⟨(R u1 Z383 1),Z3408,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,Z1799,Z2444⟩,⟨⟨(R Z553 u44 44),Z3620,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1345 u59 59),(R Z4090 u32 32),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3794,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1511,Z4166,Z1511,Z1511⟩,Z2185,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3262 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3944,Z937,Z937⟩,Z1694,Z2366⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4022,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2473⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,⟨(R (R Z1401 u20 20) u32 32),Z4107,(R (R Z1401 u20 20) u32 32),(R (R Z1401 u20 20) u32 32)⟩,(R u71 Z2003 71),Z2701⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2250,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3310 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R u84 Z1002 84) u116 116),Z3964,(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,Z1727,Z2387⟩,⟨⟨Z477,Z3517,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4055,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨Z1417,Z4125,Z1417,Z1417⟩,Z2059,Z2759⟩,⟨⟨Z781,Z3882,Z781,Z781⟩,Z1567,Z2266,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3155 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,(R Z3913 u32 32),Z850,Z850⟩,Z1623,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z3991,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2416⟩,⟨⟨Z522,Z3585,Z522,Z522⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4077 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1486,Z4148,Z1486,Z1486⟩,Z2154,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3211,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3929,Z913,Z913⟩,(R u1 Z1649 1),Z2343⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1805,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4094 u32 32),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1974 7),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z700 7),Z3803,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,(R (R Z2193 u44 44) u59 59),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3297,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z978 84),Z3951,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1701,Z2371⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4026,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,(R Z1848 u116 116),Z2484⟩,⟨⟨Z580,Z3691,Z580,Z580⟩,⟨Z1405,Z4112,Z1405,Z1405⟩,Z2013,Z2707⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,Z1549,Z2254,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1017,Z3969,Z1017,Z1017⟩,Z1736,Z2392⟩,⟨⟨Z484,Z3524,Z484,Z484⟩,⟨Z1270,Z4060,Z1270,Z1270⟩,Z1892,Z2547⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u84 Z1421 84),Z4130,(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u57 Z2074 57),Z2770⟩,⟨⟨Z789,Z3895,Z789,Z789⟩,Z1572,Z2270,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3104 u116 116) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3900,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1581,Z2275⟩,⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z3977,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1746,Z2398⟩,⟨⟨Z501,Z3569,Z501,Z501⟩,⟨Z1277,Z4065,Z1277,Z1277⟩,Z1905,Z2560⟩,⟨⟨(R u6 Z638 6),Z3739,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1440,Z4135,Z1440,Z1440⟩,(R u57 Z2083 57),(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3181 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨(R u84 Z873 84),Z3918,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1629,Z2331⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2425⟩,⟨⟨Z528,Z3595,Z528,Z528⟩,⟨Z1322,Z4082,Z1322,Z1322⟩,(R u70 Z1947 70),Z2601⟩,⟨⟨(R u70 Z674 70),Z3784,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1499,Z4155,Z1499,Z1499⟩,(R (R Z2166 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z925 84),Z3936,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u1 Z1658 1),Z2356⟩,⟨⟨Z425,Z3430,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4014,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1822,Z2465⟩,⟨⟨Z566,Z3653,Z566,Z566⟩,⟨Z1375,(R Z4100 u32 32),Z1375,Z1375⟩,(R u71 Z1991 71),Z2650⟩,⟨⟨(R u71 Z714 71),Z3820,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2203,Z2850⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3303,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z988 84),Z3957,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1715,Z2380⟩,⟨⟨Z463,Z3485,Z463,Z463⟩,⟨(R u120 (R u84 Z1207 84) 120),Z4048,(R u120 (R u84 Z1207 84) 120),(R u120 (R u84 Z1207 84) 120)⟩,Z1855,(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3706,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u84 Z1410 84),Z4117,(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z2038,(R Z2722 u61 61)⟩,⟨⟨Z768,Z3875,Z768,Z768⟩,(R Z1559 u32 32),Z2259,(R u120 (R Z2911 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3904,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1586,Z2287⟩,⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3984,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2409⟩,⟨⟨Z507,Z3575,Z507,Z507⟩,⟨(R Z1291 u58 58),Z4069,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1452 u61 61),Z4140,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2124,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3186 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z882 84),Z3922,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1636,Z2335⟩,⟨⟨(R u1 Z377 1),Z3386,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2433⟩,⟨⟨Z539,Z3610,Z539,Z539⟩,⟨Z1330,Z4087,Z1330,Z1330⟩,Z1952,(R Z2616 u59 59)⟩,⟨⟨Z682,Z3791,Z682,Z682⟩,⟨Z1508,Z4160,Z1508,Z1508⟩,Z2170,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u125 Z3251 125),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z931 84),Z3940,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u71 Z1152 71),(R Z4019 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2470⟩,⟨⟨Z571,Z3661,Z571,Z571⟩,⟨Z1391,Z4104,Z1391,Z1391⟩,(R u71 Z1999 71),(R (R Z2672 u20 20) u56 56)⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1530,(R (R Z2220 u105 105) u123 123),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3307 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R u84 Z999 84) u116 116),Z3961,(R (R u84 Z999 84) u116 116),(R (R u84 Z999 84) u116 116)⟩,Z1721,Z2384⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4052,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,⟨Z1414,Z4122,Z1414,Z1414⟩,(R u120 Z2049 120),(R Z2749 u113 113)⟩,⟨⟨Z775,Z3879,Z775,Z775⟩,Z1564,Z2263,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3910,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z3988,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,Z2413⟩,⟨⟨Z516,Z3581,Z516,Z516⟩,⟨(R Z1295 u58 58),Z4074,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u125 Z1469 125),Z4145,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R Z2141 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3198,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3926,Z896,Z896⟩,Z1640,Z2340⟩,⟨⟨(R u1 Z386 1),Z3412,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4004,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨(R Z1346 u59 59),(R Z4091 u32 32),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),Z2639⟩,⟨⟨(R u7 Z694 7),Z3795,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1512,Z4167,Z1512,Z1512⟩,Z2188,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z3292 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3947,Z939,Z939⟩,Z1695,Z2367⟩,⟨⟨Z448,Z3445,Z448,Z448⟩,⟨Z1158,Z4023,Z1158,Z1158⟩,Z1834,Z2479⟩,⟨⟨Z577,Z3675,Z577,Z577⟩,⟨Z1402,Z4108,Z1402,Z1402⟩,(R u71 Z2004 71),Z2703⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1545,Z2251,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3313,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R u84 Z1003 84) u116 116),Z3965,(R (R u84 Z1003 84) u116 116),(R (R u84 Z1003 84) u116 116)⟩,Z1730,Z2388⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨(R u57 Z1234 57),Z4056,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,Z2511⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨(R u84 Z1418 84),Z4126,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u57 Z2067 57),Z2760⟩,⟨⟨Z784,Z3883,Z784,Z784⟩,Z1569,Z2267,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,(R Z3914 u32 32),Z854,Z854⟩,Z1625,(R u125 Z2305 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z3992,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2418⟩,⟨⟨Z524,Z3586,Z524,Z524⟩,⟨(R (R Z1318 u89 89) u122 122),Z4078,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1487,Z4150,Z1487,Z1487⟩,Z2156,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3930,Z916,Z916⟩,(R u1 Z1650 1),Z2345⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1811,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z562,Z3642,Z562,Z562⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4095 u32 32),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1976 7),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3805,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,(R (R Z2194 u44 44) u59 59),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3298 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z979 84),Z3952,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1704,Z2372⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u120 Z1198 120),Z4027,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1849 u116 116),Z2485⟩,⟨⟨Z583,Z3696,Z583,Z583⟩,⟨(R u84 Z1406 84),Z4113,(R u84 Z1406 84),(R u84 Z1406 84)⟩,Z2016,Z2710⟩,⟨⟨Z746,Z3866,Z746,Z746⟩,Z1550,Z2255,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3973,Z1019,Z1019⟩,Z1741,Z2393⟩,⟨⟨Z490,Z3563,Z490,Z490⟩,⟨Z1271,Z4061,Z1271,Z1271⟩,(R Z1900 u69 69),Z2548⟩,⟨⟨(R Z630 u69 69),Z3724,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,(R u57 Z2076 57),Z2771⟩,⟨⟨Z790,Z3896,Z790,Z790⟩,Z1573,Z2271,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3132 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1582,Z2276⟩,⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,Z1748,Z2399⟩,⟨⟨Z503,Z3570,Z503,Z503⟩,⟨Z1280,Z4066,Z1280,Z1280⟩,(R u6 Z1909 6),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3741,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1442,Z4137,Z1442,Z1442⟩,Z2086,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z875 84),Z3919,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1630,Z2332⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2427⟩,⟨⟨Z530,Z3596,Z530,Z530⟩,⟨Z1323,Z4083,Z1323,Z1323⟩,(R u70 Z1949 70),Z2606⟩,⟨⟨(R u70 Z676 70),Z3786,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1500,Z4156,Z1500,Z1500⟩,(R (R Z2167 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨Z141,(R (R Z3237 u59 59) u61 61),Z141,Z141⟩,⟨(R u84 Z926 84),Z3937,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u1 Z1659 1),Z2357⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4016,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1823 u44 44),Z2466⟩,⟨⟨Z568,Z3654,Z568,Z568⟩,⟨Z1378,(R Z4101 u32 32),Z1378,Z1378⟩,(R u71 Z1993 71),Z2655⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2214,Z2858⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3304 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z991 84),Z3958,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1716,Z2381⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4049,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1860,(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1411,Z4118,Z1411,Z1411⟩,(R u120 Z2040 120),(R Z2725 u61 61)⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,Z1561,Z2260,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3142 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3907,Z814,Z814⟩,Z1614,Z2291⟩,⟨⟨(R u71 Z311 71),Z3337,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z3985,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1754,Z2410⟩,⟨⟨Z510,Z3577,Z510,Z510⟩,⟨(R Z1292 u58 58),Z4070,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3758,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1453 u61 61),Z4141,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2126,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3192 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z884 84),Z3923,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1637,Z2336⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2434⟩,⟨⟨(R Z549 u44 44),Z3611,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1334,Z4088,Z1334,Z1334⟩,Z1958,(R Z2618 u59 59)⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,⟨Z1509,Z4161,Z1509,Z1509⟩,Z2181,(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z189,(R u125 Z3253 125),Z189,Z189⟩,⟨(R u84 Z933 84),Z3942,(R u84 Z933 84),(R u84 Z933 84)⟩,(R (R Z1687 u105 105) u113 113),Z2361⟩,⟨⟨Z440,Z3439,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4020,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,Z2471⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,⟨(R (R Z1396 u20 20) u32 32),Z4105,(R (R Z1396 u20 20) u32 32),(R (R Z1396 u20 20) u32 32)⟩,(R u71 Z2000 71),(R (R Z2673 u20 20) u56 56)⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1531,(R Z2221 u123 123),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z3308 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R u84 Z1000 84) u116 116),Z3962,(R (R u84 Z1000 84) u116 116),(R (R u84 Z1000 84) u116 116)⟩,Z1722,Z2385⟩,⟨⟨Z473,Z3501,Z473,Z473⟩,⟨(R u57 Z1229 57),Z4053,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3713,Z613,Z613⟩,⟨(R u84 Z1415 84),Z4123,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u120 Z2051 120),Z2753⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,Z1565,Z2264,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3911,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1619,(R Z2300 u61 61)⟩,⟨⟨Z315,Z3353,Z315,Z315⟩,⟨(R u6 Z1065 6),(R Z3989 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,Z2414⟩,⟨⟨Z519,Z3582,Z519,Z519⟩,⟨Z1307,Z4075,Z1307,Z1307⟩,(R u6 Z1925 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨(R Z1475 u89 89),Z4146,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2142 u58 58),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3204,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3927,Z898,Z898⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨Z391,Z3413,Z391,Z391⟩,⟨(R u7 Z1124 7),Z4005,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1802,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z555,Z3633,Z555,Z555⟩,⟨(R Z1348 u59 59),(R Z4092 u32 32),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1971 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3797,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,(R (R Z2191 u44 44) u59 59),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z3295 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3948,Z942,Z942⟩,Z1696,Z2368⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u120 Z1193 120),Z4024,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1836,Z2482⟩,⟨⟨Z578,Z3689,Z578,Z578⟩,⟨(R u84 Z1403 84),Z4110,(R u84 Z1403 84),(R u84 Z1403 84)⟩,Z2005,Z2704⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1546,Z2252,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3317,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z3967,Z1004,Z1004⟩,Z1731,Z2389⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4057,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,Z2541⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,⟨(R u84 Z1419 84),Z4127,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u57 Z2070 57),Z2761⟩,⟨⟨Z786,Z3884,Z786,Z786⟩,Z1570,Z2268,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3915,Z863,Z863⟩,Z1626,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2419⟩,⟨⟨Z525,Z3589,Z525,Z525⟩,⟨(R (R Z1319 u89 89) u122 122),Z4079,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2595⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1488,Z4151,Z1488,Z1488⟩,Z2158,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u20 20),Z3933,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u1 Z1653 1),Z2346⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3425,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z4011,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1815,Z2462⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4096 u32 32),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1977 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3806,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1520,(R (R Z2195 u44 44) u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3299 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z980 84),(R Z3953 u32 32),(R u84 Z980 84),(R u84 Z980 84)⟩,Z1705,Z2374⟩,⟨⟨Z457,Z3479,Z457,Z457⟩,⟨(R u84 Z1200 84),Z4029,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R Z1850 u116 116),Z2486⟩,⟨⟨Z590,Z3697,Z590,Z590⟩,⟨Z1407,Z4114,Z1407,Z1407⟩,Z2022,Z2712⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,Z1552,Z2256,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3321,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3974,Z1022,Z1022⟩,Z1742,Z2394⟩,⟨⟨Z493,Z3564,Z493,Z493⟩,⟨Z1272,Z4062,Z1272,Z1272⟩,(R Z1901 u69 69),Z2553⟩,⟨⟨(R Z631 u69 69),Z3733,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1429,Z4132,Z1429,Z1429⟩,(R u57 Z2078 57),(R Z2776 u56 56)⟩,⟨⟨Z792,Z3897,Z792,Z792⟩,Z1576,Z2272,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1583,Z2281⟩,⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,Z1749,Z2401⟩,⟨⟨Z504,Z3572,Z504,Z504⟩,⟨Z1281,Z4067,Z1281,Z1281⟩,(R u6 Z1912 6),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1450 u61 61),Z4138,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2117,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3920,Z878,Z878⟩,Z1634,Z2333⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2430⟩,⟨⟨Z533,Z3602,Z533,Z533⟩,⟨Z1325,Z4084,Z1325,Z1325⟩,(R u70 Z1950 70),Z2613⟩,⟨⟨(R u70 Z677 70),Z3787,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1502 u32 32),Z4157,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2168 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u125 Z3239 125),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z928 84),Z3938,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u65 Z1670 65),Z2358⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4017,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1824 u44 44),Z2467⟩,⟨⟨Z569,Z3656,Z569,Z569⟩,⟨Z1379,Z4102,Z1379,Z1379⟩,(R u71 Z1994 71),Z2661⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,(R (R Z2217 u105 105) u123 123),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3305 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z994 84),Z3959,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1718,Z2382⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,⟨(R u57 Z1223 57),(R Z4050 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,⟨(R u84 Z1412 84),Z4120,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u120 Z2043 120),(R Z2726 u61 61)⟩,⟨⟨Z771,Z3877,Z771,Z771⟩,Z1562,Z2261,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1615,Z2294⟩,⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3986,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2411⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,⟨(R Z1293 u58 58),Z4071,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1921 6),Z2586⟩,⟨⟨(R u6 Z650 6),Z3759,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1454 u61 61),Z4142,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3193 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z886 84),Z3924,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1638,Z2337⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,Z1798,Z2435⟩,⟨⟨(R Z551 u44 44),Z3613,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1344 u59 59),Z4089,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3793,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1510,Z4165,Z1510,Z1510⟩,Z2183,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3257,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3943,Z935,Z935⟩,Z1693,Z2362⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4021,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,Z2472⟩,⟨⟨Z575,Z3665,Z575,Z575⟩,⟨(R (R Z1400 u20 20) u32 32),Z4106,(R (R Z1400 u20 20) u32 32),(R (R Z1400 u20 20) u32 32)⟩,(R u71 Z2002 71),Z2700⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1532,(R (R Z2222 u105 105) u123 123),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3309,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R u84 Z1001 84) u116 116),Z3963,(R (R u84 Z1001 84) u116 116),(R (R u84 Z1001 84) u116 116)⟩,Z1724,Z2386⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4054,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1879,(R u57 Z2505 57)⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,⟨(R u84 Z1416 84),Z4124,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u120 Z2054 120),Z2758⟩,⟨⟨Z778,Z3881,Z778,Z778⟩,Z1566,Z2265,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3912,Z845,Z845⟩,Z1621,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3359,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3990 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,Z2415⟩,⟨⟨Z521,Z3583,Z521,Z521⟩,⟨Z1312,Z4076,Z1312,Z1312⟩,Z1926,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3774,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1481,Z4147,Z1481,Z1481⟩,(R (R Z2143 u44 44) u58 58),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z3928,Z909,Z909⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4006,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,(R Z2459 u64 64)⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,⟨Z1365,(R Z4093 u32 32),Z1365,Z1365⟩,(R u7 Z1973 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3801,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,(R Z2192 u44 44),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3296,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3949,Z950,Z950⟩,Z1699,Z2369⟩,⟨⟨Z451,Z3456,Z451,Z451⟩,⟨(R u84 Z1194 84),Z4025,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R Z1846 u116 116),Z2483⟩,⟨⟨Z579,Z3690,Z579,Z579⟩,⟨Z1404,Z4111,Z1404,Z1404⟩,Z2011,Z2706⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1547,Z2253,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3318,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1013,Z3968,Z1013,Z1013⟩,Z1733,Z2390⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,⟨Z1269,Z4058,Z1269,Z1269⟩,Z1889,Z2545⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,⟨Z1420,Z4129,Z1420,Z1420⟩,(R u57 Z2072 57),Z2762⟩,⟨⟨Z787,Z3885,Z787,Z787⟩,Z1571,Z2269,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z866 u20 20),Z3916,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1627,Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3994,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2420⟩,⟨⟨Z526,Z3591,Z526,Z526⟩,⟨(R (R Z1320 u89 89) u122 122),Z4080,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2597⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1490,Z4152,Z1490,Z1490⟩,Z2161,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z921 u20 20),Z3934,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u1 Z1655 1),Z2348⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4012,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1820 u44 44),Z2463⟩,⟨⟨Z564,Z3651,Z564,Z564⟩,⟨(R Z1373 u123 123),(R Z4097 u32 32),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3817,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,(R Z2196 u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3300,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z982 84),(R Z3954 u32 32),(R u84 Z982 84),(R u84 Z982 84)⟩,Z1707,Z2377⟩,⟨⟨Z459,Z3481,Z459,Z459⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4030,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,(R Z1851 u116 116),Z2487⟩,⟨⟨Z596,Z3701,Z596,Z596⟩,⟨Z1408,Z4115,Z1408,Z1408⟩,(R Z2034 u56 56),Z2713⟩,⟨⟨(R Z760 u32 32),Z3873,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1553,Z2257,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3975,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,Z2395⟩,⟨⟨Z495,Z3566,Z495,Z495⟩,⟨Z1274,Z4063,Z1274,Z1274⟩,(R Z1902 u69 69),Z2554⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,⟨Z1431,Z4133,Z1431,Z1431⟩,(R u57 Z2080 57),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z795 1),Z3898,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1578,Z2273,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
