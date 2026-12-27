import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2467552 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1892567) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196298414) (lf 68725718605853)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 14227767313) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 125356540198966) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 66528037642341)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 1116994424628740264) (lf 17047535718) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 121510599237781) (lf 16980484269))) (node (node (node (lf 303109) (lf 141303956185305) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 15301910628) (lf 100616656707747) (lf 100616656707747)) (lf 1441185969377509408) (lf 139103053766861)) (node (node (lf 3422773267) (lf 3293449) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 12101532530700077023240) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 116561655005256) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 132506789404873)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 14967054551) (lf 140203907735759))) (node (node (node (lf 79790579942186610048679940) (lf 139104127525053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 12214255623) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530236715075) (lf 53332690034775)) (node (node (lf 83417800140907063963435012) (lf 3195157) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3391811) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 62128917192777) (lf 9150666052579048063144)) (node (node (lf 1335331) (lf 3539303) (lf 1335331) (lf 1335331)) (lf 4094074909) (lf 136903762026649) (lf 13577312604388730732592))) (node (node (node (lf 1679533) (lf 141304359002353) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 16107233392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (lf 5704933443) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 3506547) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 122610379350171) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 12214255621) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 68725987057741)) (node (node (lf 401425) (lf 3293443) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 14630469649) (lf 7315267629) (lf 7315267629)) (lf 8486430125394151096454) (lf 123709890961617)) (node (node (lf 10330428896601853558792) (lf 3244337) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608782372) (lf 138550679928886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 66527500738601)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399003) (lf 138555109113976) (lf 34638710399003) (lf 34638710399003)) (lf 120960776315028) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 8389615707) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 16107217008) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 128107132035269) (lf 59930162520133)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638307680295) (lf 125357748158536) (lf 34638307680295) (lf 34638307680295)) (lf 14966972619) (lf 128108608430249)) (node (node (lf 2214846493) (lf 3539297) (lf 2214846493) (lf 2214846493)) (lf 104466155389082) (lf 119311441764553) (lf 16040911023))) (node (node (node (lf 6198790635083801870468) (lf 139104060407996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 13422878792) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 1486237360290627659) (lf 129757741613220)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (lf 132505178595529) (lf 9150666052578913616040)) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 136903761928345) (lf 132507192074417))) (node (node (node (lf 647185) (lf 141304224751857) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 16912539772) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8412634141899923931268) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (lf 5839151123) (lf 68726792429613)) (node (node (lf 55528894341157) (lf 3162491) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 122060556427418) (lf 1007667)))) (node (node (node (node (lf 1335431) (lf 8121024568) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 13422862408) (lf 56628003282983) (lf 56628003282983)) (lf 4228259873) (lf 105180088500219139439820828)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 9445746397716005191888)) (node (node (lf 119307817394327) (lf 3424565) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 62129453998121)) (node (node (lf 10805829787) (lf 3539291) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 1761367) (lf 9298240007367613317292))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 2080773) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 123155503644696) (lf 4228243499) (lf 4228243499)) (lf 128106595131529) (lf 13134568226422340206660)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 138551887888456) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 136904835899593)) (node (node (lf 6509830173) (lf 3457381) (lf 6509830173) (lf 6509830173)) (lf 4094124061) (lf 136903762043081) (lf 1974385))) (node (node (node (lf 368657) (lf 141304358887647) (lf 368657) (lf 368657)) (node (lf 128104447385737) (lf 14362402902) (lf 128104447385737) (lf 128104447385737)) (lf 97926681079912863791333380) (lf 123710025195735)) (node (node (lf 99516339658901) (lf 3408153) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (lf 13758980291) (lf 57731273482279)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 136353804124246) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353741) (lf 15973843146)) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 9150562459341049888920) (lf 141303419347153))) (node (node (node (lf 1302673) (lf 1157564759124410608) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 11274616849) (lf 11611234467) (lf 11611234467)) (lf 1630279) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 3375401) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 10805813397) (lf 3375445) (lf 10805813397) (lf 10805813397)) (node (lf 101717107875993) (lf 126459138850916) (lf 101717107875993) (lf 101717107875993)) (lf 46734814781461) (lf 16175177957)) (node (node (lf 99517145063587) (lf 3375485) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 1810525) (lf 1666398938913718322)))) (node (node (node (node (lf 1597603) (lf 17249018041) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 14362386518) (lf 56628540137507) (lf 56628540137507)) (lf 11806195463340117327904) (lf 123709890977949)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 16643981329) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023300) (lf 9445746397715736690848)) (node (node (lf 119307817394325) (lf 3359031) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524836) (lf 131953878499386) (lf 103366442524836) (lf 103366442524836)) (lf 6375989319) (lf 136904835916005)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 1540282755446358038) (lf 16175194343))) (node (node (node (lf 1368199) (lf 1711436585126035516) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 11274616839) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 9298167940976811278492)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957943850287122169894) (lf 136349643374616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 10404368998033204142098) (lf 3473729) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819308727) (lf 123159530176596) (lf 12819308727) (lf 12819308727)) (lf 62127843434569) (lf 136905372803241)) (node (node (lf 725166411895472272) (lf 3408231) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860085) (lf 136904298930389) (lf 13577312605488510992464))) (node (node (node (lf 1286289) (lf 17114587327) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 15301927012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 140202833862863)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703085) (lf 17047027752) (lf 7583703085) (lf 7583703085)) (lf 14698537163) (lf 56631493189671)) (node (node (lf 2214830107) (lf 3424585) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 125358956118106) (lf 3825639449) (lf 3825639449)) (lf 8855446076609906966672) (lf 15973564586)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 104575551798932480008470554) (lf 9445818464107210014928))) (node (node (node (lf 1433735) (lf 1157563659344281824) (lf 1433735) (lf 1433735)) (node (lf 12550791339) (lf 12214255633) (lf 12550791339) (lf 12550791339)) (lf 56630151028807) (lf 1585320401457348640)) (node (node (lf 7895918115861830975622) (lf 3506473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 62129454243881)) (node (node (lf 14832345237) (lf 3490133) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280873) (lf 17047519332) (lf 136901614280873) (lf 136901614280873)) (lf 1531270608053633044) (lf 16980484325)) (node (node (lf 125906229436579) (lf 3473789) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866551) (lf 53332555816989) (lf 2039991))))) (node (node (node (node (node (lf 548883) (lf 1892535) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 10201636888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298398) (lf 53332555767885)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834773) (lf 126456051843126) (lf 33538661834773) (lf 33538661834773)) (lf 15906480325) (lf 62129454227529)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424628740248) (lf 136355548954736) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 119311307415701) (lf 139104396091621))) (node (node (node (lf 565253) (lf 141303956185273) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 15435874309) (lf 127004935774371) (lf 127004935774371)) (lf 1441184869865881632) (lf 139103053766813)) (node (node (lf 5570256915) (lf 3326217) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077006856) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 14966989007) (lf 132506789404841)) (node (node (lf 14966841503) (lf 3473761) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 14967038103) (lf 140203907735727))) (node (node (node (lf 79791760533807327459983364) (lf 140754468831452) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 12214919222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412128323) (lf 53332690034767)) (node (node (lf 83418980732527781374738436) (lf 3227925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 129757943210180)) (node (node (lf 102814874558611) (lf 3424579) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (lf 101553310987325458780586000) (lf 8855486620552901755048)) (node (node (lf 2617548835) (lf 3211625) (lf 2617548835) (lf 2617548835)) (lf 8389107765) (lf 136904298930377) (lf 132507192107241))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3244321) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 117659824472116) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 3825541145) (lf 17047437402) (lf 3825541145) (lf 3825541145)) (lf 5704933395) (lf 68727060930637)) (node (node (lf 29140078370853) (lf 3539315) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 121510733373595) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335429) (lf 991336) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 12214902838) (lf 30239321546787) (lf 30239321546787)) (lf 4228358193) (lf 68725987057693)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 8486466154191170060422) (lf 141302345474265)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608782356) (lf 17047142454) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 57731139051561)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (node (lf 33539064487963) (lf 17047683192) (lf 33539064487963) (lf 33539064487963)) (lf 118761551593620) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 8389615675) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 16643981317) (lf 127005875298467) (lf 127005875298467)) (lf 5570601027) (lf 139103322218701)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 114912455598217) (lf 59930430971973)) (node (node (lf 7969822190145161560200) (lf 3473723) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (lf 16040714443) (lf 136905372803301)) (node (node (lf 2214846489) (lf 3375461) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 136903762043093) (lf 17114718415))) (node (node (node (lf 7379382255801213173892) (lf 17249067247) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 14227767303) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 52232909938767)) (node (node (lf 99516339626131) (lf 3227927) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 119858042454056) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825655849) (lf 125358687682646) (lf 3825655849) (lf 3825655849)) (lf 132506252353743) (lf 16040960203)) (node (node (lf 2886000675) (lf 3375473) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 9150593986187843240136) (lf 141303419363537))) (node (node (node (lf 385055) (lf 141304224751841) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 2080775) (lf 102816082665643) (lf 102816082665643)) (lf 8412670170696942895236) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961229026295952) (lf 126455917625396) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7315529805) (lf 1908841)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974313) (lf 136354475212896) (lf 101717107974313) (lf 101717107974313)) (lf 6107586627) (lf 13429734148748914294828)) (node (node (lf 88253503491431971867082756) (lf 3187075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 999920078253801626) (lf 811091)))) (node (node (node (node (lf 1597575) (lf 8121024568) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 14227767301) (lf 56628540153895) (lf 56628540153895)) (lf 4094107681) (lf 123709890978005)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 101715094462601) (lf 3473717) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 5302214727) (lf 66527500509225)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 52232641470535) (lf 1957999))) (node (node (node (lf 581639) (lf 1711436586065690716) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 2080901) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97322144410151951708749891) (lf 9298167940976811344076)) (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 13134568226422340206628)) (node (node (lf 50031738740763) (lf 3375425) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 17047289928) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 6509830169) (lf 3506533) (lf 6509830169) (lf 6509830169)) (lf 8389107771) (lf 119311441666201) (lf 62129856946257))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 14630469639) (lf 101716705222793) (lf 101716705222793)) (lf 97926681115943859833552900) (lf 123710025195727)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 131952670539816) (lf 3288719401) (lf 3288719401)) (lf 14698520779) (lf 57731273252903)) (node (node (lf 981871590655615122) (lf 3342663) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 138552827412566) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353737) (lf 15973843114)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 9150593986187843141784) (lf 141303419314385))) (node (node (node (lf 1433745) (lf 1157564759124410592) (lf 1433745) (lf 1433745)) (node (lf 12550774955) (lf 11275477032) (lf 12550774955) (lf 12550774955)) (lf 47833655337027) (lf 53332689952801)) (node (node (lf 100615582834835) (lf 3408169) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 17047126068) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 12684894365) (lf 3391829) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 131956697071716) (lf 136901614297257) (lf 136901614297257)) (lf 51132995510293) (lf 16980517101)) (node (node (lf 125905424130211) (lf 3391869) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 53332555817045) (lf 2089209)))) (node (node (node (node (lf 873787397950718084) (lf 16712016089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 14630469637) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969646010416) (lf 121510733455565)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 16644186232) (lf 12685025453) (lf 12685025453)) (lf 12101424440460528091144) (lf 9445746396616225063072)) (node (node (lf 101715094446217) (lf 3408183) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442524820) (lf 136351925076026) (lf 103366442524820) (lf 103366442524820)) (lf 7449731143) (lf 128108608659657)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 1540278906820018198) (lf 17114734831))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 11275395112) (lf 57727649128457) (lf 57727649128457)) (lf 111063963566275) (lf 9298154428528259072156)) (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 10404369013426501156891) (lf 3506497) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819292327) (lf 125358553464916) (lf 12819292327) (lf 12819292327)) (lf 62128917192783) (lf 132506789159081)) (node (node (lf 1008894837821505680) (lf 3424615) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570860077) (lf 123709622493337) (lf 13577312605488510992432))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 15435874311) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703081) (lf 100067638165556) (lf 7583703081) (lf 7583703081)) (lf 14698504387) (lf 61029808136231)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 126458467762266) (lf 8120639541) (lf 8120639541)) (lf 8855446076609772716176) (lf 1941613)) (node (node (lf 55528088969251) (lf 3391859) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 104576584825608357357961242) (lf 9445818464107210014896))) (node (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 12550758563) (lf 12215001142) (lf 12550758563) (lf 12550758563)) (lf 56630687899719) (lf 1585320401457250336)) (node (node (lf 7896026202252887867526) (lf 3522857) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 66527500755017)) (node (node (lf 14832607389) (lf 3539285) (lf 14832607389) (lf 14832607389)) (node (lf 136901614280857) (lf 131956831289446) (lf 136901614280857) (lf 136901614280857)) (lf 12544200348022960848916) (lf 15906676941)) (node (node (lf 99517413531813) (lf 3506557) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 51133398294605) (lf 2089191))))) (node (node (node (node (node (lf 548899) (lf 1761463) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 68725987057749)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 84626873552489231146975240) (lf 3309867) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638464533) (lf 131953610063926) (lf 31339638464533) (lf 31339638464533)) (lf 15906611405) (lf 62129454227497)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424628641944) (lf 138554572243056) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 121510330671253) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 141303956054201) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 15436128358) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 123709890928845)) (node (node (lf 82814444134824463330082835) (lf 3178765) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3359035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 119860189937736) (lf 34638441930775) (lf 34638441930775)) (lf 16040730831) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 999917878962077846) (lf 17114718439))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 12483354682) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 50032947060803) (lf 129757943210148)) (node (node (lf 120407060603027) (lf 3457347) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 17047388244) (lf 31339772813353) (lf 31339772813353)) (lf 101553901283135817486237712) (lf 9150634525732254580904)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 8389107757) (lf 123709622395033) (lf 141303419363561))) (node (node (node (lf 253969) (lf 141304358969569) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (node (lf 8120639529) (lf 125359358771296) (lf 8120639529) (lf 8120639529)) (lf 6107619411) (lf 68727060930605)) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122610245001371) (lf 1007715)))) (node (node (node (node (lf 1597573) (lf 8121024568) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 4228358177) (lf 68725718556749)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 8486466157489772093574) (lf 141302345474257)) (node (node (lf 10330428900450345582600) (lf 3375413) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363446580124630417428) (lf 109963645616186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 66528037642313)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (node (lf 67624059232299) (lf 17047715964) (lf 67624059232299) (lf 67624059232299)) (lf 120960574849172) (lf 139104127590605))) (node (node (node (lf 73735) (lf 8255135803) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 16644087928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 139103322218653)) (node (node (lf 84672462880915) (lf 3293453) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 59930430971941)) (node (node (lf 1269787) (lf 3506491) (lf 1269787) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 131954818023496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14966972615) (lf 132506789388489)) (node (node (lf 6509830175) (lf 3391845) (lf 6509830175) (lf 6509830175)) (lf 4094124085) (lf 119311441764505) (lf 17114718383))) (node (node (node (lf 7379454313395251101828) (lf 17249067231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 14228185172) (lf 101716705222821) (lf 101716705222821)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 13893214411) (lf 1892455)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655833) (lf 126458199326806) (lf 3825655833) (lf 3825655833)) (lf 123709085556937) (lf 15906463915)) (node (node (lf 87650737709102135901454371) (lf 3408241) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 8265118743802991411352) (lf 141303419347177))) (node (node (node (lf 647199) (lf 141304224686305) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 2080903) (lf 11745468587) (lf 11745468587)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 84022336846697872777953286) (lf 3326245) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 62129454243941)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974297) (lf 138553498501216) (lf 101717107974297) (lf 101717107974297)) (lf 6107586579) (lf 13429788193594314162220)) (node (node (lf 88255274378863047984037892) (lf 3195259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228309039) (lf 120960977551514) (lf 811059)))) (node (node (node (node (lf 1335443) (lf 17249018089) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 14228168788) (lf 30239724199971) (lf 30239724199971)) (lf 4094042145) (lf 123709890977997)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 16107044881) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 9445746397716005191840)) (node (node (lf 119307280507017) (lf 3506485) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447573) (lf 125356808634426) (lf 103916265447573) (lf 103916265447573)) (lf 6375989323) (lf 108807751456828358694338600)) (node (node (lf 12819112095) (lf 3162463) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550600218) (lf 52232641372183) (lf 62129856897103))) (node (node (node (lf 1122439) (lf 1711436586065690684) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 1187975) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 126454038577176) (lf 7449468967) (lf 7449468967)) (lf 119311039013001) (lf 13134550210374361710628)) (node (node (lf 50031738707987) (lf 3408193) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 117661971955796) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 128108474212521)) (node (node (lf 87046200935750735069642768) (lf 3539301) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504365) (lf 136903762043033) (lf 62129856946225))) (node (node (node (lf 630829) (lf 17114718431) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 15033491552) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 140202833862875)) (node (node (lf 117110136316053) (lf 3490073) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703087) (lf 136350717116456) (lf 7583703087) (lf 7583703087)) (lf 120410416439491) (lf 61029808365639)) (node (node (lf 981886983952629915) (lf 3375433) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136281) (lf 17047404630) (lf 66524279136281) (lf 66524279136281)) (lf 8265082710607389065360) (lf 130857723052202)) (node (node (lf 93469629776035) (lf 3506545) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 1794139) (lf 141303419314353))) (node (node (node (lf 1695889) (lf 1157564759124345056) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 12080021521) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 53332555735073)) (node (node (lf 118209782161559) (lf 3424553) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 66528037642343)) (node (node (lf 14832378013) (lf 3424597) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (lf 1531274456545771588) (lf 16175177933)) (node (node (lf 99517413499043) (lf 3416479) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 53332555817037) (lf 2040039)))) (node (node (node (node (lf 73733) (lf 16712016057) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 15033475168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969646010400) (lf 139103053766869)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 2080785) (lf 15906250925) (lf 15906250925)) (lf 99135754491495030974873608) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3424567) (lf 119309428007061) (lf 119309428007061)) (node (lf 101167217803412) (lf 138550948364346) (lf 101167217803412) (lf 101167217803412)) (lf 7449862223) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 1540282755446259734) (lf 16175194319))) (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 12080021511) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 46732801155093) (lf 3424531) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 17046896664) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 87421711769747) (lf 3522881) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292311) (lf 126458065109076) (lf 12819292311) (lf 12819292311)) (lf 53331750395977) (lf 136904835670185)) (node (node (lf 1008894837821472912) (lf 3457383) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570860061) (lf 136903762026697) (lf 13577312605488510795824))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 15436144742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 7822230218758660702340) (lf 3244315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494582086001678942224) (lf 102266661453876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 13208364209916567371846)) (node (node (lf 6241361947) (lf 3490121) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 131956025983066) (lf 31339638497305) (lf 31339638497305)) (lf 5839167571) (lf 68727060930661)) (node (node (lf 29140078338083) (lf 3424627) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022429913260) (lf 104576584816600607743361050) (lf 8892402629997261095088))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 1585320401323032608)) (node (node (lf 7896026205551489900678) (lf 3162411) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 66527500754985)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 136354877866086) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545656852) (lf 15906676909)) (node (node (lf 125905692598437) (lf 3539325) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 68725718605909) (lf 2089175))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1144050660230742198) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019320927797406) (lf 53332555767837)) (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 127008023060679) (lf 141302345490593)) (node (node (lf 10330428900450345598996) (lf 3457327) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 136351656640566) (lf 33538661720085) (lf 33538661720085)) (lf 8707854109071898132676) (lf 66527500738633)) (node (node (lf 6375612447) (lf 3539287) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 17047617648) (lf 1531963) (lf 1531963)) (lf 120960776315076) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 1153058409375531192) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 16107044869) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 119311039013061) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772698647) (lf 123158724870216) (lf 31339772698647) (lf 31339772698647)) (lf 13893198023) (lf 136904835915945)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 123709622509781) (lf 16040911055))) (node (node (node (lf 110512261243017) (lf 140754468700348) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 13422362631) (lf 92919941079177) (lf 92919941079177)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3162391) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (lf 1486230763086635074) (lf 127558718357668)) (node (node (lf 120409073885339) (lf 3490115) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (lf 123709085573321) (lf 9150666052579047833768)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 8389107741) (lf 136904298930329) (lf 132507192074449))) (node (node (node (lf 385041) (lf 141304358904033) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 16912449543) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7822338331541218279556) (lf 8265145767599913156766)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 797232803100295312) (lf 123157382692916) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436448837) (lf 16040927463)) (node (node (lf 6241624093) (lf 3260747) (lf 6241624093) (lf 6241624093)) (node (lf 8120639513) (lf 126458870415456) (lf 8120639513) (lf 8120639513)) (lf 5839151171) (lf 68726792429645)) (node (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 4228341815) (lf 122060556427466) (lf 1007699)))) (node (node (node (node (lf 1204359) (lf 991288) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 13422362629) (lf 30239724216359) (lf 30239724216359)) (lf 4228325409) (lf 68725718556701)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 8486466157489704943750) (lf 141302345375905)) (node (node (lf 84122774184073) (lf 3391797) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 66528037642281)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 94902964506261946789871642) (lf 990910679573102740) (lf 139104127590573))) (node (node (node (lf 188423) (lf 1702428837122097210) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 16912523388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 119856968712216) (lf 7449485359) (lf 7449485359)) (lf 119310502109321) (lf 59930162274341)) (node (node (lf 32437673631771) (lf 3522875) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579666835947558) (lf 136352864600136) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 132506789388457)) (node (node (lf 2214830105) (lf 3424613) (lf 2214830105) (lf 2214830105)) (lf 4094124077) (lf 136904298930391) (lf 9372026984762097385646))) (node (node (node (lf 237585) (lf 17249067199) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 14362001415) (lf 128104984289445) (lf 128104984289445)) (lf 97926090784102505085681668) (lf 12913153249393756454942)) (node (node (lf 117110136283283) (lf 3375385) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 57731273482311)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639543) (lf 131955757547606) (lf 8120639543) (lf 8120639543)) (lf 132505178579145) (lf 16040681643)) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 9150593986187843240088) (lf 132507057856721))) (node (node (node (lf 9961593105864873607174) (lf 141303956250849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172896167501956) (lf 53332690051153)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 17047486560) (lf 136901614297269) (lf 136901614297269)) (lf 1744981) (lf 13429788191944442740780)) (node (node (lf 95119098552483) (lf 3219847) (lf 95119098552483) (lf 95119098552483)) (lf 4228309023) (lf 122060489179290) (lf 679987)))) (node (node (node (node (lf 1597587) (lf 17249018073) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 14362001413) (lf 56628003266595) (lf 56628003266595)) (lf 3825606689) (lf 139103322218715)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 16107315312) (lf 15906218155) (lf 15906218155)) (lf 44535120437257) (lf 9445746397716005126304)) (node (node (lf 119309428007063) (lf 3522869) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 132506789404901)) (node (node (lf 14966595743) (lf 3211615) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 1540282755446358086) (lf 62129856897071))) (node (node (node (lf 1237127) (lf 1711436586065559612) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 10201653272) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 9298167940976811344028)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 10404224882845128286226) (lf 3440961) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (lf 53331750412361) (lf 136905372803273)) (node (node (lf 123705863938201) (lf 3359079) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504349) (lf 123709622493385) (lf 62129722499121))) (node (node (node (lf 9887797121271134814212) (lf 17114718399) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160329) (lf 15301640199) (lf 128105521160329) (lf 128105521160329)) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703017) (lf 138549740404776) (lf 3288703017) (lf 3288703017)) (lf 13893198019) (lf 61029808365607)) (node (node (lf 1286173) (lf 3408201) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 123159932829786) (lf 3825639465) (lf 3825639465)) (lf 8855378520966094717072) (lf 15839346858)) (node (node (lf 1351717) (lf 3539313) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 141303419117745))) (node (node (node (lf 1302663) (lf 1157564758855909600) (lf 1302663) (lf 1302663)) (node (lf 11745452195) (lf 12080783412) (lf 11745452195) (lf 11745452195)) (lf 47834058006599) (lf 1585320401457348688)) (node (node (lf 118208171532435) (lf 3457321) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (lf 14832738507) (lf 62129454243913)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (node (lf 101716973658265) (lf 138553766936676) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456545771540) (lf 16175177901)) (node (node (lf 125905692565667) (lf 3441021) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 68725987057755) (lf 2040023)))) (node (node (node (node (lf 172037) (lf 16711884985) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969645944864) (lf 121510733455517)) (node (node (lf 3422740499) (lf 3227913) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 2080913) (lf 12684992677) (lf 12684992677)) (lf 12101532526851584983048) (lf 6778806339)) (node (node (lf 101715631349897) (lf 3473719) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366241058964) (lf 17047175226) (lf 103366241058964) (lf 103366241058964)) (lf 14027448523) (lf 136905372803303)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 12617996332616565440534) (lf 16175194287))) (node (node (node (lf 40134926082057) (lf 141304224522429) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 12080701492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734143692867) (lf 1826911)) (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (lf 62128917192781) (lf 9150666052579048063176)) (node (node (lf 1008894837687255184) (lf 3506535) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094074925) (lf 119311307448473) (lf 13577312605488242360368))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 16107044871) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3539273) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 136354072559706) (lf 66524279119913) (lf 66524279119913)) (lf 6107603027) (lf 62129722662989)) (node (node (lf 55528357404707) (lf 3473779) (lf 55528357404707) (lf 55528357404707)) (lf 1135011022429913244) (lf 122610379350219) (lf 9445818464107209818288))) (node (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 13422960712) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 123710025212121)) (node (node (lf 7896026205551422750854) (lf 3195179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 57731273269289)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 138553901154406) (lf 833265998702641304) (lf 833265998702641304)) (lf 121510599237829) (lf 16980484301)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 68725718605901) (lf 2089143))))))
set_option maxRecDepth 524288 in
private def p2467552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90a663c0e7036616645f5c97d1132267433c4be9817a33f44b9888f133e2a1e0d9867895071fcc54d489581c22a0c543863f0be2023c0468cc714ee225454d8be9015e02f45378ced0255225654185f10c7e331c53b80e1150e157444a8beb14dd225653b808f011a0164500889501e60dd406f812a912b03845418a870aba023c0468071146a29ec07f82ed014e04ac1a0837d14e634244908895130a1662684c33304261fd45494cc7811e02340388a351a16331c54d87f901fa0dec0954cc781c22a1c2ae8093011e02340388a350b3225f444c89710aea10f466380fd02560d041bb8d0c998f10f407c801701e629bc6878cc714fe112c547831d03fe29cc1b48d08998f024c0468075146a130425c86eb091e331c4084d0f812602341a0836b1a1b204453986eb0e26130453f40f9811e02340388a3501f203fc1b6812a9a17038454380af17d315745f44d098e262042683c0e70b3133fe67f830a9a0b0b6c3dd4d038ff229ea680c55d0ae933fe64a890c99fb15742bb4cfb8c2e211a67cc861108924f64308842912f225c49e4cf785ea0cc2448c891135d33d62a087b899e715043e04cf18dde202a677c47b0dc133b61a0880e99d711243584ce98ace21f2673c0e719cb0f9c1984ce38eb62122670c2130dc1337e2b08563178933760858919923227fc4674cdb835e02e408348ef800e23bc43fc9ef10fd229e453806e8517039c2cd428785160a1c2114a17942e12625dfc47b0a821ee44e589ff177d3366176833099af06b41f7842099ab0de41314cd381720c2a623c0bd188d33461d6841c999f160418f4ccd8abe17cc2ba48a5914a015a665c55d199302f42bb4cc78e520da45394cc588961ac2661c2f310f92f2e61886b090fb21f45e54cc188f6165a65fc9fb186615da65ec3c3106d32ee05e830a9973112c35889b10ae925864f5896087bf10dc27a846c87bb0f7c02e83dc996f211c422863118b532d627f84fb0d8532ce60384dc996314042334caf96ca16bc5a54cad8a0211b2655cb330e162de2654c6c71441329e1ae803f021932965aa85ab16892f663118bd89933171434c490f9932243a651c35b101d32863f182c10fb1327e447899f0cf1256e4e9895a993b1d6c3614c9b853e018a644c6eb0e621c946444c93992628aa64cc9f511e526064f38980992f2f742cb4c9593fe25f2649c7f31461324614f831c991f0b6c1224c8d983626aa645c6eb0e3e1cac644cc891445320e0d38128941328245158367190532266118a1e990f1dcc4214c8588f61b72641ca09101e28aa1b0c361101d32060ff872f18ff1dc43624c3f8b0a0c7a4cac9eb132922ee011801f187d2236037888d117531f62a0867a942f26dc4ff89549413282450b4c7b92e627d44cf4c798fde15e263bc3d1109131d60a783a898e71e1403148fb912e23ea47ac9e711e931c6635883698df30c460b4c23804600846114c6d88c61b0a62dc78918b531ae448891098d322444ba4a0981ce1fe45044c678d3a1b72632c69d0dc1318e4d688f298c3142c2634c5f926a31764fa890e935b27d44d64c5b8f16018a46ac9a711a9316623186c698af117c2c34c55923227fc49948d993d62362629c1a3080d236e4f788da98a31d743768c14989f0f441d14c4d8046007c6234c4b83fe1cd43624c4988ca018a623c55d0af123de1d988369127224c47b4c4589b217ba621c4590b0d31063c78062987f18142be4a178fee285a61ec9f513e530ee5e0890c98731bbc4084c3789b617ba61ac6130bd1245e44b8916986722544bc4c318af226c64d889d312ed30be4bc8c2d934e2452615c957185327d44b94c2797ea244a443c887027130962fb883698471a7435a4925913224924aec89512b930863bc8844983f11fc2cb851d0db9240e2b2864b08fe165a443c8df110e240c1334c1d85de0ee41844c1b93fe26da60cc50100c5305e22586b4982b1a743594c0789ee301a609c6c70d8a140c3c3806298231b1c362850308cd303e13d8758981b13e42f64c0b86861bb43f282db0426079c36f8c09847e26dc4ff88f0980f13e44214c0581d603a45d84c03923e30064e989bc97ff02bc2bb4bfb97f62dba5fec1d70d912fee3f987ff16d62e7c57f4bf98746068c2f44bf7829e17a25fac89313612fce073833097e31f9c225857497df084c1974bed9562039c5f5c0bd17d316642bb8bdd97ba25f25f3c5050ea12f96425884497c70d3c4064be1911e243c1854bdf816e15da5eec89912e12f6e36486c30e66080a5e1c00703d22f0a5ecc62100c52f5e1fd83a897ab0f545de4bd38ea61d6415184f900c52f4616481d4979f0d6c5d448b38f5a1d4a453c8b31103015c44088a6979b21f405b8bcb90f6001a5e4c4db0ead2f1e05b80bf178b001c5e1c05710f627ac4524bc193fe24625dfc9b70db92ef63c0877f00c52eee26c8bb98cc6179a5dbc75d176b0f0c41a4bb38906135421d4bb18432086c5d7c00700de21fc4f788b2975b22cc0374891912227da5d5c4370ea12ea637a880c974f1c044064ba581aa162a5d1cb9d17432c145cfc34f101d2e76407834f16062e6e37a880a973307fc3634b9397222e4c1a781ff172f0d945604b95967a1bd459f4b9386820c645c8c34f06b62b6a5c7cb8f16ea2df43768b82971f2e3c5b886f516e52e3e377870116f5) (ReplayFast.packedGroup 6 0x37261be8dce99630df46e443558de60d52077c02f01dd0b7604482dc836b021c0da40c3803e030a0f6c02103d903b601780ec843b00c410e448180661202228c02308a1113e011844e88a7008c22945438116150a021c01d0085010600e80408a8b022c2a24045803a0112060c01f0181081e1498206995b0244709455b805632c22acc02b1959123e01d848e891700ec245448d80761232244c03b091111ae015846a809b00d402640938126156a2aac0930aa9155e049855885d7024c2ab40d9804e036206ec02701b9036e01380da81bf009c06f42e781220b9a0dcc09105d5023e04781b8837b023c0de4049806a01220dfc08f037d012e01a804a81fb00dc07e40fb806e03ea118c039046103fe01b80fe88cf00ac23342e981220ba20ddc08f037508be01c822e846700e4119422d807208b2236c02b08d911a6015846888df00ac237420580520812101c029040537360138dcc87bf00ac1ef487b8d3a1a8c352800703da21ec4f588e683d71fb417b81eb0d65384e14882e89c231dec3624e0f83660d6420e4e0d82f618f4705c06107c5382626c85e69c0f13643ab4e0589b21d42701c7db0a4a1f8a700c707101537fe26c87a70ea137f626c85329bf70d1c5f94df9808e04aa6fbc74d0bd924464f389109beb11843654df38ef61d4427a86c29be306741d14def8eea1ddc0314ded977a21126f5c273074122c6458806e9bd311ec6db4de78a021b226f2c60b1bc70f2c41b42b7856e0ad41974de181720f2c1854ddf84e60a92456c057133222b26eec7eb0d61376e2fb8b369bb31f6c27f87e09baf0b4413149d193a2274c4d14dd5906e30f44bf487f90fe001a4a6c9e51299374e15682ab065d3746057830a929727bc4a54dcf8e7a17244134dcd815205ac06f420783a2081a6e5c0470241372602385c90251371e41485f71065371614983a09b87086435286de9b83134c2f34dbf84f60e826dec1a70cf536de6db86dc9b771d746d94d378f7226de69b89b6937b274c3c989bd0dc536e62b28b369b6f1fac2cd4db58aa61f826d9c7bb106a36c661e89cc9b5f11843614dad87520e840b68bd298e701bc458889a8f0f1e1c639495193d625426d5c7051a0936a630e88471a9f17a42f382a302da301c03144039a9e0a2a200c40300fa10026d3c6fb10153696318862f00c5368e315862d00c53686323867b0a1a165a6cfc05f00c20f6a6cec31d063205dc06d4c11982200ac3634cb98d3a32e26cdc34b05ea36661f3832e93b7276c3f84d9785c61e8c3f04d9585de0bb457a4d938b5616226c4c1e71b120d526c8ca650105363e3f98d8d8ffa2d426c5c16d0bd922c64f588b09b13309c1844c8d8dba32343584d87804e05dc62d4bdd8fe22f742cb4d85804e00ac2c64d838ff62a7a45bc06f01da22dc4e488cc9b030bbc1844d7f8aea26c435a4d7d9ac6165a615c6ed0896126461585749af71d843594d7985b61f026bbc6ed0d6135d616d87be9ae71d7422588331ae331a42ba497593ce25d26b7c7031066224435949af93ce26ba469c9e711a5348634e86f31a4135b64fb895993ce2562491c93f124535ae1e1830a9ad31f9c65e4cc58d3a1d74662488f93721d744474d6788f635962cb86dd1ac730044c14d618e02202a4f9c9f513e632f26afc9d313a1357637b8d5b88f635662a084989aaf1fd43d74d558aca190444c4d539a86165a616c72d18d925e64bc8c2d061535461b388109a9f04741984d4d875621126a5c71d0d8535261988c05065d22d645a806e9a8b1e6c42e4d399a1a2a6a676c78319f12a5e2a08a83836619f253fc67d134b269c4d2466b84f60ea207cc75d0d61016633580591505016e3ad86c480b3016c69c8d45152e016468e8d11101e29fc53785bf069e0d9c6768a7b14de03cc06a80f890ab21543a84d458cd621346a248f7905623da6a3c82b19793516335809301221fcc54d879b1a7e1f826a1cc95133935063f4832e9a7f1bac405488f911e27cc419466b9a72016403a80710cd2184c3354ce18d3a338269ec83703ce34ee4fe8917061134e63fe8a9e9a6f27fc4e54d358f5e1d42699c0d5025534c64078a9a9a5f23ec1224d2d878634ae33c88371a5330f44cf4d2785da0c2233fc0af0cfd349647a89a09a47033c18f4d15870203541c2467f887a162a1aac1e71829016602c867f06aa345454b4d2183ce1ad268acd210dd6202c68a4d218ee6024c048808d1a421e643f18a9310d22a6c405880f19e21bf41a0835b151e29cc53b81ff04c5348604980910fc220ec3ee43558cfe0d544028a7a86ab0d5468a4d1f8e321eba243c575183625c21aacd1d14fe2e6c1aa848715250d56049808d1016203c3758355097e16cc5374d1d8e1a202a68dc0bd0619346610986de9a2f150433b4d158fee2a6a48ec9e7123926ee4f389ba9a27079c1848c27182d016e6518a7680b319fc02d80590c7a194431d467f80ea01c4689867f0cd1344e3f987ff193f2a6c5cf8a7a92fb0d24407489988f615042cb897d1132267433b411d930a269c4904117823a045c0564bdd92fe27d44ed4973993e25ca44ac55d08f6112c2cb8bdd0ae919fe33f889499db023c046834106ce04a453748959a1a2a6c44a808f011a34445378ced025134461b3880e9a1f0eac41b4c97992e33f2686c7f3153d342e1098d0985b6)) (q (ReplayFast.packedGroup 6 0x1de46598da5108538f62b6856b02662eba659c78f108a0a7c14a86c90ea61d5c22e852b196525464a88e6b171a399c71e4e7390162d7a733ce3716de2d545a2855d1cce39c63bc8843108a1b0c2808e6f82f618d2736c885119939ae4a88e3d171a38dc5b78b5516c6159454f8a331cce39a63bc86c51086211414f8da49ccf1cac38c8731170e2e04599847b0b2e32544ce8d170ef217c44214e6585b60d5c20d4e638ff22bea71ece611c7a2bba730cb8b1cbf392456c4e5985b633ca4a8c95116f1395e3fc8b0092a30e1c4a88e571cb2328c5c54e579c6e2d5472b8b629cbb030c44288c49caf395c5794e5b826a2f1272bcad91ca2391c72d8b8d0aca395c3188d0d146636945088bbd121a211449f82950bae130c3ab4e5b8be22e3472bca1106ae0eb462e8843126a1dcc20d8e5585b62e1a723c7f91c470f9c58549538116021c33d495192a2254c5618add0fe6392458d496791be259c263495392a61fcc7238e571c4619045a88e491591390e5b28b4b0c822d624a9c953105a2b2c57287f31ca9254e3f98e4312a62b1c5708e491681254e4a98b511592392457149539c46254c72ccabf1c822bba4a9c9531caf2b2c72ace4916bd254e4a98ca315a9254e72489529c472b345b58e4915cd124e16d89ee89031144003894e885f10bc28685770aea02dc24984e70901254658f89511c45390e5ba8acf1c86203a4a8ce5112a22bca728c82d16c525465a28e5116f11206228894912a221f435284809ca32d8c56c8e3710122d544a98b6e9c8b1d6c42149538abe17cc728897f133e165c33b8c9306ae022c286803303ce157c72a869f0d42254c4b8897b127e245c2ed85d71b0204c409a84e11c89254e350869f0d3a00cc2ba8cfd089602dc4a94e558abe394e17787f1122e2842728cc5d1421254e240800712a5393e3018e4d889a15d2725ce39101d39261af880e9c8f2b9c572864115c5388e5c58e23101539161da8bc49c870d7c5748e418e12202a71fc5650b3138f64078e3b86ca0d6c55f4e399c720d4c1af8ada9c732afc1a48ac094230eb45084e3796de2d543208b629c6b0bd41974e3384da1d52718cb6b0bee2d7a291c5230a5a12fa717c3e70766106a716c27b1b5938ae29f853b114d38a625384ad0fb9389e073859c9c4b2dbc2fb8b629c472de43848ad89c431e1c03184650d91387e16382cb03a9387613d8def0ea5386e6f787509c3302042948759140209f270bc7091025385629685290875384e0d080fc9b1314b42474ce1833a0542656cb7915b22e046708b0a94db14c43d78a6980fa19a2532c029004e0c72530c07b00ee19a252ec7c50f9a1d4252cc82b163d29563f387e90b32294608e8332949b1c143878b74809b02340264a4994922b041a68aa094930d8c1a58aa4948b2abc0738afc943b162c0bc858680b3016430d8a1c948720a44158b12947f0a443a94a3b886e116451a4a19802a286251bc3b910561d745148c6b106928d63a88a010f2127d60e889f4945f1c3c4064a2983ce307250ec5df0c3e28040314a19819e285618e831b053e0812508c2ef06ae079c1844a0d87ce0d2c20d4a0588ba280e26d843a94031d4414b875893ff06cc1b1842293eb0a4c10149ef85ea0f9c1a58213065e27b662a841a93d70d2c10982431a0e010a4f4c1e5182927464e887c083d70bb40f549e78de6362200dca290035279650c89e693c728544f249e19416278a4efca2f13c1277650e89de93b728b44ee49d99466276a4e9ca1113b1272650389d2934f280c4e44999944a269a4c7ca211331262e502898e926328344c54035940224c2012c0250069081e014820681070aec656404d804a0132024c0250091012e012804a808702140214041810a0102022c0850089010e0168042808300b40204045805a0112009c013010500460088082801f003c041401b94c2006a4f3ca5100352796526801a93c7290c00d49e194d2006a4efca5500352776532801a93b729b400d49d99492006a4e9ca3f0035272651b801a934f297400d499994b2006a4c7ca3b0035262e522801a926328d400d407980f2006a03bc077003500ee01d801a807300e400d4035806a006a03dc07b003500de01b801a80af24c402b40079262001a476c93111d9228e49888a280df2664037488993322222450c9991141222e4e4888a910b272444249679392259a441c9e5110523a64f288e89197279446548c393ca230a44fc9e5113d20be4f7882e92c727bc4b148ff93de23fa460c9ef1181250e4f5894291fb27ac47e48c793d6231a483c9e7120d22be4f388ae814b279c052498993ea276a45cc9f5117107364fa81cc930b27d44c5492793ea249a472c9ff11c924fe4ff8988925f24fc49748d7927e235a455c9a71155251e4d3898e928b269c4c2443393a610ca15cc9d3057120be4f6882e928727a441747f193c61fc24a0c9e10fe1241e4ee87f091cb27643f848bd93be1fc2219c945086522e64a08432915f250c21948ab928e10ca15cc9070571073647281cc814b22f4052406f917201ba02bc8af00ad22a64548056911722ac02b40079116001a444c889000d221644280069107220c0034d138e16344a6b7c75d1add323634e8c8c99731bc465c4c05805e30125d8c0311761373e4078b6a998b1bdc662487b804221ea66dc35919b5) (q (ReplayFast.packedGroup 6 0x32ea797c7f914f13cb6635830a9e57118c2c54f298ace165a793cd471a5219da715c08b1c553c964e2876a9e4732544aa4f218fea3c7e3fc8b029e3b0ee46a38de5106a18243b488a49d8b0d647624f1b8aba165a78cc0f50b6a04a278bc7511076179a641c0e119053c5649f899c876f0d741db83b5110139961d68e649e27150474c4f118b7a3b9a787cef50bd13bf677e85e69e1b1dc43614f0b852a1d4a784c6c91e0f27d43ab4f0593ea1b12781c53f0ced3c061d68e0e9dfb06742f64ef582d602a406c4ef385de0eb470783931dbb249c49a4edb900a2902767c7791091334e1d68392876f0bbc1db8cd29d8b0bbc7674ec3808212820c4c18915e50a161dd8835050a0e426edc76913d129de066817c898b13cc2aa449b876606cc20e444394ee003c009801113910626221818915b2126c56c83b91c4a351c4f88925070e29641778ec516c60e4c09881351bb627ec4d2893f13ee24445b78d81076a0c2c0ec880f17162a0c5438a9d14d628c406187f7117e23145aa887d1116159426285d69d3b2ccc68b8b869bb73b6c5b74d938c0a376a541c7f71c6d114e44088a9129a114a4c9c17502551aae270867683132b640c4849b868a0d7c58587f91715062676e8ad9153a28c45b785d505de110c1dc838714b2126c74e880f17161aac4868917178224944fe83930722351c41a82850c12222c46f809d06623b0204ec189013a04e2355cb45101e2e2c1c38a591d3a2a7451882ef077236041da830b145207645bc899313ee27c44fd891d12b224944d2839307222a0c3558ef49507026406187f9117e2c2c46c8331031204e24c9c3b905de0c2c057838714b23a7454e8a6b1462351c2f886091b2616242c68b550b8216f421e8abd166602c401f8ee50ace11cc4c983b5115a24146c081d905de0e4c1c88ef31dbd1aae30480af168a1aac2de8b330a7a2a0a355c58b087a118c599803f0a7a3bf224dc80f1d85114e77f8bad0a6e11dc24d859709421aac2158452893714dc23b849a9dff063c3238bac9dfb128c37f8eca9df71a7437986b4932724a44ac8981093619bc2cb42b18562099a308c6111116264a77cc01113153bde00889da9deb22b477a4e9d85de0ee474e4ef59dbe2414779c06b04cd3bc64078a629d3b37944fb89f11222249474e4eef93f6269433c4eed838a0a0c1334eeb8a6e19ea504c01f003a28240844ee989a61552773c4630b0d3b966c083b503b22f12771c569013a1662770c45d0b0d3b7e17783b50616222c04c88df027137466e885889dbb110c5b78ad91db70d5c3028d4713ee24444ba8a9d14d628c417783b9070e29644078d811d420ed41858a291716075c0ec80b716f21fdc5aa855d1a02241c21e842d0d8e21f439888a51db3111c5994bdf91b222922b1c56317bd3b4660088bc9cbf1a74689444388862bca72ac847108a1e3c5ec444396de110c5c645619d1633242b0856310fd074e0e9827c9b5303a443e495191e608fa221cda905de254422187e715b2397c55e835d017a3b4448a8c5d186624d466485f1108e210c1d587731caa27fa768c30b061a0eac0f38c2116f1397e56c87e70fca397c5c5835714662a7c1d68101153a29ac51882ef070e3b4424887f517023b4c5bc81e714221bcc4f38913122a1d6c5fa88931866210c35a85f117b21134222827f0aee3b5e05f80b7114a22a443e8ed5913e083402182409da730843bc873110861b1414f8bd89da328cc54f856f1666344c5bc8c210ef2367c4218bd9052a0a7c5e484670d91110e56c835708853b3e1d68eb088873b1456c8e4917162a745358a310baa0eb43fb8b550ff22c2c2218d8103ae3b3c5088b789d9f2c2c7648ecd8ef21b12765c7f517013b263958719170e124c5c04443875a0bbc486891518ba2f044928c33126a0cc419783931d52107420d80e90416056416b844302713b1e2ae8b549d8b2b647248ec39c8e2e2a760c7f916153afe4bc8cfc9d7b23944d586b28887237446f88831116180c2214ebb84ca1d4a157c2af056a08fa75cc8b1175a2294745844d0af9110e2b084430ae93ade09685e89d6b112c35c4eb38ef2210a758c0bd1c1e3abe62f830a9d5b09c43a94eab8aba1662754c3ad035a1072752c6071d493a9e2ae89069d4b06c433c4ea38ff22b02750c2ef076e385e05f830a9b5325446d48e1717193a7e009800f00713a76185815b07253a6e3be86c89d3300fc2514e1795b22d145c5861d06be210c70b8e978ef22de274ac75f0a7e1ee2748c1e70d7136a64a88b8d070e2a7c6c28b449b171fdc59a4d4f908e353c4214d858c3a210c3bc861d108e210c1518d851b52362c0bb8063180e17b40548ce09b170a8c30e8d850b1216342de850308d2018c21b8d8a92a325447488abf0fee2bbc405880f0dfa38e44018aea9d271a8c3528bae9c9b0d7c70b45fb8bf63932748c95115b21fdc7248b8a9d1f10f40eb8e8d8ef21b22745c6070c0622021dac2ef076915c618687eb0ae21ad261dcc3b142135d62a08d749d1315b44414e87908a211c3188bbc8edb1db402b89c69d0b2a4452d88a69d07079c33f4e818e262ca273fc9ff141a2af41ba8b0a8cff26b462e86b50cfe0c3273ec211041a2eba73dc6fd101939e60eb86c49cef1b1c36182a1040539d665a85549cd70b6c20d43b5876a399e0f183089967) (ReplayFast.packedGroup 6 0x2e04376869d0fee2d5440f83411f122b641be8abd07863e2c358843d1f1e0c2c4868911178227dc7c64f8f815e02f42c58b449f1b1bb434e82ed07863e2c358843d182a07a40738a9d14d628c45db88390fce17c42768587168a02f4307830b114a244c4868f7b1802325460f4f8b936a2fd448b89f9061620e405780bd0be216245a24f8985da0f0c4f34f878766124a7c2c1910d253e0e0ff86c49f030f0c1ab81e71ef13dfe6d589ad13993df61e381af08453dee1988f6907de22c26f0c83510660f1c1e284e91bc13de64d789110d663dde3f683089eeb1a4434d8197011d3dce271844e9ee3112c2af8ee59dca1ac2545c1ff0efa1dec18c831d02ee018a4eeca8b0022003c4ee4f6f8d420bc44834bc383c22f0a7b6c6a105e226227b5c30b185e15da0c7c18f17593da619882b306653d9e2b384730b35089e113837304bd3d9605882f3061531262c4858b02f631227b1c735008e12f27b0c011002600da7afc55f0bb518463808ace82bb0574308405b83ae016a7aec8d7130d3d6e35189069e4b22b479243b58aba02dc1da4f5991b202727abc9f1127e175a7aac92f13f93d4e61989409e3b0b5420d4cbb86b232ea78cc4a5086a11a2782c6130b113bce3fc8b049ddf30bc2bc4ee597ea22f276fc1e704813b6604580890f7d31063c68c409d9305c434d4e7f888e1262730c6270b113926019802f0b35391e458889b008537962a386989bc3150c6dec05712dd3166226875f1d2128be3138ee6945328445ac49d18b6e184c77349c586be28ba07ac0f515e5114e36e87eb0b2d10c630583bd106d0eee1dd83b78eca20d21dac0ed0b310b4e1b181b3084108ee1098e3484731a9410686de846f3c143a94189886e13d423441358bd23bd42c640f583122b6407a835715b239245c583b9070e296454e8a3116de0bbc09a8b7903ce28a4489890d122a245c62e8bf5124a23544d289fd126a351c6f288351e3a236447e8239046e2af211ccb6f0c0a2d142f885c10b0e10f477d8eca846f2dbc3028b451462182454e8769110229ac0d9849b13fe0fa41f58bad046e32942de86471dd62cca11bcb6f0c0a2d143b485f70be20e1c52c84e50b0e02bc21e810d020e08ec04e86b5072e1a84133413595b239245c583b9070e29645b781351226243448a891718ba256c64a88d513fa24d46a38de5106a17c45b78605168a1d6c4188a9f146608dc55e85c109ca161c06480d308ba11944ec806303ee1b143958874846f17c45b78605168a3c44599860907722b6454e8a6b146200fc11b8ca5093627fc1f483eb05ae114a11bc5f116de18145a28f111666139405781b3194d04d656c8e4917162dbc09a8b450c0a351c4fb83b915b230740eb838714b23d4c4ba82ef061602dc7508a9d14d628c42ba8907087a10b43638ee50e623b6209ac2d315b239245c58c1d03ae0ee41778135166615bc1c38a59153a29ac5188b6f046e17046528abd0c8219243238de1036608e4304853d1a8e34a433e4239876e3b7c5d683e91de508de60e81d707720bbc18580af026a2ccc56c8b6f09ca162c6a3843d13ee27f44ac8897086208e411b84a30ce6391c20e42d3906221d43d88ad91c922e2c60e81d707720bbc1858135166615bc1da86a7070e296454e8a6b14622dbc16985c1194a2af46f080b10366274430488ad1dca27142b384730b2e25fc61e876b106927467778d4685a702bc1dc8ad9153a29ac5188b6f09ca351c79389fb13fa14f429b89a5112e3d0c33c8431110206b41698bac89cb17c42c441358e62316207acad9153a29ac5188b6f03122e347308869170e0eb41ab82db026a03d45bc81e714221c144898c5d1abe224c49a8245047e28344ff84231cfe106c01e82b316162af40d381b10ce63c643e08b550ebe1d844408efe81eb2b644348b8705b60eb42728ad906ae0eb46c081d705de0c2c0578b6f026a21a45c389d1168a3cc455e8dbd126e25647aa87790d8a208c76487311616013407a85b5024d3d565b78b550ef21b1436486eb0e621c6421e8b331ab62e027a9c55d1e271fdc5aa4dbd95b20b6c21849d195b22dbc789861d150504d656c8869170e0b6c1d6813516f21394508493b913e22a209acad910d22e1c16d83ad09ca2b641ab83ad1b02075c177830b015e04d45a28f31157a21a45c382db0ef21b1441088230e6210c40268b33127604ac2a089a51b7910c62188ad8826b2b644348b8705b60eb409a84e598ba24d4218ca0d1d8104d62b78ad910d22e1c16d8357075a2a745358a3105de0c2c05787791e2617c430e8e5116c604d40d88f430846225c4d4413586ae0ed416d83ad1ea604d44ce89330cee19e420d853b0a7e06b41f488a6826b36040eb82ef127e175c47285db086204d477286c50a7e139437589d10ced3d4e1ab83ad1b020764177830b05b615b42b58ee5110a14fc4628677018626a444b89fe9ea33c8c24c4f1385b616342c484630b822ccc55e89ff0e2224dc4ac8f129e9b19dc0c3867c9bcf379c7a64f4f8a7e13bc3dc4f4d8d921b143e2872d1e972eac2334f498abe15d27a3c265025a0e5a7a2c4731e513d0e0d881650cf13d06057858c9e7f16a42c34f3d812e03ba789c43d08c63c4c5994f3b8d3a2e0279cc5ad0b113cde30e85889e6b30f448d4f338d8a1b24398846698d731ac6a34f3186ba)))) (q (q (ReplayFast.packedGroup 6 0x28cc5188105170e06bc479891b126a273411e837d15b2084c37c83c305b60ccc19789ef047e1eec121842301c203a407583e507da2c7c0eb81d90f261e5401e81a71b5a1b147088e2d175a048c14b887f00c6109406289d8847b02c45bc8b8d17e210f43fc8b0b05da1fd45c087f716aa207c1a08abd078608f40848b3308c62d120d7cb8d17e210f43fc8b0b05da1fdc5aa881f06821adc55e83c3035e04245a246b798ba30f40828b8701622de45c68bf1087a1fe458582ed0fea2e043fb8b55103a207c1a08a9f153a29ac5198a3106fa2b641e182db035e0c2418589ef107220d45a281d703c6076405b80bf163e17c42fe860d0fca1f9c3628b631152140c441877d08fa22e403184c3046f051c2f6410581622de45c68bf1087a1fe458582ed05fe1fd45c087f716aa207440c881f06820414599847b047a0df456c82130dfe08dc4dc89bf185206bc4ae8945168a157468084990b2e17c430285350a1318fc3488b6e846f1b8c3c98771046d08f61e1847b05da0bfc54e8a6b14622af40738109168a06bc48d897f06663da4198859b1ece389c10c85650ad221fc31f8b631dfe2dbc78286131e1d06be1e18c3d18ba1adc6e841058fee2d545f880b116f2118c5a28461171a10f43fc8b0b05da0bfc3fa8b81103a206440f8341153e28cc1e18109157a0df456c8213020a02bc05f8c7f03ae27d41848913121a06bc4498bc104fe0b5c199832f00c608f407083e507ce00f458f812302d20ea20d7c55d153a29ac518890d122a2f0464a8c3306660cbc07583ed0aea17c4306860511022dbc5d6855308fe1a4431f8596820b0d045aa855d020904262ae80bd020b25e42bc40b1971a2fc421e87f916160bb43fa8b810fee2d5440e881f06822a74535869d1ad60df455e83c301ce0414058830b122624345fa8bc1192a0ccc7c58b87035e1ac437886d3166604247c7803d11363dec2848f910d5a2dbc2a984be835f2e347c583410ff21fd43fb8b5517e210f46b58b0b06fa2af407382ed0786207c5c0810501620c2c4868bc11ed2317449a891511aa32540f481e1046a2a745358a310ece391c7c78b3308f60a2c66d8569035d3e3e1a087f90fea1fdc5aa8bf1087a35ac11a8491008a04227c5c75d1f151ab621a848e82131fe458583410fea1fdc5aa8bf1087a35ac1be8abd01ce0bb41e1830b122a235408445178aa61a6a058c1e903c2039c1e1869d05da2a745358a31015e02f405c80b1168a16247c789fb124226fc35b8f6906621d9c35683ef115222044418bad0ace11f436e85170a3a10cc4c1859e9f1f039c34e8a9d14d628c44a281af0d6e27dc4d7891d0d620ccc19886d307de3e3c7c88b6f1e0a2d8c4148f938aca241a7c8c6471c4d3e3e4a280e71762159c2cd46b78be220e20d7c9450d3a1d9c02b88a9114a25a4441856708fa167c45585151ef6132448d8829131104165aa80e7171a0f0c11a8b810d3a10f41768341153a29ac51883091226243448a8c5d17ea2f0464a88d5126a1adc35a83331ed20cc43ae87690ece1bc4369821907de391c0228105110222945d68109016221f42b384330a2a167a084c3410211041605c81af0209391e1e1889d113e220448481af05ba108a6b5cb810d3a1a9c58582ed153a29ac56c821303ce1bcc77d89ab136a306c5e088fb195a1b7c199824108f611fc15b80eb01ce391a5f8c7f916160bb417f87f51702207440c834117e22e346b5837d15b2084c7c883c30612244c486889318022f0419783e507ce2c7c7c78b790d3a279c379875b0eba08fc36f8b8705a21e4c3ed4f8f8d8e39dc0fb89f507420ea46ccc16d07c52fc63fc8b0b05da1fd45c087f716aa207440c881f06823e3c56c8f9117e22c7c7c9875b1b3230845bc83ad13cd3e560738abc9b33084c17683ab061224345e08d989f272b647c88b811616084c17688450d860eac5bc83090de6244c4498c0104823e5c6564ed788e211ec7c94bf1903a3e3c56c8f910fea2e043fc8b0b04260bb417f87f716aa20641a08a9f153a29ac5198a3117e2211442186c307560f4c1ea85f106fe2de41848bd91b46369403181010de6244c48a8e37168a137c4498c331a02225411f8cfd088a0b5c76b4bf19f1e2b643fc8b0b05da1fd45c08341153e28cc3ad8bf107560f544f38c4116f12fc67c7881f103a1fd43fb8b5510321fe41a08a9f1466211c5f88b45143a37b27c7c7f517021fe458587f716aa207440c881f06820df47c74bf18be21d6c2ae8b0b05da0bfc5c08a9f14662b641098f911f3a2de434e86f306aa26ac4d989b51836239461988fb195a2fc412084711f293e763638c4113ea3e660b783a69f23075c0f38f9c9f1f0bb417f8a9f14662af40738f8f1f422c7c7d188d112360cc41f28f91168a3e64083840d06153e8e55e8f8f05fe2a7c5198c2918ba0c2c1d58845108e17c47d18ccb16893e8e2c58da51dea0a5c1d34fa185da0f9c1d68f9f86622f865f0891a9f3b1b1c5bc4d6b903e2af47c787f716aa1fe458580e705da0bfc3fa8b81103a0d045c68d6b121a3e645e08b450662162c50e83e51dea3e6c1f38b1e9f370e8c1d4829507c535ae3fc8b0b05da0d046b54f998aba243448a8c9511aa166c0848f9788e211ec7cac03d1f2712f45994f918b16161c77a8da51f1b0e8c14a83a89f171fe458582ed0fea) (ReplayFast.packedGroup 6 0x353a72ac0091ca93a7e0048e9e9c4300247104cb3801232ca70ec0091c3938b60048e2c80f3002403c4a618012298270dc0091c350166004805880ef002403b4037801200da03dc00900f500e600480388077002401d4da5801236923c3c0090f0d368e0048da29b5b00246d64def801237ba6cec0091b3932de0048cb698b7002462d4bd980122f62609c00918252f6e0048bda80c700240314bd380122f4a5dec00917792f560048bd48ac302f40d98ff71fe204342b0889d0089405e0bd816f07493e261a28f88a02b140c23450138b7e048a808c4f509b9403e14d82e8a01b05b40a8500b852a1d5a804c29304f9401e149831ea00b05bc0a95003869220320c7c50f031d400616d82d3134d00d60048035177a0f6480089db0ef21dcc00d9003174e263a801c34106ce0c6c06889a6a003002401a8bbd07b21de43c089d910be211c7ffc1791ffb0c6c18f837904093fee4318842978711342228bc2978b023c34b42af8d3a3fe44f48211055d14662cd85190b3127a660a89e917890abe73e8bad047e0a24440421184220abc36f4ff983ca2f160ed8bc482cf15742bc81e71fee111418683110fda0bcc0b386b311060a3c4544ff783c20bc41864ff581ce041a635cc6b18393fce3d48fae986320d43f286b292fb1c2c2258c3112f93fc61df81e906213f2623d8eef8aca19042cb4e458206108216bc2d703ca08fa512c3ad05de279a4bec1e71dde1fb460b402788821a7c35a400d8366041a005c5f11c8a1ac2004cfc9001a002400589db12fa009c4018a24944315943208598804f009c6788a209fdf181468042278e4e089a7f6c55d0b353fae2f38fb98a621d42516c41b112e25ea013c97d004e1fe4516402b85b60f0c6d94029987a24d2013c00d00160024013898b005620341a0835f1f71009e0058009001a009c65189c8804f25f401380291fd30dac18e42b385660aac20d4fe78cfa3f963db84229953207c18e4a658c2e321a519c14d0bd1281e1e8831e92fb003400580091f92276c519897d195220424bec97d140e0d045324fe38bfa20a441b4fe18abe17f42bb497d92fa28ca7efc5410f7d399e1df8e6685070a0c5e24fdd8c0a351a7edc5ad0b153f6649d80409faf27cc49a4fd5859a101a5ebc27917ad3f4e2f8869492fb1fcc4be4fd185da0d0c1f780eb0661385e1e08e1692fb0034005800912f933461a183e719a1282e0c980fe92fb276c4be8a0a9f9f34444ed4fcd84f20ea27e5c6411a0d35a61e180bd0c0a0c2c48a8911186627dc6b485769dd7191c7754fc98fe628ca4bcc0bd12f2332a777c1e70e163bba1e4cf2d106900ae01580290dd61b1a1dbc3c9076d3f1e30e858c9f8b1a745ee4fc38c1a20ca7e0cd0f07453efe49183329f3b3e744904fbd81d61662654c00d001600243fd8ca913313eee33285e6995300ac01486eb0dde32a27dcca65140d3aa61f58ea889d3139c2748d0082bf059c20e816102be33f20b3c16702c633f27dbc2d5056e1eea7dac3b310693ece3208d169f630ad414688a69f5f09e43a94fad987a20cc354cc2913121aa42ba4fab8d3e1a8443e4eef8896305c18687eb1ddd122603f84889f530f0c41c4fa78d3e1a845e24fa588f600fc37580bd0aba244c486891512b6325461988d5094233042bb8ca70a6a18fc2f881a71f471a5c4108692941b0b6c5064fa192823e764a2828a99ff157405e8cff1a0d3e5e0958127032606ea44cc55d11313e3e22581e71afd3e2e2a081b31e970f0c33e8d2910713c3e68b89a1133e260461e85970fce20ca769c0bf1d0f11342228bc49cd323944f84e47834e19e2708c5290bd937460cb81ba9b331da41e288389ad71df43bd80629ac7084c351833301d2220a64dc37b1833035418d4bf18b362a7e6b186e08823084c073847b0dfe00fc1458983130e224c46b89230486042c20883348a131cdc260442588fa11fc5d741d987ae0f6403140c5908a210c1eb83d9183102c63fa8b810ff22c2c3fb8b55103a206440f8341153e28cc5f8843d0162031455e837d15b2084c0ec8d6b16f210942848b328d6f211442186c502f6326a284ced30ef2308473888430d8a0a7c6d14425968a10f4248847b0dfe109437187931be61de47a544258aba26e44df8c2912ba251468084990b2e17c429a866f0a11076621e8a9f146635ac7348b78818b02c45f887f517021fe458587f716aa207440c834101ce10f417680c503b22d142ae80bd021215e44b8897b1782235c198840d020d07665bc869d153e28cc0d78b630aca109458f8e8707a60f540ec442587ce3944198823d92461fc20eccda500c6140c42141af9b0a1874423884307a60f542818062818b10f454f8a33018a39a45a240c581ce0bb454f8a330aba02f4084857907560eb44b88845108e2c7c5e08c4102de0cc41f283a281632fc43fc87f517021fdc5aa881d103e2e340588b79018a1d6c36281af157a075c21e8b0b05da0bfc1a08a9f14660dfc1e181f303fa04241848b45121a118c232845d192a2ccc03189d908f60a2c06685650b12187c5b141af81622de440e80c50eb61b140eb8b8d0ff22c2c17682ff0fea2e041a0837d15b227d410983c3061224345e0832f07ca0f9c58f83a90742041614f8d98818b02c45bc8b8d0ff22c2c17687f517021fdc5aa881d103e0d0454f8a9d14d6)) (q (ReplayFast.packedGroup 6 0xf4481390f3163e076427b87510f3643d43fd8b17173643ee3f98b1a926301c4008800f002624c287bc071204e43cc41690f703b2210427b90fb21fa2d7a87fc8570ea143f63a8882d1ca21fec5ad83870f362e6c87a50fba04e43cc3f98e50a1f30b1413e50f7905a409c8798387108a1dcc87a8c2116b239446b087f316bd43d658c882d16b943ce03886210c4607646f6502780e2409c42150f180e20f446f6884721df05e418d50ed80e21e0c6d786b6a1d701c42318ee70d861b1c50e85050542018a874c2130dfe1b82873c52708721372872c07109a6018c30c81410bd1438e0f98e1ea14f066485350e18bde437e1cf8756a1bb05c404750db859a0b143a950d98346435e0cd85e8a1ab051c1d34e858e763a12869cc1f1a9143461e282d908353ede45288a9116223a40f58fb6a19f27dc4ba8d00a19b067c05650cb8eb614d43ec508fa11e01c41298048a1930df46fc44c58a3e13126b9c55d1ae5431e14882e6a18b01c426d84d3028e053c0318bd100f1430e23d86f1191932e62ae8cb8a1832b7417a8adaa17f190433b4ce58686339285ec55d217739a44194ff195ba0ecc7f850b9833e0ffa85bc5ef0bce05bc0a850b580ba18f2859cb190eba2c52853c0ab02a141be1a683e709353d863818d59889635626c9c071001e3d826bbc69d1aed2d5e6c98b390bfa2d5a824c51f09e6155a804c3df0bde179c0b785010c7925ce0d989731991003605e835900193fe60dd81bd02e2011c0934f738aba2f743f8847f08fa248c6a44e9f8aba1bb423d844b0a823d446604be197c22fca4efc0710022004c00789de9d0b011c1304e7d859601ce0388072851b0c1c146442f8fd610ba67fc2ed19fd18de038816b00c518ce319805f0c6d0a3600f828c876b02f41da402180423fe25e1c021178510461a58410884b00cc212428590560a126f3c7711bcd399e0188e7c8997132c8244cff868e33fa70cca231d0928961ab8a249ad30d646b44ddb86ae399a218c82b086131663828c58877720ac1dd4d318a623862686c82b214d327e3798dda831f022c0c745a78b4e3982161c4291ee502c63f980b083a70b0c0e94a9b83a24022046c0710022003c009899880eb0324056407380223a7a038c07500e601c404684431536343464f4d27820e235c4bd4a9b8ff2328c54d408d811a34c2681c3c319ab0d0c6934a9398523402547c6e70ea529ce00a80d8812327d43a9408d86822a4c5478091011a29cc54d836520dd29ce66a8a730696340a858c9f71f5142be41583b9079142b605e8347061528361d98a0c93e727cc4bf4cd595262a3c3998091011a3352855c0d521530ddc18e4d3b878634ea66ac1ff19a9429e1dc8834a14b0d8422150a385da3efe7df89c0a1430ecc7da80291419427e1a281e71d22309c6c0509d83a2081284dc0d50b19426613d8752a12f035418f50958b7e16226eecc29135a377267bc3e719ed424e1bb85bf01aa37e27c4c75d1f11360e23f8f90855b107421182ad05b934e639e84c0952734e46c18a929bbb37742ba509185da0cca477c2ed13ee2474199421d91de087274cc3ab063537ee4d686b086c70bb46fd403f8e1600fc1b181b305b6150433d89a1134623d44ac8d5f048a3a643578cf2a11f142435684be952733c4549508d85120a3c211508b89e213ac33e5089913a010a843c69d0dbd42163b088a4a10708cc12c4bfd8eb62ff2840c3c305da0c2a15ac2b5175928ee22e8a3aa0ff0f1c3078836a0fb183422385748af710f42bd442785aa109a83dc76505b21eea83cc5d7106641de261875b0ea13eb67d68450a0eb1fe4203507390320c6a647c711007e0d8c64750718aea1dc482a4c9d887a3272837ca73101607fc37582629f6b20ac7da506d8a1e14743dc506b89b6179a698cd0d1a6141a66518442882f105c6794fe59fca19ea63cc0bd18f1419e4318846a0cb1d6c3da88490756106a831c14f074d36f606485d28a8b36f42a2506192da151282dc75d20b61ac282fc9bb0db9359e2ae8d66a0bb053c2f6505b97ea27e44195059935a25fa82bc98912362fca82ac43d0d85414e0958129014e03fa828c43d193a20ca827c0d50b11413625f86ad0981412e24784390ea141263bd845b0ea214bc21d501f8e3a407a823c3d107410a3661e8c290fce18142ba8563017e0a3441c5045802e036a821c27b0ead40ee18e831902ee40ea820c319207f0f341e78062a07b0c7418c86c50d8e05dc281903b8546018a81cc6eb152640de54586c497a31d2c1508bd11b5922ce13c88b2a06b09e41d082cd0ea540ce1d183a902f60a54031445398363254229503186f20dec024502f8a0a05ec0314e898ad63a22816d0290c5a368c62d902b87a62112814c84710860f5462d5027977a0f6442350258b1a1b0418f5023935e24447bb86b4a043154c2db869099d71d9c6754a7b94f60044007801313c1407e3918790a03b008c01086b8851b0a345e184ef1e49384670885e8a03702fc7528c7b19f929be53780110026003c4d34fc585da3f1280cc2ed06860cba7fbc17701b13fc655f8aeb15b62bb42498adc9e5312b42ad442785b2229a062c4271e51002600480c4835f00240d741d9801207627b0c0091ec131060048c409ad700246b54ded801237b2545c00915151ade00486b6989300246244d4f8012) (q (ReplayFast.packedGroup 6 0x1cdc39287aea3e70b345d58078a1f3436486d90f9080947c600791e6a1f343648dd885921b617a4704815100ba43e43a988570809347e3958d1ea3df003c8f64e099c12003a8f4d1e123d2119a8f6c80b1ded47ae2f385e9031246dc2568588a3d3018487e51e79016276a294c00f0a5241728f2cb8b23c747644064115822a09628f0c4f5086e119a8efcf531a01477658d8aef05de0e4a8edc0cb0159334e1778cd2866f048c19b812aa3b32c2c1a48af2a3af0ddc18d51d5895213ec2aa51d386b60d0c58351b7815246da8e8c9f91f69473e4488fb4a39b12a427d846ea397017c03083e0a3930b248e3c27503a947161fd83fd0021470e8a3880ca37746ec86d80110346436c86b8010a38338e440651bf859a1d428dec1a3033617aa8ddc4d90ea2459c2f351b981ea2c7a8dbc16b02a13ee62948fb899df2d545c08cef166546d60ea87ff0461037e093812902e2037a8d9cb1915da2da47628ab6a3632c442ae8b0e9c7738ec40951af90162e2a8d6c80b16f90cee0ea833b100d44fe1bc913ea3570de418c51a996ee2dfc56b8b0915e2102e176840aa34f2b645bc8b8115e63e2458551a596f611ec59651a396aa2dbc7f78b44a3430c6418f837701b5467e16988971369467627a9042a337246c4058b0715720d8c5a8519980f201dc03d8d1d1ded465e0a38177074d4656009800f004a05d40bc817b1b26203c1a0831b024242928c8cbb1065d168e0a388050fee17a433085a30b42003c77b91912327101c1d15191801e009481f817302ee110c091836114dd42968528a6ea31f018c2698e1aa31b1d4c3ba8def21ab40fc86a41998592101a055c199015603fa8c5c47b0aba12644ae894087e711ec76543f190fe0fc2120c1e706ae09021f8c3f107e62eb28b4c01122d1462627d85010d35461e1eb878b1089461630e8eb2a3071f7c3ec82bb05221cbc17351819a0215d42af8b469933154c64c517f8e5e40da8becd5f12b61ee464e84988b5b16b4827517b8b5a3f6c06a85890a0236940ec917983f60c827ecc1b103663f628bbc89d008141e661e898520f141de83b85d69cb704c472d4fdb81aa3f6a8bac8610f111dbe02b89c70edd3d567aa839281b3162c50e80d8a2e7136c3a85171878610728b5d16722d545be15f87dea2db130c2eb516b834614c41669169801e004c4ec51678a62068c1668010a2cb1f843ec829d05cd458e26d90fc9b670b6c6d951618026003c00889e4a2bf1c3c568515d9162226c0224eb791ee0e4c2f88eb685d3098412f829905d1456e03184650b0d456661e8dc686d30da440851578b7643dc2c45155840240ec36450e58cae43928a9c79f05c61f728a7c6ef200539fe2748e7e908321048a7515181a20c6a8a7c31b01a2316a2eec5fd0bb945363ea87cd0549452e2f485e7028e134c0314fd3878624dc4fb841d197a069c7e94d49923a241c3518d4898bf106c62f8308a2930f4c6f550678c4e419a8a3c367069e2a923c4ccb70f12451642288430c5e07628a1ccd71c5545060f986c685a70b6c169513f83e20c6289ec84710861e263c481d8a27709dc00851398c4e3fea115c22b04421d1a89bc3a70336054a89ac84922670f54898c3d300c544be430912d196e0f4c6d2512d90c240a2895c3192253345418f502d90da40b2893c27b03a9424e5758b3d15a22ad48498b2aa24b09bc1d05123977a2122890c79d0f3e003a612c5d51486309288fc0c92129447688e8acf0dfa2dc288ec6ef0e122b425e8cb6b0be62d7a038c07117a140be038902ea06301c4818503380e240ca81dc071207541060389040a05b01c4816502980e240a281ec071207900260388008835f01c40d741d980e20762620c071188135ae0388d6a9bdb01c46f64a8b80e22a2a35bc0710d6d31260388c489a9f01c46a74e5580e239526c2c0711b0938860388e20996701c46594e1d80e23872716c0711c59386e0388e1a802301c4008400f80e2003a009c071002536960388da48f0f01c43c34da380e2368a6d6c0711b5937be0388dee9b0f01c46c34cb780e232da62dc07118b52f660388bd8982701c4609404980e20122025c0710095018e038806297a701c45e94bbd80e22ef25eac07117a940161d383a103364012374c07100e6003c009801100761ba288dcb9f16154466038861f0c36018a88bc1731831445603881d9108a444e150831e9def01c40098ef69b2301c433186651b21444643f888105e2376a81bc07103fe40da81fc071207d443e14f910d82f60f82885c2a305420c82884c0291f693d0e33b8f430a89441e0388bbd0ea5441603883d507a60e6c0318bd909a617aa77cc07100263be281cc1ff207136c66d887b89be3068c6f8453788f214dc250440b868a084c379869d03ce1ad44d589b5178223ec48b832f047e102c1844f519ea2166a881c5890b1a16dc23450f780e218943148062a1eb186c2f650f1971a20a45b14d5180e2409c87a87790ee621045de878102de05e487b90f107460e9c18f834104f6075c1028ffd06d60ddc6a8910317162e9c5c3510396ea34445594d5187ca1dcc3bc875b1aa21fec5c74d518fca1ff488186b316ea3544559510393562f043f48811160e2d445f98ab8a1ef43d43b9877921ee2c7c3f987fb163644065c7880aa1fb1d5c3a882c704f943d603890f7108a) (ReplayFast.packedGroup 6 0x39344c74a1994321cec25484ad0f361d443a984d307be1624703884d0fbe0aec8634e078bd247ac31b80a91b2b3ab403b4a8fa36e0c7a50cc79b03121d42505cd952181277e0ce91b693bb11f42cb4873869e474c56d47178256286450581268b4b062423485010bcd122e30e85588737003c0a843538c26156211dcb8915ae2c241a98e7a812708ec19b809304760e6c280840909161afc38c8f3322321fcc870448b873614040498409047610f43758f1908da11a4309861f0b0a187488c84b109521cf439290e107ca0fec1fe8dfd0376381c046800f13ba364c4ef8ef90036263c809875d0d3a1ac48cf8a6e88131cac39b8468812708ec0498337886e1d5c86d8bab073e17bc0d18408837309cc3ab409384760e6c28081b92232024c19b848909161c74870448b873606e40498501066e122411d84690e52438488c40f996f22e1c07c8b8c89131cbc39d8468866f0cdc1cd81b9223208ec244846307021d1a244c39b047606e488c83370e820e061398a8e866f0e6c0dc861d04761614245871708c6184c04991190c3e3ca443985a50702201c02683f703760cdc1398e070eae1d4c26c91211f9e29ba1c0c8050702122420345a581024754853448b87361404234872109523c6404981b9223218743098f29047621cc8538381100e0fdc1398e070eae1d4c26c91211df2263c72089da87032014203819f03461692049c39b037244642c2861f0c263ca411d850107f60ff40dd919508c6441438e872f01261ff42458e071bfa003c6c989db004a0e02882c1b9232a118c88287fb0e8d44161cd81b90476441488c5195873606e4309823b0c3e0ff40dd91190b0a3ca42808469096246526fec6630f5637f28cac3fd07f609cc70387530f56003c6c989db0703048c1c0510584e610063cd875283730e6c794823b0a0215642ad86bf094a1c6c39a872d080206e430c806321c3436c13987530eae0cf626c87ae8373140488290db23f206e419e84d921c1377e1cf85ee867b436c40385a5033e364a0dcc3f703720cf46ef863d1c1a051c0bc85ef074e02b426c827b232a276a882c50123da18f443b80089ccb2f641e98e5488030e6c2ac855b0e5a1cd435f823b0a021bac200861923ee018a200c3fb037239942008ddf97b244146ef440187fa0fec31e81470bde13648f7423b847646fc3fc8400a3f3177c3a885310f5d3ca62bf8f28a37f08ec8d9c6eb235d08ee1cd8e650fe608ea7f8cff115e139962ef885b0ea108ee1cd87c90476184c2ad8f290952436c73250b99636351c5774e658ffe0ffc0ca884f0d310e066888a6e84770e6c3e491f904750cee14a831e84770cec35f839b0a021bac2ad8f2909621c6c39a872d23fa436c3ff83e507020ffc85c81950252292411d893723662c3c5638b3f1cca2b828d9ca49047624dc8d991c1163646fc56a51fd909e47b4879863c8f93005c26d87c89e632b645798f31157947ee5b78b4515e625cc55e51f18c32018a8f6c17902f60c7a698cd311cf546fe7328aeea1f3075403c4d31906e08ec4fb45a386da0c72204c53100250cee1cd833b0bbe46fc0d18409080a216c02c44098ab200646988012867710241cd85011e32168c25491f10b0a446422a91fd067610048f687f921f147b603f807d237647b475650f9a1f20b342024e0784e2381c00850f9a1b647ea19dd1190c3a184c39b87210e7643e48dd8271067607d407a8b151636390456151bb833e46ea8fec39b0b4647c422a91f98b0a47e28fdcdfd1d5a003c4ed898f1ac3358400d51f98ffe47e2764c3ad1d9147e688c88571d5a43fc86d85e307fe42e48b751f390561a7482d51f187be156400b87c8a377066c8b7c0ad00ed3e2611d89f7101a3e2273dcb7f171239ec56b4f8991ee2c6a11dc91d101a2c6c56a8b7d04762c1a2d1c50108de0624234861f0bde005c2d144098ffa0e6c7c481a30bbe46fc40284089f130e6c2808f191f1212b440285a5033e436c2044f898a0211bc0c4861f0afe3e2287cc40510e6429e166916e9f13169485385ee9d932c745848b7f170a124c56b47c98f9217ba68fc9b31866202c5a08d0116a11f260b785a3833605421cdc6eb237643e47c486bf21b6347c22e90d908c6119486b839b0a5201ec8f8872b0e320bac3d7875304e6018c40a85a3103619a476485888737435c86d8bf7229617a403d827307361d4c15287c923db1b9c3d750d790b247e268fcf8921b643e48dd86eb21ae068c2948d1f0e62115c8f34d1fa1ae068c7c490db23e646ec37591e10ea214c40098d1f23e1435e7c490db0d7e43e48dd86eb20d62fdc2f390d700f6134c79991eca3e7216487c83fd07f23e2486d86bf237641ac5fb85e700f6278426991e10ff63ccc39a808d1dee262c1a78e7aa00340fc18f4f899f1247cc86c90f923f6436c29491bb200211544ec50df80f647b2800c18921be17b27c4d1f321b243e48fd90db0a5246ec21e83f910a6216c331865514f62eac3a881890ff612b40468843131e1a744ee83e50dd6277c69f89db0e6e1cf400d898b0eba3e243588443136a413c44b9000a34f469c5c351fba1b243e48dd906b17ee452c2f38273031247ec3a9807900f61bac8fa91eca3f743e48fcd14b23ef09cc42b8752a3e743e48dd83df237a41742f391f30ea2216c29880130dd611ac03d91e723eb))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c5815229921a2f046cd52238aba35fa8d7c75d144934c65668f8715fd045618f831906f6036a053c6eb235e029c08a8d310c3a156c39a871b0be210f437587fd10162c6c5be8ad516822d4491192278ffe2c1a911cd9b1526246a698d1b30ff634c48d9522194b220dc1d98b1e9a63045405392212446118c3fe85850be21afc21e86eb1a7e2c6c5c48b51244e1cbc56a87ff160e20ac1d9834b07ce34c26cdc2131b35489e5be8b2f08f62dac5c486eb0e8e2e0c2a0849912ae256c61e89a3217219f40d990a91571489641b83b3197a2b72911c5010be21afc21e86eb0c7a1ff44058b8916822d44680897513ee47b485c5221822a10f437587fd1016184c5a08b5117122c6c2f890cfa19e23da7c2c0771f09487e4258752a43b19442f3521b90062c2a90cd1e9101948562dd904ea14f429c5c54e239c462c7a763cec71689484e8c18752a41b034c2c44feb89b23faa8fbd13b1f1147a61ad8af2a3ab48348db50f986d60c62252d1e108ce47a43a887572406017c00a84a500fe1eba86fd1570709429e5f18b0a9f77136432985e69f131d4c73e90f90f5d04568d981151086213408a8849108617a42f3816d09ea018c14a884b220d285e5a68d0715690a263df82890f710ac61cb82b1072521560a08062847720ac8fb4115822a1994053823b0ff601f403f86bf087a1bac7dd85e909ea06440a58d9500ee1e4c3a787ff0ffa212c0ea91b504121cd4175869717462cbc5b58b7d16a22e0c2a0847b142e1b8a11dc6651f7617a427a879b1b29045605386eb0476119408a86550bd22eec3ff8f890737003c0a28117a40a018a08ac0a70476118c35f80930dd60e6c3fd87ff0ffa21543a38bbb10f23e2400787ad240a429c3a9885d03a6162404185e50ba6045c08a80ac9f13484c7c2cef71e532f8c53d439b84762eec8ea80a70d7e1e6c3a9839b0bd221348c1439b8f361d4c8df8f290736388279dc47b21d1286657b8cc116051a4e59e8b3519822c8211dc0a70ff62eec3498a190e6a1ffc11d439ba40a0e6a794c05d028a01e413e423b84762e8c78ccb1b15aa2df45c18f87160d381e5cf8af890ab21542f34a19a3c247a490180108d271cb43cd91bf23d11a0e1f38b0489630f9c57c419d85ea2c1a053c0a7091628640ce8efd031212b42548843096221dc32b8f850bd112c6053848b033a3bf41ef8189095a3cdc42184d30cca212c703419d814e122c50c86eb1e521a4c78c8849108647ac34186531e0a277c0bb84d30312018c258829b053e0a540ce8741220e39f412c83411cf720345c5419d814e122c78c88491e5247ac42186831e0a277c26981d90ca6067479d800f002239ea726ce4d1df13c66053848b08da0f7c02f80610bda3c640a84f29814e122c50c8f29108647ac42688769e53122c7c4487190021fec33444a582a244ec29885ea814f12941a980a70cae16942f484ad09523e12053ca19094a1a4c04986eb1e52194c32890df0e7e1d0425684b1095245a41a9920307be45a490184d31716162485382cb058220341a0825910e2018c0f78079014e0cfc403487182e221c434d50a7a406134c8df875304da429a901c751058e1d5a86fc4a51e52194c50c83530dd6480c0ce8749095a117c79d800f0022437a803c80313c13cee3d491bf0ea609b485385889e5312941a985e723d60f7a349c3530caa16942f385e9095a12a41ef8693032247aa252c6eb094a46ba07ccb791e7603e26fec26d242a01e24e2c755010209f2252c9c5033a286439f84ad094a401c2548dfd087a1bac7948d3f0cca2c6c5ba8d9117122df45c190f50f5a1a743ae85f1237e1ac42c489db17ea033c4fc8d0d15dd485e3d68e32a42b087c0ea52138f5a48468df80789e53156423683df00be01847945007a00e46ca907c1ef03a9483603e87af1b29482e2f384d90b1247ac703920980fa1eba803ca19138a067421e86eb200e17c440590f4a16720e441b882b216548163d6826d0ea547ce0a58076a1eb2c6c5ba8b8916fa47cc5c150078bd2179c4e2819d14321cfc256900908be1bac2c491eb1c0e18dc05487930e9e01dc0f787ff03aa08245d18b1b16ea2e245be8b83210e1d7460091d0833b1ca46ff9203031211a42d2875121ea017c3d4819d0735271650c8741240648142c291190ff61d044e286e70ea60a54803520594321d243a084ad2406200422f92050ff627142c480cf01ae1b9c53092079d5a018a4e2c0f517162b0c56e89c51631481650c87490e8212b4901845f0b121b9c70352039bfe156423683df00c21d5c77e913b21f948064488d0ca24307ec18c50c18cae194c0084a199432122c86084890e76017c27a85a50bda3bf467091210ea143067e784ad1432122c64388490f8a430422f8f3703b205dc8ffc3db23fb0a5488351f787720e5a8dfd13b0ea5467e0d080aca32b09c43ab510586ca203a6cac1410296365403150c187be1d4250cca192365429e031827d019a01e24efc5e713be17b27e7c1890e8a1e643a84f8988da0f7c02f80610bce3ca62f68ce11e33005487e4a19943214043fd879b0ab212243ff823b00b2140478c8469095237f404987fb0f36156488c8ead091216142f886eb10ba29743a985e304da0a4c14a831f1e5201dc05680f1238229247c48b1b07ce2c1a794c00f1cf73be477b84431c9b) (ReplayFast.packedGroup 6 0x3b2671080392232387c5368ec89c7700e42f080931c753b2601c85df17561d5413980a69c431c6401c85df06a6480c5cb47199c3e2f3c01c85df0e32388453687509c773e340534e21979e1c6470f80390bbe48ea70fcbcf0fe600e45e7872b0a021cdc23786132232161439c8409179209cc1498ff1237137fe5868ac51656366c57b4deb835a2eb26e2cf8113ed349e52e88449a2b202c5c44bcf979e00e42ef92031f72004c33291b299c3446c5c54bcf8072140404985e12066029a5cbc6530cae004a547caff0c0a2be2530d00d151d00e601c8437073927861f38b14938b212422c91308e930f0c68946e78aba3302244c34f172d0e7677e8feb0447480c00940398072029c244822317ee179c2f4914b029a0e7414f87f309ea102426c80a70dce27148fb46e789ea102426c80790dce1d4a111c03919c2122405383810e92024c05382230bca0f7c0c484ad0b1205dc7cd47498126029c01c82230e620e048f085e5075209cc40d8f9b02ee3122244c0a7012612246f5914a8dcf1ebc8fa87190311122601c87f30126029c6df8489069341744ec4039814e088c04986eb069200e404980a706921b9c375874920ba479a3a4c093014e12241a446e7a08617943354039870213d41c085e50cd60ea4139827900c605dc01c919f0a5100e64ed89c900722032244c5e507450e0690585ec86d319940a78bd70a510d261b480a70446024c2f385e9229613d426c8273069212241d08273029a2fdc14f8f89029a22cc00883808693088c053914b04e617a40a685e709b2024c37583a117ee0a7c1a48e2d1c3e00421c0cef7011a110c5e7801a869338ec4ed4039806e00e41a08349067e27821b4c0a7012637fc7f9838106d21b9c13d8011029a0ea21b4c72106d11ca61e988488dcf0e04373872903124902373c381014e088c04986eb0e9212b468a88030dce29843a984f507be179413980630b1205dc1d14d1597ee479a1c0c0a701260e043738e2c8703029c7f988030ff61c746ff822301261bac1c08a6109ea17941d183a9052a018c0bb9169034245ba530d05d2382276a1c0c0a70702452a4e2d1c7045200424d3c26f03a921c65bc8ad915e6102c58542cf97022b645998b551616104455e424984920b3a3a2c0e71a4d156650c8afa8447029c0498559044614042c291190e4740fc6e290008447088c40d85590b12033c43880a704461c8c04992510b4a1fcc3fb874514c121c62ac82230b723c1406780d701261fcc053872310e20624922487188be40fc031912513b11c8e35f8465103a4102111c0a70ab2088c25685830e46062492347238d7e119480043698e463f3a111c5590b12035c1118093014e0da44d380cf249a16940c48efd208601ec43849a78d7e119438e88031a2a41021b4c5590b12033c06b80a701260da43a289db131e33c44cc4745814e1564049858901ae46744e2436986d21afc2328e21207e37aa1b4c6eb1d921cfc22f91e7207e449403142238ab2162406780d7209e029c04986eb24921d1411187210e46062423485a51dfa13ec8cc89db134e0da44c551998ca6492c3ea8f748447024c05385590e8a162492480cf24a606243a485a51dfa194c11189d32332006a111c1f10446471a3a2c5892492033c827924f24a606243a2804b0b4a3bf4329925513b6274c6d38998a4ab07c40088275043e0b8c1d0831504b1494e2c4925181ae4932927d24901ae1cfc926c45f1389492606b8ec988ca271681f8deb00c5156605380931d9215644e2855a9d93029c0498ec9249241743f99244a497004411482750dce0b3a924c0a701263b24923d05d0dd6410c8f35245a0862762921c14d0cae17aa920c6e70ea1471e8e38010a47f1e6c8c7523da08601ec919523b8ca648ce3a892030f5d482e1ce8756938b1afc230903f13893b2627a83df207e1afc4e2c3a1074640041398636814f029c25289c50916338640a8842938b029c3fa9233014e3b242529231138a1cdc204818900be018428092390b56179c2f68efd19c219a400a80810f3a48ea534c08114d1271691980a71d921294918920b031211a402f80610a0248e42d585e70bda3bf45368ce10cd200544e2523b84fa1d5291cc9df0b11482e053873d246248cc8dc80a71d92482c2c29119246f20747f8829f0635482e764845f014e12b42c480d700c6033c91984a52462482c3fb8a6114da3ab291acf87171948ce0538ec9094a0d4c2dc8f0524661c9491a5233814e3b242dc8f05094a0d4c9198737246948ce0538ec90b723c142528353246648d60c489dea46748c425280a70e7a48cc5bc8b1f171a2e045c391af95b246bc5795233814e3b242dc8f0501ae12941a9904f095220547ba4ec9814e129423587250e6e0f7c2ac92311a6912960538ec9094a20548c251d5963e2e045c38ad909262c2a764c0a70d7e48c42528ec90b0a3fc4309873323713fc640e831c9d93475405387330e321cac91887f91fe22c7c7c38ec8a3ab029c38c872b2462475469ad2031fd634d28eac0a724621afc39587190e62129423291d49f0f2c7c5c08b8715b23e1c58551d589b20bac40d87f7102a20742c4904f0632035c8ea83e11eea17a414a8a6d0ea5129605387310e321cac918855b094948c63f980a6a45f2dc45688a1115d542863ae90a0a45b2b3c7c38b00a457)) (q (ReplayFast.packedGroup 6 0x4af62f48d95247f46dc2c64ee99dd2198c2aa50ff80be48fa774c79b10ba43fc7e78ee8a4ef49dc95e439d89b60e7295ecbd9127949de02e879b220e0a5467c50b580ba42d291fc061247d467e598919f24ed09461bb812b04a20c8242cc8590ffe4af42f452c390c243ca2e7c5cf09714b0610291eca57f2f8c57c52bd9b2a0e7c1ff509581a64252155cc011abe1e5c84382ab0f753d363cb87b31e9a2eb295dc273255a4ae65e489d8a56f02dc5e152b5830606d26eec359135a30a462e8ddd182a33242b18bc30fde385a958c69d25614ace5de862317aa211a958cc1517861ac2451c8a3129d4abe77a85888a4b41242ab85250ea14ab61399062a55718848998844a553053c03d52a78b7e161a952c62110854a8e13c83a6a543034c782529f86b62baa16fc78101060b7c88387570a561eba6fbc1471bee435294ec84923ae03445de529b8aae12e2879d0f3204d4a665009264932b341c5854187914a22044ca889d0c9e01140c3529782e205cc18d52958b7e413a8efcb4516aa3b1c8ef52938eea49ca948c20503a249b293acdef24fd1f3e3e7927518b51ad635a8c2719a94a3e17788e4a51b0a545e9426b84d60e82945c61d190d4a266f7879f1c6515c64d68c5d0ae2262211bce2d22e6276c3bb8def09b6446411b4a8581160214542847b09414a1e23d8e26a50b0ddc55c525b99d61fac83e4cdf8aa2496a2bec57d0aea02fc66f526b8eee49aa941c3cd22414a0688c91cd0bce134c31b858ca4ff3f3c93f8010a2c700648b1527f8f3e46fa93ec1ef04e20a9293dc4db140149e647b8b16a4ef23dc586527582e61a5a939c4d32085433685390cd001d49c626d8fcf1f5e029a937d0ef00c549b686a84d30ead435686a8062a4af154492b526b879a0b9413981fb054949a60ec8846a4cf3f7c8a551739c5a45cc4ed5265a232452a7a0cf410621498e81f92588a0f1dd4269854f08be186c2834089810e0224210526181ea2c5277cc00f1df1497e28686dca4bb0764424525987460e840a39258a4b71dd401f9256a4b309cc03152578eea134c30a8506a4ab00cc01886e0a4a72f648a5525189a6141a710c5b71c414276149909ca49f06c433e524d8322492e0b4808ea49316342df8ef4a043184c810515580c24552550c36506ce2a82923c0cf0b194916922820117b23b3a922c29f0ef207e40ec84d321f949065ec8848a477136c892906b246317bc0b78d6a9b670ecc6d94ba59e322e22545c5bf174903ce0ff8a8b0d9100de0798036a41f1af43bd903aa4171a8c36e51f782de17ba5fecc5d187a34345fe8c1c9d87227c76150b581ae42d20c3c18d030d358e3528d62830f061c08551f58c26485201cc6bb007147c6439880ca39b44642f4519f96622c843028b268a5314a45fb519d8aba1042392c29f21c21c947674e659cca210a8ccc3f707ea00428b7cc7704022f62898d03f0745449626d843b0ea214bc91950cfa08609ec0ea84d90ea60b2c3d750b5a2321632267c5e90bce051c2678062a14f053c5fb8f8d074617bc88c8fdf02f613dc31e4bb3976601ea259c69709661a52111c9f50446080a806c147079e0e8a77bc00f1ded3ebe3cf8fae9fbf18548f84fcf89b21e743a84e218c26161a6f3c5870b1a03542e94d279f1a4462690c29f2231345603090b494bb220c48043a5853e0f8a111c29f074900fe01c87f500721fec01f40a7802605342f7409396662dbc7ef8b86807f00e43758803214d00e6053822300721404236809317b23f3c053822307be00e4280846d007e024c2f78623002e29740a8807f2466029c11183df00721404236809317b22f2414a8d2694bb029c11183df0072024c0dc8bd88e332df456a8b751a422bba049cd150fe600e428080a7044611b401f90090c320f7c2f7801708de12b48e6809302a201fc0c8869914ba48ca252c3c315dd088e6f387f30072140401f80a70e32129421b8de70446005c2f7816f1c413fce3238c049bcf379c01c8d1517b21c642528fcf97562f2414a8be49bcf1c642528017007234543118437007e17bc0a8807f2466029c01c8d150e32129435f8bd91bce2f2414a88449a2b1c6405380390be246cc3fe843d0dd634544058bcf96822c6c8678b508127029c01c850101263f3c5e7863c9f9f186439280629f133b1c1674f81a07e045238cc0390a02024c38c8063179f051c81947198072024c39240a7979e1fcc053440983f60c72053c03f0072102430f8719014e005c21b85ef1c43054403f92328e3300e4049871888132f3c3958737031200e428087390812184c88c8585179206e414a8293063e46e270fc69d19092f3e01c85010126387c5e7873f08aa38825e7d1b3179e3b263cd8baa9c43029c71091189c77087c90747258e4a06e2710c1b90bc640ca5e7c03901262f3a70fc039012611745e7c0a70e331c6488c87570e4b178c7c6471984e64462111c72b0e6e11ba01fc03f0fee2f3a01fc03f0cca198c01c85df0a021c64392822308d91c9601c8501179e00fc38c86650cc6177c35f82231e651c6601f80392232199433180930bc2177c7c69231242e004a01fce1f179e00e428087191c4229a401f846f0e4a47e201fce210072446471d8455179e3b24393804d0b0a15fc38c8e1f0c7e3ee433481a1032e048c5c38b6f16f22ccc56c803f1579) (q (ReplayFast.packedGroup 6 0xb5410d841b210e306c4994a2d96a22c6c57783ad05de2dd43af87611532298c51586eb0baa17c430e8b410ffe2c1c8e983e7086643d478b86af05aa28b468052239852332a869c577217b02fc95b4f9f87ce489a219c0e9016e3e7a12bd1b304ae179c26980a30bd22eec83582490e8234fc6a791fd177a20f40a289db086605ac0f8831e886734fc8d982571776028c2f48bbd02823bdc153875b1636092492487ff160e0f9c17a85e7098604b49698b4116d62df45ba869d17062a645318a2b0dd6175457791d3075a1ff45a890d30aba0eb41f382f50d3a347c85e8bcb0d6a02dc0f48432a17b157434e84450ae60c2c48990bd1219347e75f80b71a3d47f66ca92131ded434e7538f5992520e4a219c55d07ce0bd434e84331a3e181c30188a5256226ac60d8bc1192a307c7e888b09a3f3afc87a80bf178624ae68f92b0886715741f382f50d3a1d7c78b86071152229447e8f590d6a07847768883071e11f4219892a9eb315cc2228bc30616220c62f891304321ed460090869e2f0f9c17a869d1d7e43d405f8bc3114a3d6447e8eec84af028c5ec87811d5a09fc31185f11a7e46cc9698b4116fa2dd434e8b1b04922e0c54c8a6314561bac2ea91fd1e2e441c26d826513b61ffc3fe8095160e095c5a882f507ce2bbc8e9855d075a3afc05f8f591786434a7acc3ad07ce0bd468f8d010d6225c43af8bc1124a22946728f59071d095e8d992d324921cfc3a087fd04ad43d63f487e70d3a434e66a92231226243422290bd98022f0464a90d2814734fc5ba824917062e243ae8b1b2366028c2f4812d0ffe3d562158b0694bb181485e442b85ea20ac1d98fb507ce3d52051cd3f16ea09245c18b890eba2c6c41586eb0be220cc87a89f713e224945c48b7516fa2e0c4d78c51163620ac34e91b30dd60ecc6dd87ff14c628ac58382f507ce0e4c1c88907038a3bb421580a314b93a9e7538b509b770b543cb8dbaa5c72c146cd8ad2a5c3310442486c9053e0f6a96fc1ff1fd14b7630e914c89ab01fc00b84d502a217ba96dc36715454b6676785e925af0a7c0b68062a5ab1de473286c917b207fc76783db02da17a2924c61710c6353a8d0d2490b0d221e42590f28553106c20e82a90302221a2e7d25d09a61d4212bd0f323662f643108623107620fc0fd803f1d5a468403f85572096280c03b831f0632031c12b85cea34307ec902912d001e46828fecd4f17b2188c8fe8deca5a718742f491eb20d6179c0a084d3177a3652963c52f0a5610ec03d52bd93ee3ed23e6c6130f9948c66b5874b0c3248c294cc77d250138163d58e04a5033f7c87285e6a46305042f55163a0d6345426d906b2462458a93bce6525013bfe35186a510fe109477f8596a42746fc1cd8078a2e7187c88c8d6b1d360a4c3a9512d89b22802732c1fd1d350f865e9829507c12f9e5f18b00825306540cf812891671d747da436989a62f9a124d1b31a7e44b41b491b3049244b469f91731cca1e6c3b888b2a2e747dc8d948b3916649c43a98ef704f640aa896d1b3247e34fc58d82490e5e2b548d98b890ffe2c1c17a853707ce246c3cd88528a6f14dc5be50ff9b36300c8744e658f063992815c3fd214e01da732c8611cc93ba63cd877121fe3ba49094d45962e2c0c1d992c69a4f1e6c3b887c48f9b17a42c6819b236d1f1686d87a38ea62a6c3644249a36609243d18861225a1e2e5ec878b20551e8e1248d3f23661f141b4cd911f5e37bc0a38bd6846f36443d183fb046e349c1b447c59a7e46cc1249277214e35143e687c522e5417e82f89f6a4ef34fc8d9824907f60ff477b91f789b210c48fb8bbaa4a3136494c4249849246cc91fc77324ed45de2b48649176110c66f78fce849334fc5c48b1b16fa2dd434e91b30492195443387fd16a210c45a0855d1a8a389e1d9882b07ca1ffc58382f5120e24a44fb8eb6886346cc12488670caa34fc21842499a7e2dac58d8b89076620ac5be8b750d3a46cc1248b410c0a20dc4f887fd16a21574472885985ea489a29bcd9b160d092669f8b6b17122c6c5ba8b7d1532298c51591b30dd61e6c12487fd16a210c431f87ff160e0f9c17a88531236255c4bf89b91b362b5439d8b2f08f633047a28c650b3a389c2b48219180a21fc8bb853690a70ecc4158c3d124e3ed41c8875b1d7510c63cd8b1b17120ecc415885d247e0f943ff8def0ea61d4486d8b0721fe099426d885905ea0e442f8892f13fa20da124d1b31a7e2dd412489b912361f345b58b1b17120ecc4158b7d0d3a2a645318a2b0dd61f4c5a8840104ca1ffc5838d9b07ce0bd456a83910e7624a44978b2f135e241c4fe847b19d6159c2b48fb5086231943b488a5043221f23e9c7fd236509263e6803f0fa61e6c58d8b89187a317447b85f1073a49443fe92bd0cca214c6c8927f13b6092456a8a11248e2bba124c7d30f9a00fc928873b1bce0f7412452bd873a00fc3cd92bca5a32a445428a7ca59f0044009898ea5974b2c5944d278bc2349a966cbb10dc10cae370832b11c94b2e5b88b3b0dce2d2a947cb2116462b7c2ae928ea5932c5c5888b0d236233023d0c07f01021e841ff885ca58f0bd41c9523f8c3e48fa962c3fb1c5a01e291fc5e9028247ae8f5914c9c9b003c7268442a29b48fc2f4424980f2092403180cd0b1909263ea914d04da09228a6c26d2299) (ReplayFast.packedGroup 6 0x3d4c2ba4c898d3a394a641c089237122e65798b3315b23b1c7c74089867a028c37591f301121cf445c8bfd170102260448b8097fb2ff4879886b12bf2de434e8b5516663b1c5a28b6f1616388c225847b0a8235646158f5112ae25544af85f1135a306c44b86b119de1b74193906497fb27b45c3474390d643ca044c0a3067a27b4879886b170e1fe458f8b6f0e861bac56c8b790112146e16d8a3114d62c2c8ea8d9b06960ebc1d8891f123a357c1558937228635e2044cb790eb61bac34e87610ebe2c2c6cd849306960f9c48d891f124224741d583b1135a30044d289371092322492a8cad1a3202242f888810a363d324f6c869230e2f6489e433d81461fcc19e4887816e3e9a19ecb8101461fcc19e44a993da406219ec8b9014612a43998039067a221c95291b8910f2e3405184a90e66221c91a8887067a028c25480390e6646e45a28b8716aa2bcc7d28b1f0aba1ccc398804d07723cc45998ad90b8e0dd423d835705b62ff449a897f0846320c2cd4fa585de2c7a798c3b91e622ccc56c8fa515793b467688c848953028c3fb80a3067a43d4885873d095248ec8dc44a98c2638842548fa3186a06448f5510ba4762e3419e91f3110e2c7c87a80a30dd6442c5bc8a0b14b21a745c3875d14622a745798b5516662dbc5858d0d08f627dc4c089bb120e321467785670ad21e546028bb10c921672885c613254a47ac0c48efca107003c4c74eff87d23bfa51bc345146d081e5c38b8d163e46bc5bc4083840e09b404190829bfb01fc904481b8a0a1e423d1cb4516aa25e455e433d81461fcc19e440984023a6a19ec0a30f4648ec967915501460de439e8887067a06242d2803f0bce11643c8858522150cf6051873d0fee0de444390b525a610244ec81f1227e206c2c3861b223240ec6fe9195067a0f82204d247019e102488c52d39406135424652cf81461fcc967522da45a2c5294dc03b00f64a6a967d155110e1d0c05192cf007e117c3c882a1103a40ea967c8871172028c3a185bd254a2a2c2c3858b0092186c88c80cf103a4b3c18c903b052a149489287570972136424752cf854207d489289d8a54b184c94bc5b90b0d45568aa923b8fe6028a8aac0a321ea1e8e44387f701461fe43998731009a00e440e881b2476455490786c903f243f426c84d30f46018c03e8079252e032c0a2905324f303f405647a38f5e1e8a93bc44b166543d605190f523fb1fcc5c650f58146399405187f3014643d439e8887163e3c5e5c3875d168a3c5c59951f38ff2028a8e7c4d30c2a179a87ac0a30fe643d28d0c9b71a3136c66d88832a1eb028c4438fa18ff248d27a3c00f259d3c5e8e78cc49d431fcc58f4e658fe62de2443c0a30fe6221c5c04d1f9a0231a493c488781461cac3f98b1f0e6e2ccc39c87f716aa11ec5bc869d15b21fe4443471781aa0dec2e087169a2719fc4dc4c8d95922b8c1ab82ef1a2531be17a8fa0979f25144a04a2d88960c6c18c80af03ae31ba45cc7f70145221e87f8b0a8fa718746a7478d8f1a4a923e6c7cd10b91aa676890e884a3039c1a883328147028c01c8d3f163609245c18b7d236609443bc86c9248a2bbc1d692d515aa124c9134251814600e469f91b3110e1eac3d68ef704a241ac2f485e70296050426989db00c607dc74d4251a366092469f80a300722e2444388b90f262e0c5be87d30d522d442f88b1b076620ac41b89f1124a27dc4dd86eb0e6a0944597877b09a632142f787570fda3d1a45cd2770d51221e69f8b89163646cc443906b177617a42f387ff025a134c583842b0eb647f2443d1b3014600e444392771a7e2e241248b8316fa0da43e98250910f34fc5c4824923661aa63ff8f1884a32d045a8855d0be22c6c1d9882b106e27dc4c089751532298c51585d50e6a2cbc5e7847b087e111c2cd859719fa0634057825715de1ffc0ff8e65160e1b247ef8063051640bc2e5817504a22ae212bc0970aba0ecc415883713ee25d44f882ef199602fc47286a5110621fc46e88a9119204e43b2842b01d9028e05182572366221c35480a31a7e095c8d987ad0f563bdc0bf8b7d16ea1a741248741046a1cfc58d8b831532298c51586eb15de0bbc3e98b51145a18745ec88b9168209fc2ae8ea712821fc44c488e51dca273c3ff8945122e248c4dc89ab089a2c1c8e98ea1183e3eda516caef075a0bbc3d687ab1dee05fc3c9869d1532298c51586eb0bd2179c3f3814109a61d2c0e087ff00c600fc58391d304fe46841f38f17168210cc2128c8d0dba111422689b91106317475088a891732d4458d8aef075a0bbc5ba8a9914c628ac37585f10c3a2d043ff8b0723a60f9c68f46a98146095c8d988870d511f9e83591f30bd11aa63ad803f014634fc12b91b316fa2dd434e82490e7e2c6c5c18aef05de1f4c3f386a90bd204b48d087ff16822c1c75383e71252334a354cd3f04ae46cc0518aef0fa62df41248b830e7e1f9c5a88b1b075a0bbc5ba87610f261a7437585d50be218743ff8b41160e474c753855d0d520f9c75f8929126e26e46698391086602fc6e182a88fcf2d4458d8aef075a0bbc5ba875b007e1d7c3b087ad0f563bdc0bf87930d3a2a645318a2b0dd61f9c516906b0bd2179c0a584c313b607043ff8b0723a60f9c8d08b4108663c5c21286dd1372317466a8ea10d5e22a445c88829e2f)))) (q (q (ReplayFast.packedGroup 6 0x304625881d302ba028c45dc7710d861b148f0820103f243f2258c7f3193a074c58f815d014617545a284b10202458c60881d716de0ecc302922113ee27e44f889fb12ea24444ac8981134a2d5445d8cd515e532760e987f302ba028c58f80f518df1dc452ec6c30d8a47840fe81f321f9095e23d855d105648941b989f7088e10fc4ba898119fa1b9c2cd818d04ad278605e83590212327485748bb9176357c30286a70aba3fbc724843d0d861d6c6b5815714ba278445d89250c0a20ac56f928f05de158c35186a5110a001c44488df129e2414228805509ce0ac4793818b027129762ae8e491fde22ec302882b15da2cb48d282ef0ac61b9c21f859b14ba192407686a51cd9275e47d89d6941b028c5068b4f15f60ecc249903715912a463cb8bac941b157430288f713ee27e44fd8975123a25646af89a511763fbc21e86c70d8607fc3ad8dff25c6278623d85410dee41f42508d790f8219f496882d91fb121968f0863da406442a0e9c7f3163e028c0ae87f303a62d1431e85c906f6209c43a8b6f0c0a23dc4fb89750ee21b0c21e91a28c7b074c432836f23d618f42f448658fe62d1455e8b6f0f97181447b89fd112e41bc58541d38fe62c7c07a81d310ea372434641d38fe6057405180f50d1a17241be80471b921dc48b18fcf0d8a123c0fe84bf0f961f5c3a981d31d091a365a284b1a1ea2dba1b9cd7124490aa686882a885073154673415d82ba47f2103c86f0b86209c8478d4482bb1fdc6c28403040e2dc45a5855d02ba395c2e38ab3162a0bd44f0834d195d05766c2815d10ca2de20aec15d16e62dc46c280a3104e0a0c3f9837285070d0458a882b160248b417a89e106fa0de45598ae917e624747e942079d42100c0ae882b0962081c5118a5b15222dec5a68b2b0eba1574381844b1ae63ed4307860d13ee26bc4ba8eb50d6215e43f6869f0d423c7c7da89f1124a0ecc41583e708560e4404c8282840f1fe4258815d1b0a081c4328f16840f12c40ae8d8501461a342e382068d1b1a744158c6e896305746c280a309623c845bd87f90eba3ed44fe88970b862c0c5068ad106fa011c34688269e431fe42588d850b8605740518f2110ca48d4023868d9f3a0d4e346835309813e762f385e907be02ac2e1804719621a3c2604f21896236142e1815d0146081e413837d06f61fcc10344b1905605742588b7b169a2ad43ae83b3106a27dc48e8f2119cf0bd41a68ce689631fe4258437386e60dbc10344b1a1961a747ce869d0806057425883790fe648d2258c7f309613e766c285c308060574051882710ca12c405191eb0bd217bc346874987be12dc21c8527091d12c62ae882b1416241c4fb8fb50eba2e1a0aec7f70ff236140ae84030682028c2588b17162a46c457a869d1f3a171c1bd837d211e2b745058ac30e922c327cecb11162e028c5538f9d161a170c6a24f9d889611ec208828b158625fc1bc8c29188e2b72258c4b11ccb1fcc5c044b189623992657c5c30b8e2ca4559847b1f3a2fca258cd8502ba32bc25890cb8fe62d52258c69d1056100c43780a30aba12c41bd837d1416262448d89b9211e432c6ff508f90de154c64c8691023e14241a9c4bf086a0d4a258c69d1056028c3f984b11a8b21bc2a986990d2205d47ef808f00fe423c68fc7770fc532be34e882b1b0a170c2e38c6f8fe612c20aecd8510de028c41385af02ba2c5c5878b15236221bc41385c3161a16bc58885c7154e012c63787f915e931be378847b0d3a039c145841117e225fc5618a81841226b4886825e94271abc187415d8ff20572258cec716662d5455e8b0b08f631ba201c7f3168905766c280a310de209c2e385af0b8619b42ea815d09622dc46578b0115662ca41f3834d0aba039c17a847b080512c62ea8d850cda028c43788270b8616bc2e3815d105612c455a8b03169a2cac1d983e7069a0bd42ae8bf30896246c48e8d1f185230f44938989126e183c2bc8d45050a0e4435080b3055112c643788270b8e16bc25887f323d617a42f88820896321bc41385c70b5e282c3f98af309620d0c58544b187661a744158abd017a0c2c4868ec711c905764158b3d14262a0459d8aab09622be45908b350d3a0ecc17a834d0de22fcc48d89ad187a249c67588f7050a05741c9510d83ae305a49dc045075e24ea877c9fd112e41ba698cd3116d118f62f78d1509ee4434877863ca3e70bd411e8d9a9b0b1fcc5b78b810fee36128f5c16b06360c748e592d6a35f0a7c0314d85971a36143028b44a197157434e88bd17ea112c3788e1f23161ac43c990caa32b3e94599416b815205ac06d4bff8fde2ffc18d5155884a165a6c2c7f91b09442e54d8756a1eb2e3455e8af305de35a2832c35d15793e9634e844b1ca5361658f8821971a29645bc8b0b1d8e23dc34e82f51cd10cf66f7863d09fa1f8a051c0a3067a02246c2861d104216242f4858702d62ef401f408981461fcc0444f8f8aba30ae23d854118553d4e5698b1916f62dcc5768c3b25c5320e42f90f28113028c19e808919063ace43586171d65320e19e80a301121f3e39991b9102a12ce72a878d03b10226051833d0112320c435861719f6210c3e782a31b3e0f6c0b681730bd61a5c26c84b305d5320e05187f723e60cf405186eb19061cf439c8b8112bf257c5c34f3190d6353e30b8d4e9ca7) (ReplayFast.packedGroup 6 0x2f861768be0810f021c7e9501d8e5a43b270fc6f11c3d406e1bb917a8bbb157c2ee4cb3a30a32ca808c86d230e368c89e4fb7866203ac07491909e8740747db42af8de60aba2b0c3590ac1059e62681669277021c49d495392a63d0a4f4d01d13d127ae66089ea9bc3022c6f04df79bee018a7eec14f21993ac61ac8eb0885f00cc21744a9868612a27ecc025253536ce4158db28d170174933439b9c0a0e6a0f5d01d03d50d4e34583529b771bb46dd42ab8dda0aaa7e9c01d1fb13ec63a690c49e9f018488a407184f601c2798c60720353c8632b92309e2f198c8fb472380c21c8a2eec8290bb93c1e2f990be99cb0bb46724e71996639c277fc5bb25413b1630f90949d7301749444e6d8f5a4b1211dc2ef04751f263e4906a9beb19549244dcf8c3a161a42dc85b22d5370621b90109ab30a8c8174217910222945d6821710f929761778605105639a46a34749a47e2e2a16fcf4f08a1060624882df0302057405185d51456298c54c8b7d16822dac5a88aef1716157417783ad14ba30ac3a487e50d3a1a8c3528b750ef21b1436181d7087a0c24486891518ba249464a8c33126a15e475480b7110a237c09c8eff23b930ae05f86071d7d2976577895f8ffe474a49dc1ad0ce64552495c649115f06b433c42178f2e085c36f4749875a0bbc5a08b510baa0acc3bc86c50d86075c21e8461061224546198d010be24b62159cb83075a0bbc5a08b510aba2df454c8a6314562e3c5ba84c9016e0c2c489890d122a31745fa8c01192a30cc49a8c1f0af23aa43a48c150ec20acc75c474983d21abc1558eb889930eb42ae84c91226243448a8c5d17ea300464a8c33126a4ac460f8e4f1d521d8445288b105671e5c15986de89930eb4177855d061636040f481e1256e13243af8603125513261d688a51102258443e847d0e9224dc75484c9137e1b8436e82b311571e545d644c9928a22ac2cb864709911d2623e8981137622bc60f84c8830305743a4815d0baa0604439cca315d621965cd8aec830328ac5318b7d16822dac5a88aef171212942ae82ef1fba181441589f713e227ec1b989751d4e24944d2842d0ac615dc34e86a51112221400380bf120a237c4a7845100aa139c158867d030204e216fc15d0e920574432923f0ee6028c5c580f519462bac67882df15d121960ae83df0e932c6c6518adc87bf05741ef874916d62b9c1ad8dce8f471dc47e747498e922bbc579880f0ffe21ca3a4cca305de028c5be8b51171215743028fdd10560dcc4fb843d1d4e1a747868b7487bf2d046518ae082bb057479887f707bd14966e081d8896b1de436188650d890f7e3f984b502ba028c5aa8b45170228c45358a9d16de2e1c1ef862316f21a7437685250f462ccc303860308f63a7c2258d590c8e19244ab8955135a306c60b86b119de3ec470f4525814605741ef862321e612d43f984910a4a0dec3a48bd9107e20ec18d8319018e0a4c0fa92b88c471de492286c48a4b1fcc55e84b5170e3b1c5b78b4516aa2de43fc815f83662a745188b1f1c462c2c673834d01ce246c490891d1852235449b8e4f0216057c20e82d312750f7e3f9815d096a028c8dc8c2b01060f7c3bc8a5c87bf1fcc25a8b87014605748dc8c2b01062ccc5c086f70ff2257a041c0830ef20b7e36186c508c207f45ec92d881070df42e487f9008e37243a486210c462f6441f883b05be49f4292808309820f7c3ab47498b92179c8248748907b20f46fa81d8942f285c5814e5796aa2c7c55e8ec716160bd411e8ce698572d142588b1e8f472d143d18b8689632d545188a6b153a2af45798b6f09622e1a3d1cb7916aa2e045b78ec718562cca25ac7f302ba028c245c8691b42044e3fc877310d221146438bd9052a2f2430b8e570fee0a6c701848f0fb61e7c14f848b096a37242e48231104e12f4089811b0eae07542f180ad004912d64348c870ee621145ec89ed1416185c72b87f705360a7c1d585f1163e03d43f184b506821e8c57944b5904e12d41314e578c42188c5ec8c5b108a0a6c6ebc7e31c0615526e6cf0118aa0d8a6d0c78d0f061ada0aec7f702b936166c286ff0dee2b4a6c2cb2d0df22b1220fcdd7083d35ce0ff90f899d315a46744d7183f240f2698c5010d852f8605e834717c131be2e490c882bb05748fe42a998de35c20e9c5c71a6105763fc80a302ba074c15487f31ae61f2c91a4d738146304445d4caf8b8e0dec41342a98ff20aa24f0c2ef168a278455e42a9995e1fcc0e9815d163e2e041548b5488671b140eb8cd485532bcc0518a0b0baa2d142ae83b313c2473c52c80b1170e3e1c5858e23157a0d0c21982a90eb61b0c36281f303fa3f7c03190fd0bd206dc8f08dcd0156372a154c34307663ed4857842b13ee27c44fe80bf120e249444b86a505520e422f5c697249617aa657c1d3195e05726b8c7710d861b148f08f06995f028c6088cae9a630df44134caf8ee231bc8e786c30d8a119c4fa8bc8993b0d0c1a68aa2982321bc2e18553104e1a643488d45036e3f7c609878705321f8a506c8751b91074e0e991fc89630eb4177855d036602f41ac8ec519763afc1f583e9121a245462e8c95134a24d46d08423175a0b6474541d39cca1fcc58f80a3096230443fc815d03a634c43e5c379206d074e0ae81d30fe612c460887f9168a1f2c55e837b1419)) (q (ReplayFast.packedGroup 6 0x1fe43f98b550fe62dbc04e84030fe62bcc159815f06e71f3c311415f82be02740ae840306e61fcc57982b314da29a45bc8b8715b2146c3ad83b48a371bb428d43b5a3f2173a0afc09d08060dcc3f98af305660ed40af8b6e876b0de40ae8a690f9e07fc6b8823304b6403c18c415f813a057420183730fe62bcc1598b8702be2ff437b8b3282bf15742488197157a057c5bc42b386e61fcc0ae863f05660ed40cb92348f8b341c08e8ce68f7b30a461e89891a1e2ffa17ec6050aba20ac47b89f713f625d44c08907134a31347f78cfd1c92031417e82fb1d4a19e443e81b3117e0302346c6f905b6366c1a5891f124224744498c01128a24dc60f89eb19ae31ca219cd291a2d0dce0ae87f306e627b457943738ff218fc1da8737171a10cc1b98b550aba20ac48388e513ee25c47da91a30eb641545bc44338d4e2dbc3028820876b2e344158b550d1a0dce17a8b0a85672e344158abd16aa157458582a985ea2f3c68341398dda46846d5409d801604e404e8655171502760058b7d013a1a745ba8b4116a204e431f8b8b1b220aa45b58b1b06e62e2204ec00b16d62d045a8855d163604e45c58a5d1b222e2404e82a98ef248145ec884d108509365e08c951fa240642cb8219084902760058b4116d62d4458d81390baa2e2c2ae8a5d171248fc31f8f3112be0aca005c139001619542198b1f0caa027430b886b10862e0434e8e96813b19545c085d50c7e19b432a82ff0d3a09341548b450fca2d545358b8714622a745c68b330dce02744bf8c3d20fd0aa61548b78849b1a7432a86530cae09341da4687828a05f21dac5c316aa2e345bc83ad0e6227843fc8f8701623724023868720a5093634e850e84071dc42e1886f0e6e209c2a983b50fc61b140088299049a080a287d16916f21dc41da44338272002c32a8b810272002c32a8b1f0272002c32a86530c7e10cc43586171086211c15183ab05de0bfc6cf83db02e61ef45a287c505d61a6c2e38b551666143c25847c590d6170c3ad877916f2289456c873d09690dfe41387f906fd1ef64358a648a2f170c28b44338272002c32a86530cae18fc219468d8aba2f7423d8b3288672d142198b54896b02c441344b199762af2219c55d05de2e341dc882b128223944a289f1121a1b9c7da91690eb62ccc1da8b870eba2de43fc873108662c2a1dac86f0e6e154c650418185c60602005c13900160ed473242a98e560aa21dac7f3163e1fcc1da8b54885f2a6c3a943b58fe60bfc1da80f5168a1a7421784b1032e2de439984b4885f2d1431f8b6f0d3a0dcc5c643b58fe61a7417f842f07be0ed4930442f85fe03d439c842f032e0aa45bc442f85fe1a321b9c7eb0fca0bfc302922506e63c9c4fb802312ea260421785968017002c73246e599962af236ac9951579122e00780130915002e0058ea084af48a4508400b8272002c20182570c7e0bfc3f98b8d01ea12c40cb8b5516de2e1c5998e9f16f21f3c25a41978b92011c39e85230cd206840cb8cb089630bfc258464f801e004c00889d2891700444f141138686335418581e11cb9002e09c82570c7e122c5888b1d161e21a41ef8b150fe6044c9648b0d12fe112c3788895135a002a089c3df0e6e044a306c77121b5122e12b82ff0fe603d439c848b1719147659183ad1919143e4868c950dcd13c62f88c8687bf21a43958da0876b1ce4089430f8ac64ac2158c4ff0aad0a16715867a84af3a843f98b4516aa157452e8b6e83031ce43ed41658ace11f45ee413982ca04e40ae8df5171504e60ae818102722e2211dc6191ad504e60ae8b7d0d3a2c6c41581650cda2d445a0855d14c62a6451585d5050a2e0c04e80bf0c1e32fc83f409d8d4a1a8c34e882b0aba04e43b282d9077627dc4fc89f11302357c492823b0b36165c04e851d0a1e1ef204ec18d0c9e265c4cd88db111a02741f48cd284771b3c36a907a827304e4306823a827320ac1d682ef0aba32f44fb89f112ea260449285631106237448082b1013a04e40c58598847720ac1d682ef0aba08ec44588a5121a244446f88fd10fa249464a89f705620274771851904ad0a160ae8b7502ca02240e58b8a84772294454887d11d202dc185830f06ae07b20e5c77110ce1e6c42e87d90ea21f142a991e0830305745a08b1b171220ac1778b510aba26244bf88bd18021fc449788e513e20eb40b2866d16fa298c54c8a2b0baa20d447b907f09e206045db83b71102222c45288a91192237c47e894d050a095c23f851d0a321b9404e823b03960ac2142c2ef0aba26244bf8cc10509095e1d6882b106a23dc27882ef04ae062c1f58cd2850b0bbc2ae898912fe1fc449788e512e22f74755847d013a1144669857907d60f9c1da418182ba2c6c5a08b510aba05940c08b8284af193c4cb899b110222341f4828483032e2c3cd88671c4e21720b2c15d16fa059434e8b6b1636298c54c8a2b16a22d0404482ff0baa06045978fd3106218141ef825717051d2605f86070aed1326727830511023a2c05f8576860b1d840f48c1482cb05745b58b511682157458d8a5d02ba2df45a88b1b05fe0604597847b0baa2dac5a0855d14c62a64515808917121d245c186f71fa6112c7b08f8f12ae26b46148c170af202dc0b2830509913f4e5c484b516e91d260ae874892a7007c4a949e98de627a21cdc14b0735) (q (ReplayFast.packedGroup 6 0x3961ab82db02ce26840f3869d0aba1bb40188f3101ca1e5c3ca821106aa316418287b3110237ac33d4211935626d464a88fb0b2e1b6c11f40e59e620d5c16d8167139e079c34e855d0dda00c441c8e950f7e35943b0853b08fa2204452889d12860ec4479897f137208441228eab175a039402143b193123db4661416783ce1a742ae86ed006226bc4ba88f5122231640b384c9048a02f4844418d90b22234410818d056b1a742ae86ed006228c454e8b331d3e0ec4323864912ae25544d68c291836132467782b51c3d15863fc8af6876311ec7b0418d90b222341d8882101f212442b089371342273c04182350d3a1574376803114622a7455e80bd06b206cc45e86470c9206343cb8bad1162226c022810d11a226b461484c8831b191c0d983590d3a157437680311d2a06343b088dd0c0e0f047f348dd8c92191c0d98359017a229444088b1113a0b5402287bf021a19bc91188d0831b0d6437687b90f7619bc16a818c917b2af445d80e71d8122ee0068f5d1d55158624882350d3a15743768031135e308c0418a9d0ac22af2446c3b110422e1a041c73d032e020a42cc821168920e67bf8354904303e4404803910be1f3e95987428e8b06cc4958e2b01761d1467e418d836602f46ee867911a20034086818d22b915864ba88d3122215823c5c2d50f7500c6019802f00622fc23a1d2ab108503e607c868d8fe62bca07cc3b10fe603e45c6467187fa188a2e7c5cf0c463d1c287c50f029e2f5a311c14d0cd614922e7c3fb238a0ff400990828a4b01f4332902b0a37136c053450f8f5a09e473684db0eb103e65b78b81168a29ac54e8ec716f22e1c30283c30eba1bb441c89f7135e25d407c90d318a114364dd891d05da3f4448385670ad2109444186dd0f2a22d21d8c80900720ec4274c8690f1640a21d8c7f315e61fcc5c687f3076112ce3fc8afe87631ec45c08b790d3a0ec47608b4516de1fa46b48abd078618147638a9d14d628c45aa83431d7e30ac25989a113ee24ac41c8d9909d21d9c45286471162086c1f6901912363174146830889d302bc34e8895166619dc33c84eb034e254c63785110a1a2b643798d6489672d145b7860516aa3afc54e8a6b12ea24448d1841fa17a0c221d8cb4516de18147638cbd13ee241c1768ec0842f136c13d807683bf170c398882682bb057432a8b1f03be085c1d8886b09650ed643785c30aa6209c818904c8763057432a86530cae0ec4353872b0a1e22ea1d8c7f9246a0dce1bc8733206d085e10b815d0caa2e0210bc1df0e86057432a8b5502ba195415c82170d3a2de215cc82b1719085e10b855d02ba195415c87f9170e2e345bc8b0b07661d7417a82bd9cd220d215cc21702ba19543fc855d10de2c2c72b82f5195e262439c891b1b362b6210bc15d0caa2d120efc15d0caa2bca0afc605185230f48288fee81671cd481b403982be00e45c5408983fe35c40ef403982be02745778b7d16a202cc34e8b7500721ffc04440398ef2491431180390d9102265be869d16ea2dac58d8b411712181404b88f70c7e27dc0448975123a3fbc29b843d17322b52059c15f013a2bbc1b98b89016612cc10b8d9110a21de420f85ce842f057c04e8aef06e62e2405980890c45077e131825f057a08ca059c15f013a2bbc5a0837317124b0c5b58b5116ea2e3c0ef8d51057218fc32386490ffe2e0c2ae8b1b16fa298c54c8a2b160e02cc56a85370926246c48f83b1075e30a46008e4f1a32220454840b396362c1c1f38b830aba2df45318a9914560ed41a08377157206cc67380e7071a246c48f8921123a02cc05d8c291802251449b8e4f0b36108423e82d9042d0ed65838b1b076a02bc1c68ab901a22ef42748bd9107e44821c6c1b3069a339c48c8ff485731ffc0af8b4116ea2d4404e8aef16360dcc5c492c317062dac5be8e9f165e077c6a88b8f0aba2c1c3e28ab905722b541c686630cca3644428841f0a36031c0688bbd237e0e744ed451b86ee4a741ec81d91ba2134c6e580ab0bd9107e2ef8bd91076485a1c6cb1b168215743e28ab906ee2df4044841e85732c1c1f38b7d14c62a6416d853709261a34109891f071a1e5c15c441f963615743e28ab917063a7c5978a63153228ac1da8047015e03445de841f0be213a62928848883f15742bb89711852306c64a899f1d56165c60f8ea5125619dc074847108fa14d429f821709761d8421e8bca83bf057c04e8aef16820dcc5c48b7516d62d440ef863f01121ffc31f855d16362c1c17a83e712821fc46198923112e14dc6738ad515720ddc1da80af01a215dc2bc8bbd0be219c42258849165e0eac18b8047083d0ed6879831b107e0ed20efc15f013a2bbc5a08b1b06e62e249618b8f16ea2e0c5b58b7d14c62a645158b5103be489a1dac5250635077e2ae82f5128222f40b28bdd186625144d28bf5180211fc7278eab1d4a03ac0748c05042e421c3b08797182a077c212437382be2d0458d8b6b1056181447b89f710b23a9a159cb0b15b22af436a821306a2039c528415f9cca3a840af869d013a1fcc57982b306e62de2159c15d0c7e2d145aa8b6f171a025e35286a30d3a1fac3f283b30c0a20dc4fb89fb12ea26044d28fef189a33f43738e491d5619dc04b84e90901057e04e815f17022cf45b38b1702ba18fc5a68aeb05fa320c5bf415f9d42) (ReplayFast.packedGroup 6 0x2ccc56c907d087e4442052c60507862a745358a31134227dc4958ec11f522eb417683430eca1d8c615888081271e4c1ef877901261d443a991e104e609ec5ed40938ef203e43988ecd0d8611843929133248100360068bfa810b1814071400d8fe62bcc018800d080602944fb89cf13421574062849108f6042c5c68ad91d820f0c3028fa906ae1bfc10982ed106e24ac3ad86e318561f944dc8d6718520214323907d0e56024a085c49107be08446c285410f7e0b6c56c40c5880602944fb8031018a3b045c686051f522ccc3ad87310109020e5c680831579031600680a5080600c4404803904223b0456c86f915b20b6c5358a3116660d0c1768323139e268449b855d1a0a1efc0628abd056606cc3378045211a1d12062c9cf05b61efc682875b126e0d0c66b873102021b0c21e8461226621245ec80c504fe19cc0228423078238aa062c9cf05b61efc29f8d051db2084c1a18f31018a34044b8897718362f0444982451b8642446d481e2818b1d6c4d089370be219d442483ab1fc900363f9800c808b0fb416a8420801b2bcc01880a513ee100c00680450fe60312071c0850eb63ea2042c3c30d8a021436140c58dee1ccc1088ec1171a0f0c3028fa9170e1d6c15a86c5010b10f40eb8fef185e3352022c7f30089020e3028d690fd232f2022c00d0806011455e8ec103660d6405e855d01ce3fd445d88cf17823254042859a808b100c0188733014a27dc76082ed068601144bd891701062e341e186051f52016c184408380620f7c0418b32810b1b4c2ca9090801b00c420180a513ee273c00687f30e661fe40628b0b12e2306c04240c58aba1d2454e8a6b08f6124439987f916160bb41a18085137226fc4e08c5d12ba25144918e7f0dce3f4432380930f620f7c5c683c30c0a3afc66a828d1979024e54e8a6b14622e1c2138092810b2a74518847b048a321437180850dce3fcc6db40858fca25fc4c1815f171a0f7c5c3854122f9003620180310e6602944fb89cf001a1fcc042897b122e3b0459980c5171a0f0c3028fa900b63352062c3df010502160188403014a273c00687f31d82011619187330aba2ccc2e48045171a0f7c09d404590623fbc21e818c801b08d42ae87f3157a02f41ac81b3010a25c44bd8c1b192a235c48b82451c922824006810d01c6011444d887d0d4a0bc436f81c31a35021655e81b306b202f411a86a7010a260c4c38c0111ae091411c4085989a08d43538abd017a0d640d98ccb188e180c21e82b5021626fc46a810d010a0114410889d018a3a2c3378289170d042e0d98359017a08d4353824510421144086894f11a223b462e8ec106b20bb46e18cbb1a360efc0f640a58fe62bcc3f98b6f0f1a029437c87f302162b6211ccccb188e043430188208217100c3c680a50dee1ec43f9803102163b0437589750aba0c8c59985c9027708e421e8d010af217c4057813a8473011c7b184c10a4232d42ab410b88061e3405286f70df21fcc760855d1302392454e810b157902963f98b6f13760914201878d0fe626044ac89750062202401c83870baa31342b980a508f61b9c6f48a850dc6191c41740a58d4e12042ae89811c9225d462687491376091447a80a51d46090c797835705b608e430182df03c62f342bc424588fa482a0f1c89b114a010c0f1824485bf26ec48886a7085a11443e8894f05e6376c02b424393763a8c11c82db06ae15744c08e4912ea313447a86a70aea158c21687d105be21f44428053035a226c466804301da090c28c8e66814b15744c08e4912ea31343a4891d0d4e0bb47e888390c0602942bc80b715b22a7436d48398aba26047248975189a26ec2ba8563085a1f4402986db15b112062ae89811c9225d462689bb11a602f41ac81b319960034623810d0c06038c2168481194e2b62240c821047212022b9c40312ea31343f989bb130225642b9847b0dce32146f48a850dc6191c351882f980a3b022b9c7f90062100c3c687b10fe6202401c882f10720e1c2b9808315ed15ce2ae89811c9225d46268749123a1a9c2ea82ed1fa221642f88603014a15e40578b3302770df402381970b9217a40558126814b26ec6e1855d085a15cc2288481129203a405288d9027521664dd8dc30aba26047248975189a1a9c2ba856319fa10b416f80af034e31bc599483990ea3724599482f91a62af405e835903663fd47604821808a228c228410b8366260448e88d30aba32740738d070b36146408586490da6011419a889b07da22c216fc87d1292120416f853f14fe27523e8c6a7090208e46e18ea2885b11f421686dc87630ec47f7478d8fe62dbc20187f300621e341088b8c8f1b25d47f7843d056a2e1a36dc9bb047224741098fd10dc640641f684248c0f051c1d443b1887a0ad63958f0c84230f7c5c3418d8e6617246e4804710ea13043e886c282cf0bb448340f990be3954072c78d226500c64108af310422de44108b5510422e044108b6f111a216441080f9101200e40c682b509221a742ae86ed006220c41c385d514622a7456c835705b6059c49b89a1139e0394323864904221e5c5d6882f07621d7c3b087b31d161326927888087630b6c1ab86ed0d3a15741aa8d79135626cc337867311ca30cc211830319f9084616d83570dda20e43df875b0ce6108c21083ab07ca21246df92bb17b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7c267898f13ca278c4e9899909161a742ae82168d1305342f48fdf0d120b9468f4745873201c4437873903a61fe48168745080e45a42a5824d0c323f7c1728e03052e0cdc1d04745873201c40a6886f0e7217a494082e51a3e1d0e3448725904e1b4e0588af28bd70afc3f0415d80e20e640ae86570ca617ac8b4464f968a2d545858af319fe2af22f5c7711f5d093634b924d0bd105761cc807102ba0932245d03f079e15445e24467a2c2193c245808d14f629bc8ce8ef8849b21bc15a877123c249c42ad84670aa21a442e385ea82bb0e6481682b50a3618148f0855b237901c61cc880900e2002e005815c80e30e64038863f049a185c3698399049a3f7c03886190bbe1b6e1398d6b0ead0936126839900e218fc27f86d3968a2e345c08b551d8e2ccc5c38b791982416466244ff90d61f3a126c7f9073201c432b86530c7e03e40cb82eb23c2179436d83e5080e0b1415390db254635ac1d5903f232e05cc5c08b4516aa3b1c5188a9d16162bcc1268be1157909363fc85c70d36206440a81250d8e03fc0eb8095049a243466a40e590d60394423446f85da42b2038c39909fe1b4c3fc872500e218547ef827308de3f5420390e10ce63ec451a446fa4b240cc6ac85e30ead01c65fb85e71f76452c237801100e240d414f90ce8e4b1fe4369839909fe0e64392840721b61df4933472581f20e64853925924c606e44ec866b028e35ac1d28f328373136c8358fdf1ab206e2237c9d909b641ac30a846f146a280c963848c8db719ac9318f8d07521d345ed46d3873205342f486151fbe40cc339d0e104e635641d3466f8d8e0a84361462385da0d0c15946058a360534853866b00ed146e03e807f0a3513fe435861719f61d0c1ea913309fe301c34b86912486171c047452580fe14922cacb8716f2223c656422585c6089413042c18fc61f6416082e68ae72d0c5bb8b31089646a2294c3ab0d6914863c386c28a3312fc25e84fb0aad13e65808d9b159d12060bb8ece88b71ccc1bc808888a301cc17444319b0a2dec5688711165510b61a1834b157d0f7e1a18cd887331fdc006433d8582098219bc2a307c5065e69a81970bd90ace7968836848742741d042178de228b20cbc1471ad500363f9800c82d707fc8d5400d801a2d52053c2f9110500364048039001a05ac08687f3014d043613d82df231a1e74008814d074e4a4c81f40a7801a05ac4f6810d101200e43fc82df032e029c0a78399042e01fc18a833701960acc40c8243103a4ab41d182e7067a4362159c2df073201fc0a78315066e02bc82084d307be4172053c197101200e4006816b05be1fe44f6810d13b2136c1598efd00fe17c468a80a7040a0b9c31f8df123da40fc2808a0308e2123439b833d103228541c0c0af168a0a262ae8c96832f202401c800d02d60b7c3fc89ed06f249ac0cb814f073201fc18a8289066e46ac82080af0eea134c1c083df8bde17c431f8b450aba33f41d8c971192a1b521ccc14f080e003c29483a31ab23f3a144c14f00fe0c5419b831720c637c41444337829e02b47098fdc862b031c07880ac832f202401c800d02d60b7c3fc89d91d8e065a16fc79f04f246320cbc4db001a05ac4048039056601fc77e80a70be218fc6f8903f0a02280c238848d032e165c4c089a117f619e40d98abc8567004c203900d086105ae3f9816a851b143c00891c50c45090e0a7903f062a134c0568e130bdd085e84e8205053e418a108c3d104224ab48a4807900ee41d20b5c10d101200e4006816b04f6085c86781d504861fe411882c9059636b2121c809007246ac1e683cf1ab2090c5e94217901200e4006810d02d6085c13d81f103ea4a4486a881b09f2303c121ca6d2295085e13d801507a2411c89f83a7028e2ef408a90e1252105ae4048039001a1fe410b82b3051a0c6418f837b02d60e9c1d1827304f2101c121807f00ee43643d780cb05ab0da4031428da07e0f34269824313b2053c14685ef1f7248ca159c80900720acc102909d05420a7c87083a08567202401c837903f6090c4ec814f051a49b41448fb90cd248cc6f884d3207d0a363c8881b18190a260a7914b214e17bc1cc84d324dd090e26d82430f22206c281906b1dfa3854334424389b634d4892920323f2402210bc3d121e6085c11cc8190631085e10b8205054243848a4421783f608465ec8c770efe37da0f1c6652055070e3c28dae821b1fcc086418d83f2449a09dc05d0402304a086c8090072003404987f9021a1cac3d182b50ee23ebc36281f9040204ec931903f00c60cdc2038df100ee032c7ee413b89a6116c2808348821b0034404803906e61fe458580f924c60f94085810d06822dbc5c08b87157a2b64073821305a6315419a410da07e498c820831b040205ac86a806304f205e40658407042e17b2085c37b01c503e63bd84d3240648cc69a91f9099617bc0a7923c81c740fc820831b0402034403140c58c0a2e32052c77b21a9024e3bc916f010b1b2401f86c4801b1fcc5aa8e65001a1fcc5b7400d8fe60032018c95b1d8622d2006c403101200e4018800d012602940628af3170e1cac760808513ee25d41d840c5901200e4018800d01262e32052c55d0f2e1e545c68af3146229ac54e83c30c0a02944ba8911123a1d247f78563087a3b0466a8fd103ae2eb436387310e66) (ReplayFast.packedGroup 6 0x188a30ac3c31f520bb41a18f2c8c0f10940738f9117624242272c0af09c917ae4d78c508a4b149428784430bc3198c3d592508ae7003c009802482e306ec0b881750b110d4634e82ed21d2079c68941e38a1e078c4e48443029e0d4228dc8a503c233a228bd1cd22324aba228cef914f6124c498433d88a239f419e44ff8192162a26acab7160a2da45a78b1905070a0c83744cf9a8619ea254cd59054230fa24dc1890eb1122e1bc928288d70cc462a917088cf0ba43f78410874b2fcc62a849a86c72d945598b01162a0e345a54353a45e2c5a0d7c1af1b9d0d463318c44866f34dc64242e988f6084c1a880e71f7e43a2173c4db216d0b7e3d48758858f17bc2f3816f09a90b1627e855684a72e1c5bc8703166509365aa8af316160d8c55e4243823e012211dcb8715b236ac5bc4207968a1b945aa420384e61ddc3a941a580be382a0c0ce6b15b104a69518fdc81f703ec0df81a482132ba41768b0081f31fd4005c7f30015039623d8fc480e321bc39c81d280171fdc1cc880900160e6403885c301ca21bc39b882701f20ed465786531a8903e61cc807101ca1cdc43787f90aa6042407c82070cae3f542f5840681f31cdc608865701f104261cc80710b86039439b886f104e40b42a9824d01f2081c329904d02120dfc08f85170c2a178481941098e6e094c8b4879f0fc103e63d1820281cb03943fc8109073213fc07c8129030240fc3c8805d255a119a0c0c61509a6490c7ea8407058a1d6207cc0f902521df47ef90d504f21d34921840682131fe408480e507320604121903f0c2a2c2c269905d04761d6c5c08b8716f22b6434e81390f2638b44ec906b042e2e5a11dc4d320ba49cc1ce89d88303060407241878df234120c0c0f924c50426072839900e2170c39e87f906f2209c1b9886b021204a40c082cd057e0b24162825b0eb207ec26987908303101c32b814d146619cc9404129a1b643842038fdf0cae452a084c0e500e20e642e183730e7a0de4413886b24c6093403086150a9a134c8a58fbb246618fc8b48503042e12dc3c9847117022d547638b8716f21a743768d6481cb0e6403881090ff2060409480e509fe0b7a0c0c7f902120f9403883990476061c5c640e58ff204241f2839901ca06040dccb8d032f2e045c38b0b15e62b641e182db042612a20c3cb4516aa2c2c5798abd07862f820c0c39902121fe403881290302436c3be8d6b1fbe051c2f4863f09164a8a0c0c39902121fe420386572532195c8708fdf146504a62e1804706fa04a42038081058d04260388399032e1fe40c0823b05be065c3fc8181073201c411d85d50cda12445a28b0b046a2e045aa8a31153a2e1c5bc8b8d15e62af43768c9d0eba0f0c176810912f211bc67f844d0c1e244c48a8bf51abe2354182906d030d06060c0807d01021fe40cb8071073206e416f82c78b861cf402381d306fa41343479052837313fc1cc4181873201c4163823b049a45a432984d9214e06e44ec8dbf0cd6060482141b98732194c83581b90c2a4962163c7f9032e01c41cc84ff058e0b7e8d38b8c858f0e6439e804703a60df41a982e91f3a4304119423b8b8621ac30b884707aa44cc2a68f74832f0e64038873101ca065c16f807d058d065e1cc807105be09e4173819718ea01e20cbc4db08ae449411d819685cf438c71642df85be0e62163c08104f2085c16582c718ea0b9a163c2c71b7d0b9e73b845700f10b1e16391c685bf039412682de81cb185c07242df9d6603e48b492590ca613647dd81b91ab2429c91e42c793ea181c1d2424d8cae1812038c399101201c4005415d96962ca45b88b011e762b3a038c07108d60b7c0ae424387460e840a3814f213a045210bc2791b5906060a3833682bb06040ae8071073240b443782c7042e11ac3fc82e70f8e133c20390a7049a185430c903f04863e02267c7c3007e1f1c03f8605091a06540868cdf14063e8c81f8077255a3f7a173c39900e2060423587f9058e085c1738551099e101c93144cfa07e053451983a704e63f7a173c86f05cd119e1508f8085cf043466f8467207e498c3ef9271080e0b9c956807688d70e64038902d02ba06043fc857317022d145998b7916162bcc56c83c3085a0bb472f424d849a171c34844678d1637ba163c6530cae45a210bc15d00e20e6410b87f9058e101c28d810d08d6436403b92571fbe40fc95642c7873201c44378217195e1fe40c0902d03320b1c302879d08cd0b1e6ec9262842f060410b87f91f11085e038839910de171c392419985ce0a4414d83a0830301c41cc886f0e72074c02582170ca6195c8b482e303020de441382610d020b2c3f0418180e20e6443787f90e72074c10b863f0ca6195c8b482e300960b1c7ea8199058a06046ec825d0542018c0a383a709170eac32742c7a05a21bc1718739058e06046ec86891f99085e1cc807110de1ce40e9804b0ff240b410b807d05c6122c1bc826104c6066410f81fb214e01e47ef84ce891701c410b82e300fa0e64437873903a6012c3fc848b1faa06640c0825d0542499a245c071042e0e64437873903a6012c81682e30e720b1c0c08dd909161a260a38063066e09aa245d0330bd10b1e03e8081058e39f41d483a104ba051c1d24217873201c4437873903a61fe4816815d0e8a0de44138689080e429c6ce81fb03e2)) (q (ReplayFast.packedGroup 6 0x24c219bc3370c261fec02d833b014604ec3f9844907760ef2224c33700b60cec8e7861317761fcc09d8785171230d4096906b16363bdc3d687ff160e484c3ad842a877b1fcc09d833700b61e143ff8b07171230d40968b8306762c6c5ba83978eba10aa19bc7f302760cec58d87fb00b6028c19b8397077617c430f91190c3a35ac5c486c503ae08040fe8aef15aa1ffc6358345160d0eee83585e70bd2134c0a0814b00c635ac44289da872f0cdc0bf87f302762cbc5c18b6b0a821fec5be86f706762c6c54c8a6314562dd434e83bb0be2446430e827f171220ac3ae905b0f1a20cc6d8844913e227ec3ca8797124a26943ff8bad160e23fc440867d05ea3bb41de8159072d0eee3fd87f302762df45ba869d066e2cbc5c18b6b0a821bdc19d8b1b00b641ac2f387fd0b4a2d446f3847b15de0bbc1dd87930e962efc70f875d137226fc5c48c5d12ba3f1c4248499015e0eac50943bb8276016c83587f30bd2052c4ed85e709a605040318271033621748838878866f0cdc5dd87ab225a446219bc3370fe604ec5978b8316d615043fd8b7d0dee3bdc3fe8b51091a11ec50283bb0c3e4464217cd6b24090eee3fd805b0676028c3f9813b1dee1eb46f983bb17122c6c59785e9229a484c21e88b70eb612645778d6d1a190cde3fd87f302762df45ba869d165e2e0c5b585410dee0cec58d805b01462a6451587fd16a211ec1dd893117121ffc2f8882b0eba2c1c82d83371e1e20cc17a84410f2a19244fb90bb137615a4966433b8276016c3f992650a1e178427d81658ce23bda09dc05b0ff61fcc09d8613186a2eec83585e709a605943cd824912861ca44988771242610ba0b2c05b0276184c8358c350ff6059419d87190146114c30987190ffe016c2f384d320d62eec61a914d12321eb445b49198c262eec02d906b0ff61fcc0078011011a22f47c248b7a42635ac360814514c11c6602d85e709a64994931877d21ad114e940814b0efa221403b433b8ff6114c3ff871882cb1fec3f991008277016c3fd87f302ca1e6c12488b712320a6419d87710f463c3409d8df30d8a1d4c76491cd24262a6a14cc07f1286187c88c861b1bde3ab42aa87dd05220a6c14c8bc91a4601da19dc91902ca22dc3cd805b1262187c88c8def12720b1e756808109b20b1c03d8755019e2a6c19d493982ca016c45b89310c3e37bc88c87fb240a3d1c678808c923305943cd87fb0fe6092445b89391231250e83585e70bd2134c0a08def1b2924e63b887a31cea1b143a987dd15360b8c4fa491989422462498d06b0b4a453248cc7fb11db2cac7008b70885f10bc36248b780b6214e3cd87298406499238ccb2b16f62bac581870d20051ab63ff86759722203a290cb9f1605146e0a08bbd1096365227dc61d0f021ca20b2c16508a722f4405440f89da12621ddc61d25ba41ac2d2846525b23b320b2c7fb165634745bd40878d46059202dc7f30cc61954043879b0ff6092445b8d9116fa103c11b8b1b0e8a2e24356865f0cca18fc02d8de7087a146c1ce83bb109a3ba21ddc18908d21d5427d845280b709245be840f165e2d4423d8b1b16d61234577805b0775103e59786ff0de22b545ba82e30ee239d43ee405b887a2c6c57782ef07662df459782490a360e7429089131272268c4fc90b90cea126433d8957135a1c6402d840f10a51c6621e84690e3213ec8a9452192b6126429a87dd05761d4a28dc75b0ee247445ba8bf50d3a1ac21ddc2ef10562cbc5a8847b1532298c5158a030a422dd434e86f117ba0eec3ad851b23a22fd4675451b8eb637bc8e8815717ea1acc0f4851a8ceb14d433a87dd22a60b4456a8357084522de3fd87f3010e092445b88ed1016240642c86fb0dfa1dc47c18ac491db22dc3fd8b2b1016203c389870706822b4481c8b7091bb2dfc58b842b1605235e3ff8a7a916f1fec1538da719462b7a356c61f2232186c2ef8def0aaa16763aa82910fb9128642c880a877749fc1dd807888a70aec3ee43bb8d5a1632153cca315d5021e3f9865f0caa1fec331848d0c7e235c5158a6315322cbc6c88b6b16fa2d445c182a70a1e1eb423d86f70a822c6c0c184a1093210f446e8b890ffe3c6411a808700b2379a043cb0705ea0f9c5c48a9914562bbc79391d30c12182c1dd8881010e227423580e700810eee1dd802921a1060e2a086f708f625544ad8c1b192a114c4d18cc11e8a16743ca867b0fd615a40c181b30dc2301445b48dd8c3a3f1c6e78a0313be174c26980c901a601e45de920691af1fec4698da7173e1ffc57b48d3973e1ffc58148cd82ee20ba45ec6f50df62cb245dc47b01ce0a2c7b38de90fd61fbc2b487950dc22fcc1f78bb091472bbc8ee8edd1c1d223e583853719ce4a1456a488d85ca07ec131405b9f6a016c60e488583ee1b1242cc6ef10731bec594482f9882018c424829f0d891a3e170868e8a4316342c385d301a6148213ac01104ea47141d0482186ee40da3e8cb891eaa2c6a3e3d147101d1f0e3868b288f1b2cbc5c18b751ade2e22381c70316e91e1e35d803e8f0b218c3e9474590c24a2a372cb7517122b5458d8b07146e2bba344c0cf0d111ab66de85868d1f15543ee468b8e0e1c24562441d83621072344d001079a0a4c1d344d589aa2e12339c5810159193e0b890528c471ab428c46198cc6199400946178786) (q (ReplayFast.packedGroup 6 0x10f43f980d900ba051c762816d0a2e21243ad85a9171e1ffc4058b8315de2c6c5ba8b7d1f3e04d206cc06309f6054201fc03f01b10166332866300b2004206cc7f3007610f402d846308aa1fec06c810f171e1994331842f0f5a01e48df81f78eb6202c09d403f8fe600ec02d84630ff603640878b8f0cc6197c2df803f0c46011c3ff85e2807f016c01d87f3087a118c3fd80d9021e00fc3ad910102772e0c5778b1b16ea2e245be92011aed043e5c7850f0ad103663f9865f00b600ec3fd8463171e1994331861d04ea036408787ff070607dc2c484af027621443d6833d108e02347a983ab08a107de057844882771154231843d171e202c5c18aef16362dd45be89db160e46fc1f3875b026b466c4d68d76821f00ec06c861d00b612b479b8ff7109a211a06cc61d00b611543fd86650cc6197c2df8ec5177a210c01f88510c4646fc012403b80b61fcc01d81350be2446430d861d0ff60364545810f002e033c2c585a903ee028c3378b8f045a09bc09d87ab058d04ee2ab848f027509be06781fb1a463fa41d5880b16d62c6c5c48ab9160e43bc859422d9ab2444a0fbc50f0bc23f72087c7fd00b60364545803b026a1fec30e861b223217c43f9810f0146046c337855703ee09bc116879305ce12dc2c0829c85cf2e3c238880b17062c6c5ba8b8916fa20ac3ae869d20be20ca14ec66f140612ec09d807703f609c418e824b03a908b688c861f24f601dc24781f504e212dc5e98cce83ef01f4173848f0aaa04ea087c61d0fe6143c2f0828d0ce207dc0098f471ac23bda06cc03b026a0eec3fd861d223203640e080a30cde1ff411687f3007604d43fd8b8f00b60364087861d0776070404a85f10f261eac30c800f02fe1ffc4058a2b15322bbc5c48b7d16a22ae485c8b0708fa11fc4fb834701ce2ec4292422d8fe600ec09a87fb171e016c06c810f0c3a0eec0e08095223217c43ff8a0b045a05fc8808a2b15322e0c5b58aef16362dd45c48b7d16a22ae485c8b0710560ee434e875d13ee27e44f8834711ca0aac48e89811ef2159c0f08606845b44b400741c18bc219c4007410f8b7e13fa06cc03b026a1fec88c810f045a028c33781350076043c06c805b0b5208b408d87f30ff60eec30e85f1171e09bc14e87930c3200cc2388a0300ee07043ff880b14562a645c18aef16362dd45c48b7d16a242e4583882b0d3a1d744fb89f90556143230ccb8f10162dd45c48b7d21721a7482f429d8fe604d42f8861d00760eec116811b04de1fec5c7861b0aae028c88c805b0ffe49ec247807702763ab40f7829d0c3208244058aef17122c1c5a88ab921720d1c07388ee8a4b2474848426f9dee00440098d611e8d08b63f9803b026a0eec30e85e1051a19c4537852506c23bda087c03b026a0eec3fd861d0c36016c3f985bf0b1609bc05190eb02361ff4087411b80fe136485b410f971e028c2ab904d096e043c023811b091e00643e4822d067e178e40586e5170509be02d85e1051a19c413743bb8ff6186c88c805b010201f428787ad0aae028c3ff917307761a3c00b87fd140203f424785e30ce612da347c08100fa143c1dd80a30f5a016c3f982e701b201e42d491bf091e0a8414e813b043e18661c1825a8777028c02d85bf0b1612dc06482e70ffa123a09ac03b00b61fcc5dd906b0bce17a42698135252a42d49238f3f0b1a018c05783370776453403b87fb03ea1ffc74d8363071a16962908481a28e30e21ddc7f3029a0cec77b433780fa143c0a84135807604d402d403b80b6198c3328481066e446430d85df0aae1a3c1dd8a8b00b21864008800f00761fec2d2468fa232187c8b98d6b1d361eb488543bb866e0eec3f9833700b210ba229d1d317222bba217c6650cc6114a1ddc61b00b616fc2c580c9077601663d68058866f120432f805b0ff610bc94a90b5248e16344ef84db09a6412419b80630812169602d87f3171e04ec2aa8569901636422aac07904da38ea276c05f00ba28d43c884db242110be332866300b61fcc2c385bf085e114e8528d90885f197c3fd84810b1a277c19b904909a6136c229805b0fe61ffc2768555019a10bc03145558b0e16fc03c8555009212ec37591c11749155639a914089db1ffc32f87fb09021634057805b0b0e16fc3f98b8f0891120622986650cc61fcc287828d1b221864007801b0ff62e6c04644538cbe016c3f9861d1b9e3f1c2df827513be134c3fd8453216a2ef492e445388a612049704453815e2e3c3ff844990160e365b58b1b160e2d441c68ab884eb21343e74135a54e04d20fbc05b08c6446430d8201079a112413581f7200209d400985811fb109ae1fd826a84df004c7ec41f78102016c2318bb30cde07dc1378735236911261fe814d1f190ef60d9834d1fe90eee33286630c3200447ec433b973e235a19bc4391b110a6627684e70ced04ee3a080490975016e14c83370f360cec09d805b0fe6184c61a91cf10ce2eec83589430f9a3bdc2d2877124250a6619b879b0ff6016c19d80a305321dc43d18e750ea60aee36287dd05762a6a14cc7f30276016c19b923f17121e6c19d8b1b0ff6028c5ba83bb00fe250c14c85f10c3e446430d8aef217237bc2aa89f70fba24441728a1115a90eee3f9813b00b60cdc3cd833b0ff6028c1dd861f2232186c6f78f170d1e3bda1ddc05b0676) (ReplayFast.packedGroup 6 0x2e4401f890081b33c6c405880f1a2225fc37d86fd069e30f48cf813501b104ee5cf8af4822f1ffc469811710161bd454a8a5f144e2da45a78b19160a1a0c5c28097069e0bd44158f72826b2a3c47b4117972a4afa03ad23f0ff61eb403a86eb171e37cc3bc884d0d6d03de3bc8ecd0f0e1b2203ac7fb006a197c287880b007100fe4078d11069e01d406c82fd15862a9c01f8af481b32b5c55d803f161101d65668ab1007e2bfa02dc51d15c5016617a8bdc807722f4595870d16f500d602d8035007619544339020807704d488c80350f36187c6f78ead24f601643a2803b022e01d403b83e10ea62a6c69140758076016c01a879b0fe603dc09a91190c3e37bc0b88ead00b23bdc2b9880f06820d944468ef8807704d488c80350f36187c6f78ead24f617c401d87f300b6141c3a280d903c601dc6ca86ad16361ffc03a8b0707ce04ea0f1c7f300b600d407b8059026a1e6c88c861f1bde05c48348ef682e3152426c859c826b00ec01a879b128601645dd805b026a4a5453787f31a223bda09acbbb00b200ec01a879b1286110c3f98ca31ded045e01d80d990a600d202cc05b006a141c02c861f022d016601d80350f361ffc287807d00b6141c3f9906b0bd246dc06c9295229a162402c814502da07dc03c40d981b200ec2f4812d20d600d43ff850f00fa016c3a287f316362e24583882b07ce078c09a40d980b600d401d906b0ffe01f40f187c68077199433187f300b600ec06c8d911b2600442b98d1114de03542df81710245036601a80d90a1e00ec3f9805b006a03dc283879b252a21343ff822501ae42d42c484a70fc2365c16883850ff60c6c1d587c716362df458389ef15a901666f7806305c238a201dc03500b200ec06cd1190bbe3ae202cc7f30cca198c8348d90807700d402d87f301ee141c3cd884d044a3b1401a879b00b6141c3f980f7109a08943ff874500b20f7401d845508c619940de838304961fec03c927f0eb603646cb82e3043e12ac13040d98f8e0362112cdef00c60b843ed41e3a23e3b1493a807880b3016c01d845508c6199433187f3006a03dc3cd8745046e143c14685cf03c6235c374914f011900ee33286630fe6016c01a80f70f36089401d861f223201648b985df1bde49ec75c87551b2201cc2b98a9b05220974726403b806a089432f87f300b603dc11687ff0ff63c3401d858c822f37bc08b403b815e00ec1c6424b828a29da116d2a700b5089633286630fe600d411b850f0675070688e880c82a3223c58d414b808e404a09ac13516d5043e407929f021e33c4574413b96d62bbc58d8b89157242e40148f00826b12944518ab8821f33c41b08ab281f70a5c3ee40f78e42092206ccaef16362dd45be8a2515a900fe1b88047044900ee15384490dde0d8a01ac0350caa016c61a85b7007602a4782403b806a195430985e709a61fcc02d89d10f0a30d4096906b177616dc01f91f5220600ec33881910ffe1fec34a884b171e36543ad91c30fa100ee01d8f471dee00448db801b24c61c041fc8f28807f00d432a8c3500b627443c28613177641ac01d87f3007e10f406c87fb006a19543c28613177619c402d87f313a204ec5c787ff01e32e4440640d980221fec09a403f806a388402d403b80fa1eb42768336806b016c3f9803b08c6117c01f80d90ff62e3c01a80cf01e2070405180fb021e08b403f814b02a217a418a80ad0be215fc07b862304de0122116c00f1c121eac1639118821f016c01d846308be00fc01a80d901e20a7407dc22d0f2103c600a861d0fce03c201ac7f300b600ec23180d90ff62e3c01f845f08aa043c01a82e704960cf4338807702a21ffc02e827103ea1ff442b91b5215603ec26a812d07362c6c5ba8b89072e2c1a1cdc5a517cd0cf601d803f01b20b9c3f9805b08c6043c3fd833c849700ec01f80d905ce016c22a845f006a043c3fd84630fe60cf4338807702a21ff4051805d04e207d45e98319063e07548da85830496188a19ecb8f23dd0b9e02d845508be00d4087846300fa143c3d68079237e1e4415182a114c20c7c2c285e8806b016c3f9861d24ba076494a8bbd006a035c3ff81f7863e0c6c0f8838481b300fc02d803b08be197c331866501b2033c00787ad0ffe07dc88f8e13015a17940a280631c6608b615182a11a4507de88c85df045a38ca078c0cf00b6187492e81d9223e06f43438bbc81b3016c01d84630fe61fec5c7856900b600ec22a845f007e0364332866308c61fcc3d68079237e1ffc3c882a3054240ec2aa912881b32134879407581e201d201fc7f3007610f402d846301b21fec01f81c103ed0a761cd92052399070628781c081b3036401f805b0076117c30e85e9028a2ef41cd42758e122b4a06cc03b087a016c2318663007e1994007850f01b21fcc3fd81f7971e202c09d40d98cc600fc332800f0a1e197c01d805b0fe6187488f87fb0ffe03642318b8f238503665b58aef16362d4455c8b0707ce373201fc03f01b2043e2f0811a81b31fcc02d803b08c61fec21e80d9021e19c40fb813b97062dd45c4875d027507de231910082a321548e6410f81b21fcc02d803b08c61fec5c78455087a043c09a801122761eb40fb8752826b2e3c8f3410f971e143c8f740d980b600ec01f845f08aa18743e985e90a3600fc30e85e900761fec02d845f08c6)))) (q (q (ReplayFast.packedGroup 6 0x2e2c38391e281630bb45bc8b8d092226ec48880b10fea0d0c1e18b8106160c2434e86f1015e075c0f38ad90fee1ce45aa8cef0afa082412d858905ca4462219c5f70866371a27fc5c109fd15f65b190f11f2515e642288470f023692237cb7908de38045c544b18ebe4212237c491006a2d144ba846f16de13a42ba85f3096113a65a2855f096303e45b1446f8b02124401a8b4516f225d44d78a9d14d628c45c3825308de2dbc2588b8d24b61d7435886b90fd61a8434f81e9178e15e2237c9af168a25644ba8a9d14d628c42a084e909462e042378eb5182e1d7c3b087eb0e92221c2bc446f807a25d44d78a9d14d628c40eb81e703c207a456c8227161611bc35887eb0e9215e4727888688df24444ba8a9d14d628c43ad875d0ebe2e342be85f11d16212444e83ab08de0102274cb4512ea26bc54e8a6b14621b3434e8d77060a002c60b875f16c607842f9857c896326bc5a28b79092200d4488897510d613a425887f90b8e2c2c25a87f719aa2d540f38d0115b217c4393884317021d6c6bb44e996f22d142ce8b8b092200d41e18b8d01f213a45b182530abe16922e7c8470f02368a2d2c3ab12ea26bc2bc8575060e17c46718eb48b3b0bfc383921889d30eb458f83c3171a124401a8b4512ea16042748b6f199a2d8a2c0c581092200d45a28b79122226bc258807115b20d5c0f38cab1eee305a258c91112ea2af463c84b08b030f0c1d68b8d205a2c7a2bfc83113020f0c4888cd503ae0d0c176830b015e15fc55e8a9d14623c4c15ec9bb1302247415e457f8e66170425a85890d8a15cc43a877d21ed15ce3fa8b810e661fdc5aa807118262dbc30f8fc916c515a644280628acf1f14585455583ce1c143ae8f788a9324445a2846f1d8114961df8359050e1fe466a8b0a8a4315bc2e08f95194911d623a8479175d14765ab8b6116da17cc5a1451b908a210c1e98da28a2f3eac3b5450f9ab24512286c1a109a9141e0318c411b5d13b65a08bd1095a15da26ac667003619a225bc5050c6912be00d91b2895b157c2ae8b46895727dc4ba9180894f07c4110825e88a3005c07f441f86e6107c224c731085f16f4875441f8ff20fe402683ff81ae0dec2e0911702550fe65998abd16162b643fa87f717020b3c5aa83bb8fd6119a1cdc34b0426302468c43978cda2d5471b8898871f1fd41cc438d8abe2d8a1c1c86b108a210c1b8c62b03b10cee0f38d7f12fa02dc05f8fa6857f0de436941078e7a1f2a03ac7ef05f20bdc2cd8075084900365c3866d001a21dc3e7400d836619b458580e70b222e041a6800d0c3a16f47888dcf1e6e2de421e845f015e1bb434e9133020e2124468875b1bf50af637b88ba851b2c2c58f8af30b220eb41f381f6846f0c6c82080d70542018a119c66d0b222d8c71b85f7198d08b62f98cc683ef2bcc1268abd123a24dc707416587860b6c7eb841a82a315947e540a39ad61b2410081f921fa13dc031409d9d8e01d45aa4039807a128a01acb4524ee2de200dc7f300721954146801b0072195411987fb0ffa00d40fb8165013a2bbc3ff8b0716360bd45c4882b01462d045a8855d16fa0f9c11b891b0a6e054456a903716ea1a743f88907125e27dc1164233806a006c5a080390caa219c4318b831712059458d882b07661fec3fe87ff1b1e2df40518f19013a2c1c2ae8aef07ce0bd411b891b02a240dc5ba869d0eba0af20e5c34d1571059600d850f02c9006e01c8655051a08cc19d87ff007219543fd801b014607dc01a8ba10f3621740e5837125023f7c1ff85e9057e436c09687e10eb6154c25088dc86e31ddc51f87da83c71ffc0f1401b83ee00e432a87ff00361e6c101926686c70804362433d85f221f219dc7fb0ffe2e72146c0810f56046c26c87ab0072195460792670bde49ec95442338ffe00e443382328037143c3fd828d0ce2004c007808d00361bd4794433783fa304a11bc0390caa08da18ac7631f850b9e075833485c337846bc41f7807219546a740398fe600e208ad1ed022900fe4a2859a80731ff401a81f7007e1fec01c427d9852317420f85748237136489687590236005413e403f8ffe04ec0fb87fb007e028c40787c71722208424442d58ff6045a019c79700650b1e6788b00853b0bbc1d6838e84671fec5d141f783ee00fc01a829d04660b1c0b2429d8ffe0a72163c7ab09b22ee42f78d15028e0b5214ec03f053a215c16384d91bbe1d62163c29d07fa0b1a14ec29d0f5638145dd8d5906d2496214ec29d007e1814163c1f7173e29ea14ec03f04671f3c929884f2291073e0e78232852307fc41e90f884eb07fc1bb831884df11fc13740338436421a017c033005e3fb4527426f8c8e3c6a12ec25d170609d45b9425d949a184456a424b843e2e0c112cb730e0e2cb210fc2250e062cba0fbc7f3043e07dc6c642499802319211bcc3d124e08b61d98eb6844b1c043e1421f806a16443fd81f70a1e00e20fbc7fb007e143c051813b0ffe1484405880f0f8e1bec1a08b91173e122457b8089808e02220f1cb9f161105c681b8ad282771fec09ac7ff022f1484678880f069e2c0206ccc1303fa018a03ac6491f7900fe01a80750cca198c01f833b1b2101d63fd800a807f1fcc01a865f0ff601d431f850f0072045c12487ff1c0e00fc5cf8afa807f04ec29080d91016203c37e86cf06b6) (ReplayFast.packedGroup 6 0x1ce43fc840301f218cc06d868d01f218cc2f88207096a17343b9879b108a1f642a791328807100c07c85f10c661f4c19187f70e7237243fa87f316662d545c088950d6e2de2191c7f7064612cc19187d70fa603e431980db0be21f743fa85608fbb37243fc8aa515b62fa457d456186463c7c07c83230fae1f4c31985f10ac2398c7798e9f0fce2092191c7d70fa603e431985f10fea0c8c3fb84791b921fdc3ee882b0fe62cca40ccc29061e206467e482b8fce2094225918112e230a464a899f105633045ad8fb316f520ae68b8b4e904b2d2c5b9889916e11f765b38b49164e22543ee8b6486471fdc19147e78e661ada3eec7331ce10c8e19187d70fa603e431980db0be211e43ee87e715461fcc10348198eb6353413e47f1923625fc4ee8fb6861f26b4614830e8fcf331c4b98ae28fbb2b9c5f68b488fb72d8c2af91fa87f70ff41fd800e8faf1fd407c87d30fae2cfc2f88b3d0fee2c8459b8b39166a11e47d98d4319811f5e59c85f11b921fe43fb8aab15f22cd423c8cc68fa71fcc07c8a828dcf2b7c3738ae28fa3187c00547cf8b721e8c2c48ee10f9b033403b47cba0d62fdc03b47c984f60e9a3e1c5f71eae371a3d1d0f722b51e666b5878d8d8a1b0c100846500c51c7606b86290b1108961508204843f1c7481b407990662e3203bc07700f101ee405821f044901e603d8079001d1e1e1a78b0a8f0b203c5c54141828217b23c1c80319c10ec68558abc840f177c5aa83b1040d1dde5a085fd16bd1dae5ae8b4f15da2adc5b48b850c8206cc2fb88291a591d7e2db8ee68e8b03543a0c5bb1cc11ca62af90ba8e33446494a4709927e27c2383c73510411b9639a8c6c8a37146c620862d07aa211a367ccaf242a035491b90f68d6f1de442186c30a021ada350c7b508451a266138d768ab7211c3168dec8a0728a456542118fee11e20b5c2110d9a05ac06b850300c2326c2ab855b063244841508049108a2054826455b8d9a05ac06b850300c2155c818881d20990846366816b01ae140c06782110d9e07d418c878110322112281cda500c621241b7c5030b0d0846366816b01ae326c22a84830b0e3694108831922420a840248845102a12f2108c455206212f44118dec82d7326c06d831b063e3cdc2c4858b2062369431884551e9e07d441186cf0c4601fc0aa927881b70f44372886b10be21a406d8015002e1c24366816b0e0e084406787f706363ff41b7903110462094030858b0d1211a40a48623045b020420342118dca084442f886b0d421fe4116416b8e121b3406d80170dca21a442f886b0d420f440b5871900921fdc39492a307463b3c3bc87f9102a205c20386c300fe188c2ad47298dca0f4406d80a920e51c8e63d85768e430dbc18d471981b61b941e880cf1a460c6c10088251b4a1622384c6e510be3b2a108c0db002e0054372885f04211c1e06d801507a2313c05487231ff9036e372885f10d61a8406d87038ff203e4116c7f716aa38dc23c8b6f16162d145b1822d15791a7e360858e81b71b9406d8c7707a2206434f41d18b0e1624281863681b71b9435083d110761c1c80280db022b09cc6d240db822a074414980db02f241ca06dc0db00c60c6c7fe850110461b0a372c3d1108e1c0c37287078c3a03e2381c3d1108e1a3c00a8ded0dd301747ff46e587a2211442385050d1e401414b8da500c604540bc81d11ff91a861e8837b18320c6418d80f901a2031c350829300c61b944228505108d1b961e8837b0636034460c80f9018e1a8418c81d10526217c3fc86e500fa2ef4367806300fe21a42688d570ea11b960a992a323251b3e03d807900ee01ca350c3d10d411ae60238d388d4344dc823469f8efe08da347c3d118411a1e3ae8dc6862b0c544404683853215d2339c7791e11173e43184fb89f6146a007c073001e3bda27dcbd50b9d119e6be86e28887187427d914a84bf119c3f58410811b190466340738fe645a2012c72b18fd004e4368627190d003e0098011001e0094039880f10160d04375867306ca0d6c046898b08861bbc12f81ff1e8d19ce0098011001e2e7c80346718f0624f2337c5b7145d073e2e080471b920df4327807f00fa41343eb8e85039e098a334d0f122321e6410146678b763b82062c0c5168919968848e2e8cc7035c812465f8a020c7c8f685850c6919565858b55157a1f1458f4649a09a01fc29186910d3205d404743b58fee1fd42e187310aa621bc1da81df010240c48b2852f097d191e05780d50aee2d121a4cd5902f60d2228bcd5902f61b241a4c501086e402c0314303873a0d220b1ca8900362a72001cc3d185220a42af8fe3106615d4147816309de22944458057118a253c4e386470006030418185171311000e001809b1f59191e614855f0aea13bc225876a8a2b20a400180990bba3d7c28a84c68c2320a430846198c821846585801b15f9181e3c392a48c0b16e478243a596162c7c17a83a48bcb2a4c4bf423396c6159411943a59c462dbc5858b8d16aa2af458f8a490749178e7128b8c8bc32d245a985f7168d177e763801b08f116961d383a103363f52256c3e50742388a23cc479095a2cd22ceca45168d11e62568db8827b04f48ed425b85da096a0ddc21308f21e54371419182e606440dd458195e62c2c8408b8c84b70eb47578cd081630c8c17f8b790162)) (q (ReplayFast.packedGroup 6 0x2b645c08e51191118865948adf161a2b146448b2a8aff2cec5878ac7167a32245704573840e1c7c434928b001515a610387390e6e1fcc1fc429190d20a4465b4567963e159c55e44b792fe0542103c773040d0e36056807685832c7c1778af285370e345a242078fee1fe43fa87f310d2210c42285f103860a6c030862b0c4218bc27e8479040e036c1608b1f001a2de45a28b811616394417a9194840f21a40bd82c1040e0f6a14dc7f310d2210c422817b00c6076414d87e30e8621a43f98dd7096e18d42de8724896f1fd4434928b0731070e39588690d6d03de39681c281471de474680f701450fc642384b71089074e43581d286c30d841f845618c822262239c0d113250d76398847706ba0f64239455d908639bc42245259b463fea051c65f109100263478779204e3084004817b0145144e3c991068a0f2114423878f1b45128e065807688ef1e3c1b1428d8cb20a32239c37b22a10fc63bc8c21108605ec031829f0a2e3cca1dcc3b901f244cc26e8ecf0a56081c04843b98eae18f44fa9133040e3b3a1b0c77f1086301c280867286bb1cc4283428d8cb6003a126cfc9167100fe01f8940844f1e0c5c041c98b7221bc25a410393f6269455e8b33170e15040258359157a0d845c58959123a244458f83b905de296417f8a9d14d628c460e830b1eca075c057858d087a128c24c810308e611dc23d867b1702164c1138907161609340e483f0850b2e345b78b630bc6371c6948fb281eb2c7c17786a7096a0a3456c80f50eb63a5c3b88d6b0efa2e341dc8d0d13ee2444142858921ee21d2142c0af01a6419418540f5851a0bfc361846501ea2e34259861d1e6e233476740f58d8a075c1468ad9163e03d455e835718d617c42c480d301920a1207acb1f07721b140eb828d15b212d42178b3305de0bfc1ae83091226224c07a886f191e2e1a146cb1f0ade1fe458585130d861b14232845d03ae07f40f9806300ee03342c485f10c622e3415c8c6b051a1492289c42f16662c7c353875b1d2e1dc45c68b871a1a144c4fb4525868e2af2289cb8d0fea1fe45c0857f161512ce36186c50c7a27d46e0852b0ea506061e1875b0ee235ac5c38bb513fa225c0c083e51b7e05b4335446f8f3a1e7c007445b8de622a476a8e86880b3d5c41944038dda1e5492f87b884771a9c3d8823b15b214443828d78862b24dc4fb90d120fe0c52116c07f045902c6058846e87eb0bd411e8e34872f2ddc6788b7e871f33c45c043898ea614ac3ab433198a2318c15442fb8b2e166c3208a4485a70fd47e642c581a605ec2c442a985b61c1411f4291a26621a43179028824f17041bd80d5024d0a365a285c1083e2bcc25a8a1d08c62ccc585862902ea05e44188875078632f44fb8911130233540eb8573009a1b4c09542858b0e3b842328d6b0ad22762083c07f0102101206fc2db036619b45b18e371ca219e44cf89a9130a225c7af89ff07120b4a05dc00b072e026e2f98b62801b1cf404d8af30176037c5a287f70ff216f425a8869050a1fd400680470c9e01fc16286230b0d003606f8b450b7a1cf43fa809b15e612d44348b870ff22c2c3fb8b5501762dbc55e8107001a0a32142c09b0da5041e5b781b316aa039c1a182ed14d628c45b18e370aca0544663897f130e26042fc8c5d1246225c4d08f691fa2149414240df857e15bc07c856f0fee177c39e809b15e602ec71b80de81371cf41bc80db0fee2c7c5aa809b0fea37243fc882717022af458585bd0b86177c00581071c6e39445bc869d0551026e3fb886b10d2026c5a287f50ff216f45c0816b107e315c0ec409b90d61fdc2b7809b071e38da04dc7f716aa21ac5b7855d0ade21a45c380db163e1cf43fa800b17022d8c2f982fb157a19540d982910cf22de44d086ed12ea026c2ba42fb8ade002c72887f717022d542ae873d008e17243fc845b16162de417a869d23be2f7421e8ed681bf15bc3fa800b16c61fdc5aa873d15e602ec5b785f305f637243fc886916160bb41a180df01c216644bf89871302248c4d083310cf2103420140df8b92011c39e80df1962005c7fc807f091e146217dcb6316de17cc2b787da817721ac2e184b48137112c434885f170e1a7442f886b16660afc3fb8b5512ea157c2b78577088a10f401189810baa02ec2cb8471013612cc72885c9163e036c3ed409b94d6241c04d88831ede0bec57980db163d02ee4ba855f0ade15dc0578a9d089a10f40118981135e17543fb8b550b2e11c425985c9157a1f6c18e80bb03ae35ec45444b38e7a1fe425e80470da90dc681383710ab5081e3fb80f90c66081c42f80db0be238dc23c91fb01f218cc103885f01b612cc579419b874e0e840cd8406858b0b1482644b38ff203e4319820710be2d1407c8633040e217c58580f9040e18cc42f8b6301f217c4103863310d2217c23c8b6f1c6e12cc4bf899f16aa166433c80e1034e32c474e44b381f218cc103885f16aa0e1c07c85f1040e18cc434885f08f22dbc6148d01087a1d242b18c4d130a38dc41f883b01b62a745c38403077e12cc2ec812d0f92144c09b88df1116137c727863516f201745ed4513813a350c49544b389c610a44528961098e14ec2898d531e0d100e54e8a6b068630a42bb8c5d05da09f466a8b7903ae1ccc7664323925619dc09b850b12cd081e3e983230fee) (q (ReplayFast.packedGroup 6 0x46e0058b8a8207006c3bc8771002202943be875b22322e2c3fb801b17023c4400d91b9163e2e345b78b5516662bcc37b8d0d020627da008c015095e1dc408d8011170605b41ad8aec82db0d041b28170828b0d3c5824011802a006c5c5811b068200540088b9b235a1c3c5689039054d046e00a87710236203c5c1411b8022005408d8129901e2df208dc01b002a2ea45c540dd9ae2128c18d40ad8572296458e4011802a02b408d84d90e9a04a400882290036200c0ea81f903e60372094c11b0efa439208dc0ad0efa3f7c0528129028a05b4329811a82db3bf40084145815a1e9c7908010825309dc16f40ad802a1df47ef8d6b015a01dc26d85ed02da200c00d8b8b01972e4c40740ad8efa35ac00a801b0ef21dec05686eb203e200c73d801b0682483c71c8b8a815b05147ef85e90cae006c32888030a06032c05680fd10422e2c07ac489101d03767258b8a802b1df47ef80dd002a1f3c07c40dd9ad603743fa800b01ae181206ecd6b0fea002c77f8605014a006c06e85b90c0e033607a8af2814b1df46b58147014a13c407c911902523bfc30287cf019a3fdc3e445039716476440744ff95e22e248e9880e89e3006c2788b8a89f33844951800e89e3029400d8ca315e513860628bfa867319ac8b38c0e825304a46b581470efa44642f68e110e9a0ea41d39197034631242d084d4825335ac0a381290f9205ec2f441299ad6051c61b877d0ef21f2c27080771ab205e409440a59ad6051c3be80a50e9a17bc3be8d6b028e1dec81f92a31be20ce400740a5814a49b219cc01b1f721dec6b5903f24c637dc0bc831b067208b2270c7cb09b217bc0b7814f00c6132c03b43ff85da3e92175c6950d361964175419381a6187c2c441278f26430a07fc0d506f601341ff80ff0fee1c5c2328c19235e0c7207fc12706f61704699819309fe3f6c07f449581aa168a22dc189147640543a8444b85da1a741a286f31d05102e10983450de63b7a156c90905590d461a5835086233b4c18842d786ae376c48782d687b315e41e98bd51b4a210a1acc3d906350d4e17681e71d790d461e182ed1a790cee414897112ea24fc4fb85d70bb63f8c2708137078a2f7a174cc7106110b2669d8cbc852303547cb426586f2170406a904f23ae348418e4257993a2a941ac8ada849b2bfc30c8afa84932dbc56c8e59166509060bb829f062e0f6a108c2c90461081e1ab8bb7078615544fb4083957a020c6348cc883871eac3d6800e8137026c5a2415d986623e202dc7f900b5039623d8a9f1981016e02d82070e72070c39b804d0ad21fdc38b871f052203942b987f30c45016e0ae805b0ae6081c39b873903862cec5908b37158e2be434e8d8b08f643a487f89bf161e2514816824c82bb081c38f8e6480b71fcc02d410987ce0fd202dc2070e6e2ccc02d815d0ae6081c38f88690fee404471b810882bb070c5bc405b8ff203942b982070e3e1ce40e1805b0fee38dc816862281cb15cc10887f9052215cc10387370e72013438f86eb038621a40ae85c10fee039438b856500b62d645928acb15ca2bf45ad8593068a0d420aec869040e1cdc38f81c30dd61ce4148857302ba1fdc072cb4b16462bec5648b4d1622366c072878915c505763f787eb0aca2c945658aaf15fa0ba45ad411d96aa15945b1410996aa13c45c0405b8fee016a072c91f1802224c48d89ad0d3a084c87481e70482125477d405b8ae6081c39b871f0e72070c02d8291141603945948b23161a2c945958dff0aca20b434e823c81cb016c1488573040e1c7c39c81c310d2039458a8b4b16b22dc427c8921128a3f24643862716c9039602d8291040e1c7c39c80e516222b8c57d8ac904ae2d32072c05b0522282c103871f0ae61ce40e1886901ca2bac58b8b5b06a648ac2b2882d075a2434492893f0722099464387730eae17c48b640e580b60a4410385730e72039456d8ac115ea2bf42b2882d191103960e182070e7215cc02d8291021211ec34e90e915962b0c55f8565105a0392084c9b918ba04242b28ae50a062c4a084c9bf128a330202dc2070e3e15cc39b87390dd6070c23c805b166a2cec5908ac7167a2be4349821308f609244c1405b90d2016c81485f1040e1cdc816857308f215a4080871f0e721bac0e187b1106204245238a0f16522b7c5918ac514fa2bdc5958b2705da0d14109840b089a0474489891517ea224c619835505ae1d243b6411d889a079c6ed8e17061a206405b88f308b50426434805b205217c410387370e3e1ce437581c3023a287c52b8a8d15d204245678b4b16022dc4965834508f625fc4c18987051230a462e895b1802248c05f8e7f1bb605746b188a8823b21a402d90290be2081c39b902d0ae611e438f87390dd6112c8c0897112ee25ec64a8bf512b6245c017855925a2047466086e708162b2208ec2071916112c2b9871f0e721bac4348aeb15a20bb47488ddb085a1d6c19d84df0ab9016e2b98479040e1c7c39b87390dd6070c434864f023a016c5878b11161a13c458b405b88f215fc02d8b25105a18822bfcb37105a15fa02dc479023a195434e84f100b519562258a0b15d62d6c5818ad106a648ac41683ad121a427c492875b07221e6c75d44f189e2225208ecb1516962ca45b884f9023a3302327c1c3040e1ce438f857308f2188e5798b79163e) (ReplayFast.packedGroup 6 0x47c1da86910d3205d40318243097e0ad4293852f14010ed62e18827076a40c43f985c30e490ed62e183b4823f170c41387f3023e130481886d2823f017c2e188270a0246243488f75023e0ed629182b58b861fd43fb904c818b21bc2e18737104e03140efccaf0fe61b4a062c55310de1cdc2e180490fea1fdc32440978fe6025c038886f076a1b4c0ef40978fe62a745188a6b00b61fe45b780c515e61fd43fb8373170211245aa8ad901ee2d14005834b021643c471b8ea11c46025c7b940c58fe62dbc02d834307860ad4012846303ae0314174861981f243c2304c2ed11c9059e0b38b0a8bd334145c345e58bca3c6a128cb5504a22c2a113c8090dde089a2f0ccf10b4f2e7c90d8b8089f313e42d1c14d17f1168618e820118920c6a2cec64b0c9a22d2086d263021a134c3ba861b054d164e6d283d71b4a080418f8da5040218c462085850d9115fe3e38b068af32bcc103cb8d16f22e1c1038ad88ad315a45c34573a1e22e345bc8b81006a2d8c34e85fd20b515a65c68b791616428456c44fb90d613ea1b0c7971155002600483608ac3084c08440038bfa000a148c377052115761b68c188ab318046f1452d8a5a149c2f345558aca17dc4f985968a33198432e800e8a2b0a3442e44c98f2a1ecc2648f4c86031a744d68c3d1312314418088348a1f0f0c7f1450388e23bba210c6c50f1a08040fc813c83570fbc0d5842089e31acc02184ad9a5e26d2255c86b0d6d12365f787ed1a3111ae2f9856088631cc4636442f88c60ad2216c5f70c822fac7e443338af2143c813407580ea0cca201c7ed0db20cca1cfcdc517690e662a9873b1b2d0c361868b1d015a006c521430d963e43ec58f886300360c341cf8da30c56100c58a8c2107320a5414f87ab0eae145c26e4403963e218c1c08b191aa22b743ff8af506862e9a1cfcb1f1ff60c3618687ff163d0c363bc8b151d422c6c57a834f0ee60c321ccc01b14862c741c08d5107321de458a8b190fe61ffc58d8b91174d0e662ad8f0b0a490e063cd8c870c5a368c946855a8677169c2ad884302ee2ef2186cba716310c166bc8f7d228501b62af88290bb6175c28a813700da131a181c2690399000e61480031fc10bee17980b706190b7e58087011609039634e80e48117022c19d42bd869a0af2164c2ed08d50ae63f68d6285631a7420142a780360c0a09cc69d027101ee404807a82cb0d5c0b2425b8686096a12bc6690159054e376830480671bb401940cf8f4a1d4203bc0cf00ed050e0a180768293052403b40c9819201da063c0c700ed053e0a78076815302a403b4095812a01da00bc01702a5067e2f988ae832b00443bc875b020606e406687f70fe62e3487887330ff22bcc0ca81d70d8e10f45b18b450bfa12ac5da4195a1e205c65b18b0b168a17f41768343059103363fb81b90e661df46b587790ee203342e080d306fa1fcc8ab8875104d03360dc873302061df46b581710c5216e409e858903a21fcc0bb87c9019905c63fc81b90492040c0088d6b02ae1de43b8875b04ae1dac5fd819502e2286c5448ae516c22d6c5298afd164a167455782ed0a820f0c0d982bd1e9611ac49b89a10c120fbc2118eeb084d06565a98ae30bc22c8c7c58aac82e315943208171130226840cf81951661067e32085411f6619ec2fb819e84ef17dc046c56501190926399842e82d305cc0b487c883731fe40c0c77900221fcc87881030efa35ac3b8875b04ee10c411481b9170e388c5798b8d15b20d5c5da818113f2357c09e8248845343c45c382a7045109de3b887f30ef2040c008875b08922e1c13b82a7971a43c45358a31153a2e045798b6315b22c2c14d8b450bfa1be4176861707de00ac1f690bb016e1e5474942778ee21de408187f308922e1c00890f104532e345798b6315b22c2c5a285fd085a05920aec57502ba08fa0cfcb6d03662aea0cacb27164a2aa457b85f7011905c650b8a190b3233040738aa8827b18a43e741038fe6040a08dca431065040e3fc810306e61dec0858049207e00443be8d6b0ef21d6c3fb811b027a11e40b883e5095a0e8c13c8637027e003c80086c10d7a0b3c2e18547098105c68788b8d17022c2c5a28b6315b22af45aa80e7042629242fe83351e6a20ca0b6c6f91af104f606b86290b721a7c800411b8ef6040c0858779207e046c3fb8b8d002243c43be8d6b0eb604f41d183a102de18dc0a1874d0cc6400403b851d08f21b044198b55087627dc5b7847113020bea09ec1030ef6042c81f811b0fee1dc41b98049002235ac11682b102da09e43a6839f080e067c0ca813d00ee05c4800904101ae207c40e8479209a0b3a0b8c779002238dc6b586c10d7a10ec238848d085e18cc28e817d07022d520b6c22d0ef6040c085903f0fee1dc41b9804900221df46b583a70b4a05bc31b87590cc6400418d90e708f21af440f8519059d046e13d81f91b7e47240cd410386e61fe43bc8771246900466b580110206046c0b683990fa242d406b86c1195216220b6c7f50237046c40184af02061dc40b8880f10160d040b6870f206e1bd4568417180362e2a08dc01b1716040c3b8880f06820d3c582880b0dd61c3c81b8ac08207046c081801b0fea2e2a08dc1031946200c5cf8ada82071dc4439801b0ee22e1c00d8d6b0206046c00d81930b822e2a081c1030036))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2a055c7f700122e1c43787f9168a016c5c6800b16c617f414d801716662b645c086ff16aa04bc23d8abd195e1cac01a8487195901f600b8b3315b216bc2e38abd0fea2e0437f87f9025d00260ae88170f6201f45bc8009024e02ac3fa81b902ce27d47d090430ea614ac3d782cd206a0414335416780fa2de40fa815c824f02ac0ae807d16f2059c0fc81f48157057403e8b790156059c093841f08421e8c41182010b4206a6364845d00ed059e03e812b16f102ae03e8b79015604ae3fa81b8815701f45bc8009171a059c0d480ab03be2d8c07c812b0c0902ae03e8b790012057456c82db15e60d5c0b381af002e1fdc5c6804d015602bc09590f102cb185c760412b81f2184c1ce80c8815702ac8788f0501f102ae1e1835705b6059465e83e513fa225c21181a70256048c41183750156088c36241af971a2bcc1e182c1035e07d640a86c483bf17c42fe8b4508ba03242c441af83ae317c3fc8e22835301f45bc815d102a39da0b3c01702b105763fc8017166601f45bc81270b721fd45c087f716aa11ec3d881b900122e3456c87110cda2a745188a6b1616084c0978abd01fe2bcc25a82ed0c0e43c45b1811d0d521a8c352923505b6065c1f283ef07da05740dd86e3175a1e4c43f87510ea638b404a8273086e2f6a0aec3c3068a26e44e08c3d1246225c65e82b90846180447181b4825f2c2c5aa83bb025d049e00b812702b31fe41fc412f96aa2c2c073847b04260a2c5f889870fda248c128412780fa2de400480170fee1fe43fa8b45171a002c5b185fd21e22ccc5aa8b8108f62c2c2ef8ad90e222a745188a6b024e0dec0978159123630a461e86471d3220da0acc7ed0696084c15c8bef07de0fb445a859d0f2a119a097d0e90f7a26e2093cb0b15b20d2c3d88b45171a002c5b185fd21e22e042ef8b55153a28c45358af30452185c65e87630eca02fc4fb88a9123a0ae40b3400990d632cc004407d802e2ccc56c8711009a19b45188a6b00fa2e3443584fb0ab60dc475083ab15e60b6c0f383571422244c4868c5d17ea224c5e08925126a009c647823f157a1fe42e387f71616388c5aa8ce50416083c20c80e101d2069c091887d111205dc470890507b64ad413f815904ce0a7203ec07d1d421ec441886a70ff215a2062c43d0d4e2ccc3fa845b024e2e0203ec6a700fa1fd4418801716662b6438887b11702031495287f7023a04bc0d78af2825f005c3fc80ff059d03165a280f90ae501f600b8b3315b21c4441886a700fa2d1407c87f50ae501f621e87b1002e2ccc56c87110eba01f441886a70b721fdc5aa80c504e609ec87b85890fea2e048618793147601dc2bc40c5802e1a9c3fb8b55087a2ccc24d879321863b2a054c43d0d4e2ccc13c849b0f261ea48618b8080fb20c43538b330fca296487880f90c263eec95287f7087a06245aa86b1248626ac0078c1b04f2126c3c987a91c3e2e0200bc66d15b22a745188a6b0922170c3fa8b8102ba2de400b886b10de2e340d78b8715e601f405490f10016181438e92a50ff2117c22a806324c601dc139821103ea0752054c01710de2e1c0ae8b7910d62e343ae87f517022b6437984910cda28c40548bf5135a27e44e6823b05c102a63fa8b8102ba005c437886b035e2bcc56c866d09222de45c68b870eba1bcc34e8c51193e1ac40eb80a9106a0eac11c40a995b22e1c16d8b8d0eba2e043798a9d146229ac4fc89fd1abe225c2f487c104761e5c273854312d625b4458888103520f1c211834b1d8101f616d875d0de61a7475080ad07663ed46d98dbb13ee27e44f88795135e357c4928c51193e1ac43e081db09ce150c4b5896d11fa22c4440826707d604bc1ca4017802e1cdc5c3815d16f201f45798371171a1d7456c87f51702170c3fc8b0b042648d41a5813906621e4c0eb881d1fe2410418c81770a9a2f4c13d80a90d9e18947ba40a9971a2c2c5c38b8115b22de4379869d00162d148788b63015217f455e905b0b2a031c21e847109a210ea054cb4506960b6c5c6875d0de61a7454e8a6b21e22d8c14d85fd00f2416c85d89f713fa113422282f9135e225c7be89e880fb005c39b815d0fea2e042e182ff035e01f427d80c5015106be56c8357170e2de45c682070eba0f0c3f489e682bb1cc400b87310fea2e0456c886b10de2e345c382db0df206e436184310d8a10f40058b4503ae2d8c14d85fd0ff22c2c1a5821302b9040e3a987570a561372062c0c50fe62bcc08f81030e62118c0dc86c2823f1fcc72890f1061a21ac1ec41038fe62de45c08ad9040e21ac31383d906763a8408e8c8881530a6c31140178b861fcc413801701520e0c36940a98b861fd400b811f0a8e153441380c50fe602a400586130ff248d4369903f0b4640d400740a98b861fdc3fc87f5002e047c2a3854d104e03143f992350da640fc81890350f5e412c3a88dc10979005e00b85c303be209a03ec1af0015005e08f854d0b8603143f981030fea0dfc3fc926903721e4402e82a1052e0a8c18f9235074216940cd83a72392280403e80a91f62005a081c049023e151c2a685c3018a1fd41bf87f90fee040c25e848f087206e400c8d590fe61ba41128063063e0a5c82286271402169491a41038fea35642a682430206156c23684a91035090e6ac801908ae11543748225208a0c7a08fc5c3104e) (ReplayFast.packedGroup 6 0x53c0f789a704c6082401e8cdd2121005e00d810b16f22e0434e87f900124464172861b00b62e3439c8b0b0be22ccc3fb86f116aa04940938af302ba170405889f70686005c10182730f26169464280db137202bc62e858082bb2d5455e804b068e039c1308209214633ba093c73904ca012c4464125857e0022085c10b003612bc09280088217042c093815d02d6002c0af911882d7006c084415d80360024084410b8036049c0858785003600240ae800a824f006c3fa812682bf07f4081415da232187c19b41279716042c40741258e6612ba085c011003604945798127010a07f488c80f902162e2a093c00915b20d7c5c541258682006c0af815d040207fc5ec8009095e04940938d591a6105760ae832082bf006c0af8b8b06e600220afc1791012057c10080630a0a140425786c282bf0d0418c815d9ab202120a0c0c702570d9c55e4127824a40fc6ac910f010904961a0831a8217006c17f91e881ff14ec3218676809316a47ed8f3f0b162874024807700c6121407f410997162e1c5cd85a68207004404240fb8b26426a06fc645033d036e2c4858b069211a204dc17b02ee050426d838c802f005c58f40978032040a03cc7f5032901d654d80811b81009676687790c7a1b0c6e0846108ae020454d810280132b640048b6f004a01d43988079170e11245a280970d8a03ec084835d01b6491455e8ea101361fdc06f4109804a01d439880fb012e1b14361845708c2002422483b901f212ca07dc075004a1cc404b86c50d86115c230844901f627d407c810281f7009403a80790e62025c3618461089203e407d87f90fea042c91a40fb8012009403a8449168a1cc404b86c308ae1184362820100c607e42518b8d0c32138421e829b0aea25d44fb883707561c843fb8158812f04ac03a4079804a01d422487f900ea03ec57987f500160a6c5b1805b171a186400484e1168a00943988b6f161601e42e4837b0fee025c5aa8e3705ea057c04540798012009403a87f500160a6c5b1805b0c3213845a287b10e6212445b78abd20e22d140d98b8d153a28c46148975133e27dc33c867d20fe20dc03c8643078a422c2a240fb80b62e3403a802500120f0c21784e10c3232f44fb8549157a3b04176809680eb009403a8af30fea03ec2de810900b61cdc5c687f907862de45c0869d15b21bcc0f38b0b1a061ad4489843d112630042058cad007a11c425e4109804a03ec2de8b790fea2e0456c86f300ea2bcc5c382db024e3b0207dc7f5001600245b7809b168a2de45c08ad900ea2bcc07d8b8d00b62e1c1ab81090ff22b6416d87e916f21bcc57981e7153a28c45358b0b10e2084c605844d047e0b5c47988f9135a2694264835482132b645bc807515e61fd45a2800b0536002407d8b8d00b62e1c3fc8b810d3a1bcc0f38b0b020a0bb4109857106a623c411f89b90f6a346207dcb6f0016026c5a28b810de62a745188a6b1062186404e40ab81561a1a04ec1e706ae0f0c65e839f05d227dc3b482f305e22444188902280eb1fd43fb8ad90ff22c2c1a58b8104262de434e8025001201d407d811d013a036c7508e510211027608e8e3716c60dec2e4834b16f21a745b78b8d1c4a43c42b08ea102ba2d143de808b968a2d54518897f133e02747558f071d4a19e407080e90116069c323812482bb035460c858b08be40fa07dc37b00161c6406a8c91183101d65aa8ad90ff22c2c1a58b8104262de4012800916de2a745188a6b00922af40d980e702b2002c2de815d171a0e9403a8b8701f614d42a7903f24b20f9419a892111aa26941de84e50cf903ee39b800b0b7a142482684bf08be0204116852d0a5e40fc0cc819b01f6446203ac0e70696084c37982db0eba01d41988139139624cc0f287970609057601285bd0ff22e04004805b01b605ac1d591d482b32af45aa8b0b16de38dc08e82330ace036c5c640ff89fa12e2055c5eb13ed01d660d8bc1192a00cc03a402582b21fdc599800915b21fe4585815d0b8203fc57980ab00b62e348dc80250d4e1c2c0f380b113ee0f0c681891317ea3004618875b03020d443f286b5087a161c12b8b81042633ba0c0c5f10bc60e742c48587019249cc234402582ba02ac5bc87f9161603fc5798ad90fee016c5c68b5516661fd43b880251702075c4fa86ff042611ec0d78d02815700243fc8b0b02ba03fc5798ad9068a17043fb8b6f16662d5454e8a3114d62e1c388854105b61fd45c080ab042611ec0938b7903be06045c681c9032e1b2404283ed087a38dc0c1849883bf2de40048b6f07b23a5c0e488151d99072656c82db0e22075c4fa823f0ea623d43c989cf1ae906e65de89c4835f1d4c4de891282bb1fdc080800902ba059e5b78b33170e1fd405d415d8fee2ccc0048b6f025f1fd409740bb968a02ec5c0412f80b62e343d88b4516aa2a745188a6b1702002c5b18fc9000625fa093c213068a079c225895081573a841d691d480fb2dbc63e8b86802f351c579400995b2005c599807d0fea2e0437f80090ff203fc55e87f7025d002600b8b3315b200245c3807d0fea2e0437f805b171a2bcc0e4872b16f2079c3fb8b5508f61fe45858cad13723174681407d8fea01f45a28009170e016c5c6886f002e2e040058b630bfa02ac57987f7024e2de439584b4824f2ccc56c86ff168a1a7445c41058c12)) (q (ReplayFast.packedGroup 6 0x2439984ab002d002e00a803516f22d14599801700121fdc3fa8b550bbe2e0400586f10d3a2d8c0188739102a2e1c01e8b8d09f60dc458f82c11ca2462c76887b31ee100f62fe875d197100c65bc8b330fea2e04378801500161fdc2ef8b550ff22c2c0928b45002e0024018807103a615cc5c340318d3a2ccc378847b157a012c073828b17e22a044bf40159666005c004801500de2e1c018811f00b621ac5c687f70fea20545aa811d17021bdc03c8b7900e61d7401e8af280f31b0c362846503e607f409e806280b7005400b806f023e00c45c385b9166600243fc87f70fea04945858b55023a2e0441386f70e662de434e807315e6041417689f11da21e4c3a8818900b6161a039c7f517022de434e806f170e2ccc37b87f716aa11ec00a811d0ff22c2c00b811f006216e40048383171a1d7403980c505ea161c58f848b21ed01be00b85b9001221bc39c8125104d00c600a8017023e1fd45998015170e00c435382530fee2d5408e806f15e62e0403c8ec080fb26ac4f886b3106a075c1d591aa80f300c434e847b0d4e1d6c00b85b9001201cc17a8b1f09f6122c40d836f0f2101ce472894113562514359828b03ae0ec2037c03117021a743ad80170ff22c2c08282ed13e23b9421e929700b7189c5db8b8c807b1a7423d8017001208d45188a6b10d62e341808bb5078626e44fb8dbb18ca26bc2be8f6f0d620bb41798441043900c603c8b78802b005c0188b79002a002400b8613010a07cc0fe87ce8063005c95286130b721a9c0c48fbb24723bf490e807316aa02a43ad9043054d005e3fa805b007a2e1c0378b6f00122e043fb8b55002e2de439980cd04921b143618b3303e607f421e845d08ca1bdc0318d5b0f9a256c2c489a3021636940af40178fee2e0402d803d170e01bc00482350d4e1a743768083001a2ccc01880171b9e06242f385ed247229b40a38c0f0372053a018cb5508f62e1c5b7854114d62a745b1811d1c6e01f47e48d65035a06cc4c187970f2a00c2041c03d170e2e04376869d0fee2d5402d856f16de28c45358b8d0eba020c5b185e3023a43c41428e370156101485d905b08520b0c0e387f912920cf45854083807a2e1c5c6875d17021bb434e87f716aa016c0378b6f0012005c2c3843d0d6226cc46a895d1ab62ccc506805b0ff22c2c0378589015e2d545b783bd1579016e3fb87f500121c0c1be8b6f00de03e45a2803d170e2d5471b805b104e02ec599800d10e9016e01e8b8716de0024399873d0e4e2de45998e9f170100f65b7805b007a2d1407c84e10536022c041810d15e5022e01e806f001203e414d8b6300b6138415f8b45171a1ec45b78a3114d62a74080812f15e61fe43fb8b0b1c6e049c00188f7011504be01e805b09c218645c68cbd0fee049e4fd89a513ee25d4080806f001200f407c8b63168a016c5c68b6f16aa468c783843d0a6a1ae40978b32807b016c5c68b6f007a049c55e87f9161608cc7894127807a049c02d90f116c600240378b8d0e722dbc3fa87f706fa2d5471b87f90b12162c0e78501166618e41f982c50aaa0c6c579412780b6178c8788b8d015e056406a812682b3016c2f190f1171a0434093c16515e504363fb8158807b00240378b6f002e1624057810d163e48e426984db02ba2af40d9812715e6035c01e8062824f1fe412d8b0a807b1fd41bc87f9007a049a0aec05b04ca064c06483dd1bde018c172927c821b01bc00b8589021a2af40c98def073a3fac7d780c900e609ec0a690d90751043600b87f9161601bc2c480af0012016c5c68b6f069a1fdc5aa83bd11a231748408af301ae122c086926510b6463a037c7f502ba17040b18af30ff201ba03ecb6f16c638dc7e48d4300f9058e0ae8163102e0cca0b1cb6f02ba170455e81b3170216f4599856f194a00245188a9d171a10b45b1801702c62e1c3fc8b0b05060af458f89a10916452c31f807c82c72e343fc80090e7205742de85c100960de44468b6f0ade32945998abd03662e042168b63002e16ac5858283163e452c0868a6918a505765b78009168a05742d885c9001a177c270808315e61fd400581598ff205620aec15d16662dbc08085b5025e059a0aec7f70b9901be5c08abd16162dbc5188a9d0ade16ac2de8521194a2ccc0ae899d12662434467895500de06cc6818cd1171a2c7c02d807d0c7e110c71b406f88f62c2c55e834716de0bfc0048235146229ac54e81b3077a336c1438eeb060e07dc21183ed07de01bc5d6890b11020b7429e86f7081e2a5a0afcb6f16c6178c7d9415d88f6039c1a38bc1192a42441458f67250e360c8bb40db94c628ac5d740b9886a14ca058c7f31539005e00d810b16f217c400487f91616005c5c380f90c3a2e343ae80b104ca17043fa8af3170202e44d78d77087a162c05786148173006c0858b79002e2e1c00480f901620994579861d171a1d742f890b08163006c00b810b01f2187430991190ff217c42ea81630fea2de45c38b810dda2af45b78b8d16163c4c0d9834d0eba09fc004823514d6039c1418b1f09162bcc7d486151e960b244fb89f9017214ec29f83ef135e24746af8f42802f03e43fa861f002e006c3fc91190c26049401ec01b00b600242de8b6f05ca2e3439c8b0b0fee2d540e78abd01ce0d3414181b3163e122c57982c907ca3e6c77a858b08aa) (q (ReplayFast.packedGroup 6 0x1f6430807c858b1ff423c42c181aa475a15cc299089d04564248115074107e63cd88610ee633e489983d5180e386a04bc779012e07e492e84651d190ad629c87950f710abe81f84650d920c5c2c642a1863e0c6c0ff90de804b0094150402fa0ce44e42db802f1cc1016e2a9872d0fb1013e13c827300b6003c26684d7009d094e12982b4844b310c112425380de2d7c12983651595094e160825316b201bc5af8367155e34fc410425384a60abc15c8afc84b716fc12d9294858301bc5af835b15c904f6074813c857f0fbc08e408986ee1cd404442bd8e6a43aa15cc06f16be1bbc4018b5a856b01bc4078b5e855f01bc1a78b5e854f2d6400d8b78854b1d5c3a98dfd0a5639f2150c5870b12117c3e68062853b014c2c186c8853701bc2bf42978b12161c0698465105d046e3f58c3d130a41dc08d40fb88ca03ea148cc3b0a6d0a3e6d282950c621e6c883428986ee37e46e585b301c228845a8407da27a006c34783d119f20fc4420807d23da0ddc84e4285868240dc55041c7906620dc83f828f09de071a141c21b07da0cba0c2c7b50372106c0c2842284ff01bc5be427d8be21d7a118c5b721ee3b9a117c753218e1f7a108c22f046208441658e2c84cf02bc2bd426589c60c8a04cc55f13ee27c44fd8975127e26942bb85db150e3a9404c80c082b702640ad813680af150c02b896e84a30d2c4df89c1128a23ec44b89eb19ae0942131c4370d85072605b80bf0391098601f89b9064e3192017c62702ee0a8c01740978c5e369430e8271012d096e023837708e60a4212bc007129d094e0378e72842f085c28a4251913e0432124c1b31a55090e2678cc084772b545838ab91b1e1044597423982f20d620f3c7ef0fd2306c64a81e6846726144bf42098412131a116c0d51b4a20fc114c37722f1089603b8588843b20ec9068bbc841721241528da48413258c08e420781aa0ddc0ff831c83fb16fc2c7409b829a3e341d1809b07c507de3cb878a83eb053c2f641f380f223920f7cb6b16a22e2c320801b16bd079e195859a805b015c01641df97de02ca0e9c3c10839073e60d8bc10919072608f80ba80d3041405d402f86de018a00bc02f00d1003600b800c81b7005c06d41c7802e3c92001c02f002e000a04ec017005e02720dcc02f002e0d820d7c0170961067e0178017061d067600b83148337005c3f84199805e005c23a4197805e005c7434195802e0af20c9c017005e09f2089c02f0225063e00b876e830700bc00b84268303005c01790bc82e3005c01792b082d700bc00b8e5a82cf00bc00b8d4882cb005c0178f7282c700bc7444021805e005c010415f805e005c5e1415d802e00bc1574159805e063a0a4c02f057104fe00b802f1ef504f600b8424800f00bc003412f805e21fa093c02f002e38f2092c02f1105047e017887c823b00bc00b8bac821b00bc00b88b4820b005c01788b081f3005c4564057802e015a066c0171151031600b88808177005c45240b3805e21ea058c017180902a600b8bb0814f11ec1444093935e3bea045c68b1d022b3a042c4891021020e5be8b1b15aa47cc583407d87a23e641f84079833a2c6a038c6fd16f500be03e8a63101e00bc52d807d14c60d3c4018a40805f01c40178a4f00f2298c1a78eda80f301c4778407397a609ec1f04071805e1fdc527402f94d61fcc0388a630dde295c37a8a5f0ee2020c53380710dde295c37e8a390df6291c03c8a5300e600bc6368a4a805f20a42c8802f0bfa25fc6148c3d1a0210f436581ff197a28f2041c0710dde295c37d8a470dea297c5358861203901c6405807080fb1fcc5354079803629aa039cd3f00e3298c037c7f3001101a617b80a680cf0ff41d083a3027e016c5de8be50ea1019637586c3171d016e13d8273029204fc2688062805b25a4263401d802e007401688a6802f005c0588a9880a7164c2c6846503b20c7a028c86d0701013e0a18062802f005c407403d86d602ca00bc34f14f201a4033806500a6013c02888031c32202c375835b14ea0d0400b8a7119e240dc546403581aa42ac0fd9156802f02c400b4031980e1d42012c4550b0d005e8828a98802b3b3400a84770ef21b0c31e802509ea47846d2925c802b024c922400d801a18042ff88ac801b20dc41983c70ece22b2005c06321ee315a004c00900161cf40068b8d002a0f0c00b8b4501f213a430c8b631fc627c43fc87f502e204145c081d70d3a2de40ca86c4802f0024005800d171a01bc5c3824916f21d7400b80150ff22c2c1a182ff0b861fd45c0803121e23c1495280af087a1a242c0403180160024037824916f21fd45c0869d0fee2d540068b8d170e1d7400b80150ff22c2c1a182ed0786170c5da83c913ee02bc782857c802b0024005800d171a005c39e85c315e60de43fc87f50fee209c1b98b0b17022d544378b790d3a2e1c3ae86ed002a1c74018928303f62c7c05690ab00fa2af45e08ce6806343dc031845f252d005600b800900161cf42e18af306f2209c43787f517020dcc5bc8b870dda00345c6875d0d3a1fdc5aa87f9161628c45358a9d168a03e4274861916c601f42fe8c1b11ca416c419803305f20bdc226844513f2220c6af89650b3a0ac4263840480170024005801506e62bca00ac00b002a002439980310c322e343fc80f90fea05c40ca8e788063) (ReplayFast.packedGroup 6 0x7a40d981630559016e3fe87ff00de00c45c4800f0eb6009c008801b1c6242ec1298b6b1b8e27c449f81ef0bb602840818b5113f626944fb8981135e2dd41c38def02ae2c1c0a882ed15722bbc068805b00ff1fec5be405b80de2d445b58b0702a22ae40f78cc1165e016c3798ad51c8e0a2202dc2650d6100c63b98cf910c2321c01881f90f3605ec8ff40318ee621843cd884500620762028c2cb0ced01364c285db187a046c612838b1311009e03f806f0f36003c3ff88670ffa0144026809b0ff6016c28a80110036094c5838b5116362dd42b283e70d3a009c1cc808280ff1e6c00787ff009a1fec02d82c710ce14541a781c117c60b8c3758db510b1016e0378b03173e2df2026c06f009a1ffc3fd8b7d16060d3c0378129009b01bc1f288670ffa1ffc007801b04a61b3402683fb07020044013855300fe2c1c03c8b5116362dd42b2869d1312020c48d8ce700b62ae203fc79b001e1ffc43383e5009a0fec1c080270aa601fc37586ef0fb21f845bb8b1516021d6c168834f0cc901fe00787ff10ce0f9402683fb0702009c3fe86cd0aa62044042807500b71cec02385c52099009e3fe806f0036094c02d8101002219b403f808f010228ac03c8b51165e2c6c5c48b750aca1bc41d9869d07ea08f44c488e5120e086c10c80eb01d224d44d5892919d60e441c98131004e238405d81b505021062013c8fd023e3bb4013408f80de2c1c040c859102101fe037807f09422c1a03fc34f00de006c129801100f22d445978b750aca11ec378869d1312098202dc05b00eb01bc8a381cb160d016e03a80110536013e037804f00b620e45ba407580de15945a888592385016e037804f10222dd2027c06f0d3a120403c8b5120ae2ae2026c06f0f36219c3fe87ff001e01fc32c854b0f4201343488697009e016c04785d121ba017c2c69103031202e202dc79b10ce19643ff87a1036e044408c8e1d1bde386c05284d70719013e03f85c501fa023c92690dd02d20e3426b84830a6501363cd87ff10ce19643d08203205a152c03f87fd001e43dc027817902ea05bc0bd86990f92016c3a885330eb6013464c8483046d0136037817b02f217c42e8804d23ae4b02026c06f009a21648f8405b80de152c32c88670ffe1e84816879b040643dc027816f02f60e9c3e481790ffa177c2f88011010201fc00784d70e9a0e343ef87d9045e03f4375873b049e42a40788b07165e2d045ba83ff15dd013e3cd801b0c7613dc70d404d80de2d445978b4119722dd2007c04f10ce1e6c3b88751015a006c8c1854b1b820134306800f07fa349a026c06f009e219c3cd8771015a460c2a587510036154426e87fd00b61fec3ff809b10ba14541c0863f0d0a1a0432d826d00ea0b7422886eb0e5e177c026808516a22cbc5be8b8916821ddc053823b015e048a027c10b015a09e43cd87710ea2013c1fe800f0a3e213c8c1404f80de042c0a080ad0f361dc484c8751009e1ff40848f0d0d921cb4397804d04460e8c189903f079e0c5c27b8f97059a172a084c10b015a1e6c3b890990ea2013c08484f522621ab20a0c1090ffe1f1a03ac77100e9042e3cd87710ea202b400d810b0e5a01d636280751e19042e3cd87710ea202b426282bb0dd6202c084c7fd0f361dc43a8801b021213cc28f84c509ba1cb4131410980de28ac3cd87710ea2130c353801b0f6204240088b890206042c718898d128e30b44ba89fb1682071c8c0410b80de2cbc261801b04a62d440f785650ff62df466082330205042605687710f3621848c1410380de006c1298b510aca07bc0088b891c62175a056c771080102963a9804f0ea10046037801104a620a45c481e321e1026e43382168023006c0568011029a026c0a7827b014a1d646d690991f6213648cc8406814b01bc00d80ad0022053423781088137006c05680110baa029415385e10011004600d80110012136c04d85ec8023006c056801109f2002404dc10b00e717845bc40118282006c0568073003602b40a0814700122bcc04d909905ea00443088b79044e400a04dc01b015a05040a381a503ea0c3c3e58e1102060b4c00781a30342026a081c06f1c221f2c00d8af300120eac2ea87e90c220a8c0318177071a03840d0800f04f20ea41f283df1236317418491e503ae089c08182a6854709cc1518752861f0c3c0fac01b001247a400d8141015a01ce81f83cf09a601cc1b481f485eb303c33584d92331050600d80ad0282134c26c874f0e960ea41d390db207e003c1fb82f4861f006c004810b16f2089c40642f580360bd403784fe85eb0bd430841418bde01bc00d80ad061e14c419c81f51fbe446442d83a9074609e428c8b8b0a1a0e347068141101d0c3e13983a705461d5a0a3c01b171902960a6814709b6029436d920300c6132c00743058b7e43aa180c80f06b64b6a17acb9f00110bce0378108847b0bd411e8cf68413021c2f9869d05ae26244a08e5301d626e44a3844d006608242eb42f188f615945ee42e58036094a132c42904c90b86282836e85bb1d445d584d1143a018a16bc565179e166211bc0fd0719060e81f823682670bbc09989071eb101160c18343084601141df8068859f3a8458d400980122e2a012cda50049014e2c6805308ca1b0492e42cd9c5a36b43b882af0ea2013c1d142cb818a4182164c5bf1e55)))) (q (q (ReplayFast.packedGroup 6 0xe403a81ab2036068404180770e8a027406a81891b4a163421e824b04760b948ba8e3f026204044c189811abe256c4d08d5d019e09fa01cc075035603540c48da50b1a069c0ec845901c20d0418e81f1071a04b41d5901b0e8a092c12481a10476026404e8077010601e4167832500120b948ba882d026204041c980391259069e03a8341183106261eb8228819f020c2a082e51f6619ec2f884170b1a1d6c0c480ce807315044ae89a51f6619ec2f881a70b1a048421e8038811f01d40d581a10476023a125c109069e0932124c3d11831023e1a7808f160108ee03a8207035508de1f682be846716a415e422f8bfa1ca2104c47f041108ae04e85f71aa906666e181990d4604920cccdc30dbe1b7410d819882c7058c7ad812480ff01fc03b422781d603a406d40b59926041406d80b50175088e0428083012602740848432842f1be437a809e841b1cd418240e386da038a101c93f121907e6084808305e201da0fac31b063e07fc05041f38ce20a3c67641ef88ba1b0a0f3c3ab078621240424089822202240d541b18b7e315a0d6c3d10ab901a60d881ad00d1078e23e84450bc9077e6928d0883971fec0e3c003038d07262db82bc838f016c5768aeb02322ea20e0c5fd0abe41e20ddc6c30d921cd44fa41b797522bb20dac55f1cd23f8a0d5c48901320d2c04f41a58f7613ac3df400d9052003205cc60b0171068e3f681e6814b426405241a1806a096a0cbc5d50c69064e2ea84dc82ab17540aa41798bce094a0bac83100222eda0b4c831002232f20abc1931ed5053e3f681de829b20a4202413d81d604f2005c5b70015036639780d880a7164c029401b80360b120a3c6f70569007e00f81c8828b0d340d541418df206ea011c023032d04ee1a19080826b0dac2534131828a024a094c77d06c5048e16f809882370d6c0888803253e219400191e882331ffc088406f80de0a42089c06f054104460378452821701bc12e410980de07ba081c06f03e501e6037807881b701bc06d406580de0192080c06f049503f6037853681e301bc75340e580de1292068c06f1bcd03060378f18815b01bc89540a780de08aa050c06f0709027e0378ad4813b01bc5b5409b80de21da04cc06f160d024e0378b82810b01bc5c4408380de2cba040c06f0ba501de0378b5080db01bc5a0405b80de2bba028c06f157101360378806806301bc3a3402d80de1cfa013c06f16e900860378b8e801f0024001c06f0f62006c129879b001e009c018801100b61fec3fe80210a3a177c026800314562dac5c48b7516fa2d440f78b41005a225405c80ad087a014468040038bbe006c28e801104a61ec40368003072d01b650f8cf11445000e0018b3d19e22cea001c00300ee2d92001c0031c8619046788b4c8007328c6888003133e19e433b880f082620dc4fb89f1013225d449f88bf2302175c4b0829908523182016c06f0bbe006c28e801104a61ec45158b6b17122dd45be8b5103de2d0405680b9112a2cbc39d80512302111403689a1133e260461e898512063664016810280db01bc5158677150e14d455c8003008e25fc28184ba80a325c46148975192a267c4fb89030cee3664165404d80de177c00d851d0022094c0508a2b16d62e245ba8b7d16a207bc0268b4115aa02b434e80b9112a1bcc04e80a70176033417e88d912c2230c1679099012a01b44b88c29183632544cf8c1f00a101b60378b4103de2dac2769181018211145438f1500d900863fd87fd00b600c4013800f0f36008409a804c80ef33c45b3404d80de1d4426b84c30032004400d8b890206020c7188947014a0fec4fd8fc0804301bc3fd8031004e0044007801b0136008403b804d17122dd456a8aef1c620d44913407780de08d4010801b04a6003c01380310ff600443d8807716d62e245ba84a51c6220dc4fe88970ffe020203bc021001e009c3fd809b009b203c678835b15d1008600d8253001e009c01887fb0ffa026c02d879b0f620084026807704b6128203bc01b04a61e6c0138031001e016c3fe87fb01361ec4010804d1a2233c4559404d80de00445b58b8916a207bc718804d1572021404681b321322c1c695807706d63a62026c06f16d6096c1608b2f075637547e4402180de006c129809b0ade00440508b6b17122dd45a881ef15aa38c403785650d3a28ac0108095013e42644bf804d163500862b280ad014e02e405d88d9004211f4777897f130230f44c289a111ee176c4958136804303344a686f30aca0084092820d01ca113c0498efb20b2240a05cc3c7036234aa056c76722b21f0c4cf86aa8127008406682cb129a19dc22780931341029e6cc8891193d027e71f8565013e3b8c4a089470bb5028688e880a813701bc5be8b71194634445758ab501363904568409b80de2df412d88ec811f380457b408180de129441b89f712222bbc5be869d14562c1c22982ed19aa241c0f081e90102058c0d882ac810701bc00d8b89163638c4081870911ed016e3fd805b0eb600c4013800f0036094c3fe87ff01050216037801117122c6c7188ab903de0ecc1244083822e01bc0088b8916ea2df47188b5100f21a7403fc5652175016e02d800f0275016e037800f16ea020c02d869d00fd020e00d82530aca363a040c06f160e15ac2b6855f0fde28ac2528aef08a60d44681811303c2) (q (ReplayFast.packedGroup 6 0x9fc34e821303c602bc02c8078815f09fc10985f30abe324c01980af0ec201a44d0897511ea15d435782a8815f09fc01980770be6078c109869d05b6157c66381390f2a09440578a5501d6089c08281db113613c2057c0770be609fc0f1869d0abe324c07881651312239416b8e5313420fbc47989ab01d21134752815c80b30be417b8059023e1d8444d80910086077a02cc2db05f20bdc097811f113a010c02c81d703ca281c04880af0e45016625686b2805f005401380770192027401b82e5002601b42f9855f01320424663805101a209fc34e8003012600bc1678079105a082402c402f86ee00dc172801307a2032c033929d23ae0c643ad81c30472065c0f8802f018d032e00a827f06ee009c01b82e5002601b404e85f30abe0f4403e91d70632008405781d70aee26c460a4053802a027401b82e5002601b42f9807702122254029407d806e004c03e4015806e1ffc06980cb1a7e0052065c0d307a2032a069c0cf05aa00da068c7fb006d033e3ff8036819300dc4318370806f0024012800901920bcc40781a71902200c01b40c9a2360022061c6030d05029e2af8c29130a15dc0ad8f5e81371de44218c2102f61d4c3a88295180e018a04bc80b173e048a048cea50176180c781408b8dde2aca040c75703260a7c28b406f859e0054383871b01fa027a02ec021101500e60d2803880af047408280c5035e11346bb404f918e04141f680ec809708d4018403980ae1efa00cc55f0bf5004e00c80390116004c2318779196606ec90f4013809e00640098039011607cc3bc87fb0ffa09fc041809305ca027402d8077021215946608d5512fe260c2f88c5d12b6079c6ae843d0d92075c3ff81111e8100f66a58090807300e43ff808a807300f404b827f0032022c0e58039059e004c04e802705ca15bc088806f013e012c01080931b1e09fc04c82cf05de00cc1f3869d075a20b4649856520ae040c1fa8989047a04cc499890d043226e409e80e903a60c2c63380c3118206e2025c09900320444013869d03960b3c17782e510c232dc147893d18b6361c0b987fd105a01dc02581f90aca052c070823c808f0fa478e403d8032022c08d8097000600f201cc08b0ffa00e2019c03318060a0a01cc08b00320464009804f0212022c8978077013a009c01c801903960b943fd827f0042029c023809b0aca25fc2cb847d120638fc4cf891b07b21a7464984910ade066c1418151027a0f9411b805103c2252c2df821d057214a408a40478026022c8978039009e01dc3fd802704fe0084084809b0032072c8978093135a054c009809d014e1a7417285651926011c7778d65130e26043cb8795124626847e88069023a17d42fc80c4808f00640e5912f012626b40a983d90d3a027464982e508e211fc06480510b7e0874741805d0cfe027c6d286310c5e20fc0eb804704e6020410584bf097209542c28f96819315946638d0701ce17d42fc89870176248c09f40a785da026e3ff809880d319e433b80ff0a7e01a201cc08b225e00640e582e50026040401c8c930106009c04e80770126042402985650a823f2423d869d1aaa090c4bf8d650bea26b43cb879502a601a201cc0190236022c8978038812f1fec045c01900f72bcc6518008809f0064012402f89a21d42012c11b101d004e01787ff0026002400c802f009e009431385b70b0e1154730866f00f6034c064800b1006448c5de827104820a940ea407b803200bc401810e804b189c2db8e6100ba0092027c00900f600bc313804f0b76199c3a082970b0e032406986bb0d7e029c3d181d5052a2122027c019060100be04587fd0026022c017808b10c6189c7fd906705ca00640888097013201dc2b287fb177a1de45ea877f04fe05cc16782eb105a0f9c2dd804e812f189c0458ffb003204443fd87790079023e416830c80bb0f640d8821d2269009677a805d02ee0f4c539802480bb448c3e4805d0049022e00480190ce902062ab90490f561d5201ec021102500b63778b7880330064016880e807304044094037871e2de200cc08f066600644318008803300e40498333006e009c04c809b007a00646d28631107e08b404f810b05b6425c3fd81d7052609fc34e85130735014e3fd827e8033035404e80931e7201dc00c81d90342020c172858d0ff610f413f8fc91e46357200cd2951092448c02e80d50582425c1028019202a163201ec0390666026c172809d0132014401e85f1011a363a01ec0390666026c1728099007a0b3c3fe804b80a201dc2b281090f8900f61e88c7700ce448c3c0877f030606f406b80a102fa40040f8814303a216343fe8455010100e68ba8008806f164c767877900a6025c1e881d904820a74112402d807220141a08039019e00dc5508189025a00b4401803d0922017c0df82ff0ade2a8411a8367156633c4849402d8c5e012c04080d1044a0b84232822103e204d412c8803005a1f548a24037825a18bc0c4805f00720d0424a80d5035a15742d6808b03e2163427a8459006e0e340c88121048e0cfc3ff91bb020e055426a8178811704b431780d50342033c07d808b1015069e1b28ad88343117c0fe41898e8a033c1b380cf00262adc096805f00c2002c68e8aa8825b033c01c834103b2157418d831901ae018c0fd8aa0819f00e4047c7ff001100e60478009011e) (ReplayFast.packedGroup 6 0x71c0548111014600bc64980e5012609fc04c82ed007a005403686a70a1e17f4040801313ee27e44fe806700d61a8c352891d1302357c44b80b7017a021c08f812f11c6239c464801f00561be436880b3065e424414383ef046e03bc13792b480571a9402281ed029e01040154045a1a241ec020c795046d007e3b18765003d00f6051827f001e024c03d803d00421bdc10b8083039208cc04d809c807b01ec0e380a901460264176827f001e024c649802f02220b9405380770aca00f4013804713ee27e4488891d12b226ec0228d5f1a0604ec1418fd10d461a940eb804f010611ec0ca8041028e043411388e9029242440f686d720f5010604181d7004e09fc049802f0eb61d8c3b286c9009602d421e88eb028214e445080410939013e7e882ed0506324c01784630d8e1b2439a875b013e00ac0a487950219011e051807b038e02a4017800f012609fc04c82ed05ca029c03b8565007a009c0728c930222013c0238169010a1d6c3b180cd017623a405c808308f6019435186a5024a03a40258cd5121a2f0464a813f0c96167a025c1d703da012c3624065808a019449b80a48173028c03d82e5005e071c00781690bee0274054809304fe026417680770aca00f413e8026807b1a7401e8174815f1a74459803d807a27c2054c7ff00f5029e3fe807a814b1a840c281610189028e08d8ca3001e06dc57540959b86025204dc07705ca00bc10686e500a21ffc3ad809922b212da04ac13d0dc5024637e86fb1589023e0c58032800b00140534089800a08ba043c00502c501fe002807e800300041114085800a1562040c005036901f600281c080df001405c406b800a0ba2034c005033900fe002803e80cf001430b4065800a3b4202dc0051b75016600091ca80af00140b34055800a41fa029c00520b500ae002802a809f00141db4047800a2ed2022c005120d00f600288e4806700142eb402f80020212011c005072100660028832802b003c0128027002a0024010809300020014042806d05ca17f413f869d0eba016c82d883313ee26bc4ba8c510302000404282e51fc201b200ac7fb00f5003e012800e802700141e5860f017e0aca008c8030f8d00160088001806e000c01b87ff00b2024c01b82e5002601b42af8c93002a072c04c811105da00bc2f98001059e0eb41f38f6b000a3ac448d8935133e33dc7548047083603fc086810505b2232c04886411e79000601b801503960b94009805900da157c04c82ed022200bc2f980670126324c1c380011ed602dc002891b126a25fc4cf89cd01be03fc02b805505b2011420d83ed046e236c4b181370ffa015417285f301fe19b404c855f192601dc0848f071e361fec13f893b08fa07742638cd504061762002c03705ca004c02c806d0abe006400a81cb185231742ba8e8f19a9000601780150222016404c80930046246c49a897f133e273402c803705ca004c03685f301fe037c00a81cb077e157c176806719260064353883100660004002804f0b222004029827f0a7e02a433e840d203100ce02c803705ca004c03685f301fe037c00c801503961de40f383bf0756157c17680670cda324c35380570ac625ec48b82fb03ae00f47468ecd09be14fc37581970cfa05bc20a87c90f7e00cc04a405780b200dc172801300da17cc00c80150396157c17680670d4e20c43fe804f8be603fc06f866d0abe324c03b8109198e28847d98f07012201a4027853f1ba60adc141832f018a063c3dd820f13861c52011c019006e00540e580590ef2079c1df838705ca004c036855f01320bb4088802f0be6019c049866d19261a9c4188c290ac615d42bb843d060e008c032827f00ae020c223843f018a03e40c780cd003e24143528219039a09a403581b919ea26dc0cc405780321de43618015006e0b940098735037619cc1c484f707f6405c0cb405380020bb40628045119208dc08e81b301de0854196403d818a03e411b811d11d60cbc10781ec805f016400c8015006e0b94017809c80671e4c5d5402f90c6146c2838d9f0ef2026c7fd85250f560a5404040238032005401b87790f4a00f47464019806e000c01b801305ca00540e58059004e014c04e80d1012600843ff827f00da17cc2af8c9301320444176803300ce008c4cf80df01fe041401780bb00ae26c400c402f82a6309c017402380da157c176806700661a7464989ad1852055c0cf81530ac615d41d681af0046057c47e82190605019e05f83c11ed5016600a802480a700dc3ff803705ca004c069806d0abe009c64980150396026408882ed00061fec2e78093004209fc167808f00661a74472890707ce0eb44d5890d12520c2c6c083911c2e02dc776817111fa06ba017c1e9077e335200ac0370ffa00dc3ff801500ee00dc172801300da157c64980990192027408485f3198e01440178053059e01e441683e70006024c3fd827f08d6021c0418707011201bc04f81651236248424986a5185226144d283af018605ac7af4053802a027401b82e5002601b42f9855f013201dc0848cc700a20f4403e8275012606ac04f82db0ef2019c05187fb0386075c13f8751014a084c10b84c3189e08fc1f288f311e226145e08d410bad00be00a80770192027401b82e5002601b42f9855f013204246638c93004e014c01781ab013e000c049810b01a2))) (q (ReplayFast.packedGroup 6 0xb9a002c003002200bc009804f019e030401b87fd00ee000400d82e5070e027c16d81ab04fe085c03680990eb61d943b180050cda002c00e80bb001a003c0e7897111e224cc7f08e451a150036008804f000201b4067809904fe1e4c3ca87970ea2130c082800d028a225c4c8401d809e0044009809f05b6033c0d5800100da01540148f7c8017000c0088013009e00bc04f827f042e033c0d580c1070e00dc3fe80050cda1d8c3b280770002006c172806d0132002c00781cf13e223c401d400f809e0044017827f019e026410982db07da003c48e89bb1a321b8c04a8402801f0044009802f009e033c04c83ed000201b42fe898d139e27dc3df80550065002e008804f005e1d6c06780370ffa01dc000801b04fe026404f82130356085c3c987950f2e1d44261800b001e24744dd8057066a1fb417b813d0dc1003e0088013005e013c01b82e5019e06ac000806d04fe2634034800d0371002e008802f0026013c13f87970f2a1d8c3b280cf0356085c04f800100da02641f78237020a031444d8055008627dc47a8d0a800b0044017804f00261d8c3b28077000201b417285fd019e026413f809d0212002c03780cd0176227c46c80431a1623cc03e800502fe070a004c0130022001c000806d0e6a00f405c875b087a00dc17285fd0095000600980030022013c00380cf013209fc0048001013e030410b81ab05b6084c007808300620294053805f00e6019404380bd03ae027411f89d719e5003e00180130022033c00080c1000e084404d8099005a118c02880b3009201dc02682e5001608c404e400b84ee004a000c0110006002400380cf005602d4028800b0106000401b87fd00ee00741678047001e01ac03980a5004a35ac031825524fa017200ec02f009e0044009827f019e02640ca92bc8003000c008803705ca1ff4000400b8e6a118c05c40098022004c0018007019e1d6c00480c10016011400f80470062028405281ef0151002e0098011000e033c04c827f013a00dc1728d8f0bee023402c8051005a020a004c011005e013c00987630eca1d6c00380cf013209fc01580b5007a01ec364805100ea020c375843d006e0b943fe80770aca039c23d819505163d4449b89830f6e1ecc29c895b180205147be849f0dc6086c00e4007800600bc0088013009e033c04c827f004e0024010875d0d3a0b94005806d0bfa0224029801905f20bdc222844d13ee27e44f880071376357c155893f12d20ac406d84c7001b004c2fe855f011e1772005c003009e00442b7802304fe009c34e8021019e02640308077001a027c0d582db042600d401c81d7010a020403380650c4a002c020808304be014201cc013009e1d743598c63047d00d600180110026013c017800905ca01dc2b2827f004e1a743ae8021019e026404e8059021202ac2fb814d03b601fc02982c308520be412b400d800600440278013005e0024172806100ee159413f80270d3a1d7401080cf013208d401c803500a201d4073805b010611ec0ca803f17e224dc4fb81a30652434400689ab11d607aa02dc01100c200e401180090b6e00d4051800b04e6019c13583a707420a3492683fb109e379201cc04f0006004c008800905ca01dc2b280270eba033c04c809d0002042405685f7198e0142011c0030022004c027802f00120b94013875d0042033c04c827f059e01e445983b307ce10ac05789f713f227c402d89af1376357c4928c150562008c0e281268067031401c81590a1600ca030c0110ffa002202cc011002608ac027c0030022024a025cf4912ea27dc00c4003800600da017c0111925004e017801180260044025880b0dd6004c05f880e8097203c4058013009d011e04080650049007e038801f00c20164043401f817a43dc06340138026011c07a4013803e004c00a80b7012e011e401801f9016004c00f802080770154023401f8076030c025801e808f011c68540138006004a00bc47d002d003e0fa800e818f0abc00740c38e0e003a05fc285001d02f6089800e81732e6400740b7843e003a05ac207001d02ce204800e815b096c00740498092003a054c0dd001d029e094800e814b1e6400740a38e3a003a04dc18d001d0246079800e811742a40074087a002003a042c0ad001d020681f800e80f73e0c007407381ae003a038c0d5001d01ae18c800e80cf0f340074065879e003a02cc201001d00ae0ff800e802b0ddc0074013802601cc015880b002a200c07a402b801e0ddc0154013801e004c039870701ea003c07b80e28027203c00980590ffe01d202ec1a9001d01664078065001e019c02c8707101e0174098880b0e1a0d3c57b406780b2203c1a0802a80cb01742444059901e017402c806480bb1ffc00940598006004e40781a7101e04ac007880f0682016410f880f00ba004c032c80b069e048a02ec80300b3003c00980590e0e00ec405405980260172025c6f522bd004e40787871006003c40780130912320408b4035806a003a009c80f034e003c405804b0025013e1b3808b1569012e6b992df00b205dc06c4047818a4222022c4630ebe003c20490f680834854007403d9896003a016c00f01aa0b22015d17f001d009623280610ef6002c007878d0d9207fc018401f80e22b4a00ac09116561c4c5684013805a2e02007c02500121fec007807b05ca) (q (ReplayFast.packedGroup 3 0xdc1728003000201b42fe801913ee001404180cf013209fc02881951b1d000e001804f0026004413f800501061bdc000806d000e033c04c875b0012027c0d5803700620b6c10982e50d8a1b0c2fe81d7087a08fc4798c291e9100260278013002200bc003875b04fe001404186f7000201b4067809900561b2421e91e1006e0b942fe87510f261ff403b847b1e9217944b8864b183632546db824501621b8a002c011009e004c0178491000201b4067809904fe002404f82170356084c01b82e50ffa17f403b8005003227dc4fc891d1376357c0b6818703ee1444005810d0292022400b86e080170044067809907de) (ReplayFast.packedGroup 2 0xd100260044027827f019e0264000806d000a020c37b8003006e001c172809f035617f400c89f713f225d447a8d5f1a1605b424b8f48800f004400980070056000c000806d006e0b942af85fd003227dc4ba8009002a022c13380908013004c027802f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467552 : (runProg 6 (evenMask 217) (s2467552,get4 s2467552 0) p2467552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h63 h64 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467552 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u123 (R u121 Z3039 121) 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3902,Z889,Z889⟩,(R Z1582 u96 96),Z2339⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z3993,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,Z2466⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,⟨Z1274,Z4070,Z1274,Z1274⟩,(R u70 Z1949 70),Z2658⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1423 u96 96),(R Z4157 u63 63),(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2156,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3095,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3926,Z926,Z926⟩,(R (R u32 Z1612 32) u64 64),Z2363⟩,⟨⟨(R u1 Z385 1),Z3357,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1824 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,⟨(R Z1321 u122 122),Z4102,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2679⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R u123 Z2202 123),Z2840⟩⟩,⟨⟨⟨Z162,Z3204,Z162,Z162⟩,⟨Z975,Z3949,Z975,Z975⟩,Z1696,Z2383⟩,⟨⟨Z442,Z3413,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,Z2586⟩,⟨⟨Z610,Z3623,Z610,Z610⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,Z2028,Z2695⟩,⟨⟨Z792,Z3792,Z792,Z792⟩,(R u32 Z1493 32),Z2265,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3292,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3972,Z1002,Z1002⟩,Z1731,Z2421⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨Z1193,Z4052,Z1193,Z1193⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4138,Z1391,Z1391⟩,(R u57 Z2072 57),Z2766⟩,⟨⟨Z854,Z3840,Z854,Z854⟩,(R Z1531 u96 96),Z2306,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3909,Z898,Z898⟩,Z1586,Z2343⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3325,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3997,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1795,Z2472⟩,⟨⟨(R Z551 u44 44),Z3547,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1291 u58 58),Z4075,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,Z2662⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1431,Z4165,Z1431,Z1431⟩,(R (R Z2166 u105 105) u122 122),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3932,Z937,Z937⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1837,Z2547⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨Z1333,Z4106,Z1333,Z1333⟩,(R u71 Z1999 71),Z2683⟩,⟨⟨(R u32 Z742 32),Z3764,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R Z1480 u89 89) u125 125),Z2251,(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z188,(R (R Z3209 u122 122) u125 125),Z188,Z188⟩,⟨Z981,Z3956,Z981,Z981⟩,Z1705,Z2389⟩,⟨⟨Z451,Z3424,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨Z1379,Z4124,Z1379,Z1379⟩,Z2043,Z2699⟩,⟨⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2269,Z2892⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3301,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3976,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1742,Z2433⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R Z1213 u96 96),Z4056,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1395,Z4143,Z1395,Z1395⟩,(R u57 Z2080 57),Z2771⟩,⟨⟨Z863,Z3865,Z863,Z863⟩,(R u32 Z1536 32),(R (R Z2325 u105 105) u125 125),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3916,Z905,Z905⟩,(R u32 Z1595 32),Z2351⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,Z2482⟩,⟨⟨Z560,Z3566,Z560,Z560⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),Z2666⟩,⟨⟨(R u71 Z714 71),Z3741,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1450,Z2170,Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,(R Z3937 u63 63),Z949,Z949⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4024,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1841,(R Z2562 u58 58)⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4111,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2687⟩,⟨⟨(R u32 Z755 32),Z3780,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1484 32),Z2257,Z2859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3245,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z993,Z3960,Z993,Z993⟩,Z1716,Z2409⟩,⟨⟨Z459,Z3433,Z459,Z459⟩,⟨Z1163,Z4042,Z1163,Z1163⟩,(R u117 Z1884 117),Z2598⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,Z4129,Z1383,Z1383⟩,Z2051,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2273,Z2899⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3312 u96 96),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u117 Z1037 117),Z3981,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1746,Z2439⟩,⟨⟨Z501,Z3508,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨(R u70 Z670 70),Z3707,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1409,Z4147,Z1409,Z1409⟩,Z2126,(R u117 Z2780 117)⟩,⟨⟨Z873,Z3873,Z873,Z873⟩,Z1545,Z2329,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3085 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z3920,Z913,Z913⟩,(R u32 Z1608 32),Z2359⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4009,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1820 u44 44),Z2486⟩,⟨⟨Z566,Z3572,Z566,Z566⟩,⟨(R (R Z1317 u89 89) u122 122),Z4086,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2675⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R (R Z2193 u44 44) u59 59),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,Z3945,Z964,Z964⟩,(R u65 Z1679 65),Z2379⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨Z1132,Z4029,Z1132,Z1132⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3617,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u123 Z1355 123),Z4115,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2017,Z2691⟩,⟨⟨(R Z786 u96 96),Z3786,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1488,Z2261,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3256 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3966,Z998,Z998⟩,Z1724,Z2416⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u32 Z1178 32),(R Z4047 u63 63),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u117 Z1892 117),Z2610⟩,⟨⟨(R u6 Z635 6),Z3654,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1387 32),Z4133,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2061,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,Z1526,Z2298,Z2906⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3316 u96 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1045 117),Z3985,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1752,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z522,Z3514,Z522,Z522⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),Z2654⟩,⟨⟨(R u70 Z677 70),Z3713,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1416,(R Z4152 u63 63),Z1416,Z1416⟩,(R (R Z2141 u44 44) u58 58),(R u117 Z2784 117)⟩,⟨⟨Z880,Z3877,Z880,Z880⟩,Z1573,Z2333,(R u123 (R u121 Z3029 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u123 (R u121 Z3040 121) 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3904,Z892,Z892⟩,(R Z1583 u96 96),Z2340⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,Z2467⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,⟨Z1275,Z4071,Z1275,Z1275⟩,(R u70 Z1950 70),Z2659⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1424 u96 96),Z4162,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2158,Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3927,Z928,Z928⟩,(R (R u32 Z1613 32) u64 64),Z2365⟩,⟨⟨(R u1 Z386 1),Z3359,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1825 u44 44),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R u71 Z1993 71),Z2680⟩,⟨⟨(R u71 Z732 71),Z3761,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R u123 Z2215 123),Z2841⟩⟩,⟨⟨⟨Z163,(R (R Z3205 u122 122) u125 125),Z163,Z163⟩,⟨Z976,Z3950,Z976,Z976⟩,Z1698,Z2384⟩,⟨⟨Z443,Z3415,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z612,Z3625,Z612,Z612⟩,⟨(R u32 Z1376 32),Z4121,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2033,Z2696⟩,⟨⟨(R u1 Z795 1),Z3794,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1494 32),Z2266,Z2886⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3973,Z1003,Z1003⟩,Z1733,Z2422⟩,⟨⟨Z478,Z3471,Z478,Z478⟩,⟨Z1196,Z4053,Z1196,Z1196⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1392 32),(R Z4139 u63 63),(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2074 57),Z2767⟩,⟨⟨Z856,Z3841,Z856,Z856⟩,(R Z1533 u96 96),Z2311,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3910,Z900,Z900⟩,(R u32 Z1589 32),Z2345⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1796,Z2473⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1292 u58 58),(R Z4076 u63 63),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),Z2663⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1434,(R Z4166 u63 63),Z1434,Z1434⟩,(R (R Z2167 u105 105) u122 122),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3933,Z939,Z939⟩,(R u1 Z1649 1),Z2369⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1838,Z2553⟩,⟨⟨Z579,Z3594,Z579,Z579⟩,⟨Z1336,Z4107,Z1336,Z1336⟩,(R u71 Z2000 71),Z2684⟩,⟨⟨(R u32 Z745 32),Z3775,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,Z2252,(R u117 Z2846 117)⟩⟩,⟨⟨⟨Z189,(R u123 Z3242 123),Z189,Z189⟩,⟨Z985,Z3957,Z985,Z985⟩,Z1707,Z2393⟩,⟨⟨Z453,Z3425,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4039,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,(R Z2593 u122 122)⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨(R u32 Z1380 32),Z4125,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2045,(R u117 Z2729 117)⟩,⟨⟨(R u1 Z804 1),Z3826,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2270,Z2893⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3302,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,(R Z3977 u63 63),Z1032,Z1032⟩,Z1743,Z2434⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨(R Z1214 u96 96),Z4057,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1403,Z4144,Z1403,Z1403⟩,(R u57 Z2081 57),(R Z2776 u53 53)⟩,⟨⟨Z866,Z3866,Z866,Z866⟩,(R u32 Z1537 32),(R Z2326 u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3917,Z907,Z907⟩,(R u32 Z1599 32),Z2356⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,Z2483⟩,⟨⟨Z561,Z3568,Z561,Z561⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,(R u7 Z1971 7),Z2667⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,Z2181,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R Z3938 u63 63),Z950,Z950⟩,Z1661,Z2376⟩,⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,(R Z2563 u58 58)⟩,⟨⟨Z596,Z3614,Z596,Z596⟩,⟨(R Z1346 u59 59),(R Z4112 u63 63),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2688⟩,⟨⟨(R u32 Z758 32),Z3782,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1485 32),Z2258,Z2862⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z3961,Z994,Z994⟩,Z1718,Z2410⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u32 Z1168 32),Z4044,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u117 Z1886 117),Z2604⟩,⟨⟨(R Z628 u69 69),Z3651,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,Z4130,Z1384,Z1384⟩,Z2054,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2274,Z2902⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3313 u96 96),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1039 117),Z3982,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1748,Z2444⟩,⟨⟨Z503,Z3509,Z503,Z503⟩,⟨(R u57 Z1226 57),(R Z4062 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨(R u70 Z673 70),Z3708,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4149,Z1410,Z1410⟩,Z2135,(R u117 Z2781 117)⟩,⟨⟨Z875,Z3874,Z875,Z875⟩,Z1546,Z2330,(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z3086 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z3921,Z916,Z916⟩,(R (R u32 Z1609 32) u64 64),Z2360⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4010,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1821 u44 44),Z2487⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,⟨(R (R Z1318 u89 89) u122 122),Z4087,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2676⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R (R Z2194 u44 44) u59 59),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,Z3946,Z970,Z970⟩,(R (R Z1687 u105 105) u113 113),Z2380⟩,⟨⟨Z434,Z3390,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,Z2579⟩,⟨⟨(R Z604 u5 5),Z3618,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u123 Z1366 123),Z4116,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z2019,Z2692⟩,⟨⟨(R Z789 u96 96),Z3787,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1490,Z2262,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z3967,Z999,Z999⟩,Z1725,Z2418⟩,⟨⟨Z469,Z3443,Z469,Z469⟩,⟨(R u32 Z1181 32),Z4048,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u117 Z1895 117),Z2613⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1388 32),Z4134,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2063,Z2753⟩,⟨⟨Z849,Z3835,Z849,Z849⟩,(R Z1528 u96 96),Z2299,Z2907⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1048 117),Z3986,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1754,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z524,Z3515,Z524,Z524⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2655⟩,⟨⟨(R u70 Z679 70),Z3715,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1417,Z4154,Z1417,Z1417⟩,(R Z2142 u58 58),(R u117 Z2785 117)⟩,⟨⟨Z882,Z3878,Z882,Z882⟩,Z1575,Z2334,(R u123 (R u121 Z3036 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u123 (R u121 Z3041 121) 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3906,Z894,Z894⟩,(R Z1584 u96 96),Z2341⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2470⟩,⟨⟨Z548,Z3524,Z548,Z548⟩,⟨Z1283,Z4073,Z1283,Z1283⟩,(R u70 Z1951 70),Z2660⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1426 u96 96),Z4163,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2161,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3097,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3928,Z929,Z929⟩,Z1640,Z2366⟩,⟨⟨Z391,Z3372,Z391,Z391⟩,⟨Z1105,Z4017,Z1105,Z1105⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,⟨Z1328,Z4104,Z1328,Z1328⟩,(R u71 Z1994 71),Z2681⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,(R Z1478 u125 125),(R Z2218 u105 105),(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z164,(R (R Z3206 u122 122) u125 125),Z164,Z164⟩,⟨Z977,Z3952,Z977,Z977⟩,Z1701,Z2386⟩,⟨⟨Z448,Z3417,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1857,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z613,Z3627,Z613,Z613⟩,⟨Z1377,(R Z4122 u63 63),Z1377,Z1377⟩,Z2034,Z2697⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1496 32),Z2267,Z2890⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3296,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,Z1736,Z2424⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨Z1202,Z4054,Z1202,Z1202⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1393 32),Z4140,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2076 57),Z2768⟩,⟨⟨Z858,Z3854,Z858,Z858⟩,Z1534,Z2317,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3912,Z902,Z902⟩,(R u32 Z1590 32),Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1797,Z2475⟩,⟨⟨(R Z553 u44 44),Z3563,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1293 u58 58),Z4078,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),Z2664⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1437,(R Z4167 u63 63),Z1437,Z1437⟩,(R (R Z2168 u105 105) u122 122),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3934,Z947,Z947⟩,(R u1 Z1650 1),Z2371⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3378,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,Z2554⟩,⟨⟨Z580,Z3595,Z580,Z580⟩,⟨Z1343,Z4109,Z1343,Z1343⟩,(R u71 Z2002 71),Z2685⟩,⟨⟨(R u32 Z749 32),Z3776,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1482 32),Z2253,(R u117 Z2847 117)⟩⟩,⟨⟨⟨Z190,(R u123 Z3243 123),Z190,Z190⟩,⟨Z988,Z3958,Z988,Z988⟩,Z1710,Z2395⟩,⟨⟨Z454,Z3427,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1881 117),Z2594⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨(R u32 Z1381 32),Z4126,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2048,(R u117 Z2736 117)⟩,⟨⟨Z814,Z3827,Z814,Z814⟩,Z1512,Z2271,Z2896⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3304,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1034 117),(R Z3978 u63 63),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1744,Z2435⟩,⟨⟨Z495,Z3496,Z495,Z495⟩,⟨(R u57 Z1220 57),Z4059,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2648⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1404,Z4145,Z1404,Z1404⟩,(R u57 Z2083 57),(R Z2777 u53 53)⟩,⟨⟨Z868,Z3867,Z868,Z868⟩,(R u32 Z1539 32),(R (R Z2327 u105 105) u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 Z3083 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z3918,Z909,Z909⟩,(R u32 Z1601 32),Z2357⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4007,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2484⟩,⟨⟨Z562,Z3569,Z562,Z562⟩,⟨Z1307,Z4083,Z1307,Z1307⟩,(R u7 Z1973 7),Z2671⟩,⟨⟨(R u71 Z720 71),Z3750,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1452,Z2188,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3180 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3942,Z951,Z951⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨Z427,Z3385,Z427,Z427⟩,⟨(R u7 Z1129 7),Z4026,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1843,(R Z2565 u58 58)⟩,⟨⟨Z599,Z3615,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4113,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2689⟩,⟨⟨Z761,Z3783,Z761,Z761⟩,Z1486,Z2259,Z2863⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3254 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3964,Z995,Z995⟩,Z1721,Z2411⟩,⟨⟨Z463,Z3437,Z463,Z463⟩,⟨(R u32 Z1172 32),Z4045,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1889,Z2606⟩,⟨⟨(R Z630 u69 69),Z3652,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1385,(R Z4131 u63 63),Z1385,Z1385⟩,Z2059,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3831,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,Z2276,Z2903⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3314 u96 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3983,Z1041,Z1041⟩,Z1749,Z2450⟩,⟨⟨Z510,Z3510,Z510,Z510⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),Z2652⟩,⟨⟨(R u70 Z674 70),Z3710,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1411,Z4150,Z1411,Z1411⟩,(R (R Z2138 u44 44) u58 58),(R u117 Z2782 117)⟩,⟨⟨Z876,Z3875,Z876,Z876⟩,Z1571,Z2331,(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3087 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z3924,Z919,Z919⟩,(R (R u32 Z1610 32) u64 64),Z2361⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),(R Z4013 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1822,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3575,Z569,Z569⟩,⟨(R (R Z1319 u89 89) u122 122),Z4088,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2677⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R (R Z2195 u44 44) u59 59),(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨Z972,Z3947,Z972,Z972⟩,Z1693,Z2381⟩,⟨⟨Z437,Z3405,Z437,Z437⟩,⟨(R u71 Z1142 71),(R Z4031 u63 63),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2580⟩,⟨⟨Z607,Z3619,Z607,Z607⟩,⟨(R u123 Z1367 123),Z4117,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z2022,Z2693⟩,⟨⟨(R Z790 u96 96),Z3789,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1491,Z2263,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3261 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3968,Z1000,Z1000⟩,Z1727,Z2419⟩,⟨⟨Z471,Z3445,Z471,Z471⟩,⟨Z1186,Z4049,Z1186,Z1186⟩,(R Z1900 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3658,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4136,Z1389,Z1389⟩,(R u57 Z2067 57),Z2764⟩,⟨⟨Z850,Z3837,Z850,Z850⟩,(R Z1529 u96 96),Z2301,Z2908⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z525,Z3517,Z525,Z525⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2656⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,⟨Z1421,Z4155,Z1421,Z1421⟩,(R (R Z2143 u44 44) u58 58),(R u117 Z2786 117)⟩,⟨⟨Z884,Z3879,Z884,Z884⟩,Z1576,Z2335,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 Z3050 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3908,Z896,Z896⟩,(R Z1585 u96 96),Z2342⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3324,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1780,Z2471⟩,⟨⟨(R Z550 u44 44),Z3540,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1286,Z4074,Z1286,Z1286⟩,Z1952,Z2661⟩,⟨⟨(R u7 Z695 7),Z3724,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1428,(R Z4164 u63 63),Z1428,Z1428⟩,(R (R Z2164 u105 105) u122 122),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3931,Z933,Z933⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1836,Z2541⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨Z1330,Z4105,Z1330,Z1330⟩,(R u71 Z1997 71),Z2682⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),Z2250,(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z187,(R (R Z3207 u122 122) u125 125),Z187,Z187⟩,⟨Z980,Z3955,Z980,Z980⟩,Z1704,Z2387⟩,⟨⟨Z450,Z3422,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4037,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z616,Z3629,Z616,Z616⟩,⟨Z1378,Z4123,Z1378,Z1378⟩,Z2042,Z2698⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1497 32),Z2268,Z2891⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3298,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3975,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1741,Z2430⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨(R Z1210 u96 96),Z4055,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1918 6),(R u123 Z2625 123)⟩,⟨⟨(R u6 Z653 6),Z3666,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u32 Z1394 32),Z4141,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2078 57),Z2770⟩,⟨⟨Z860,Z3861,Z860,Z860⟩,(R u32 Z1535 32),(R (R Z2323 u105 105) u125 125),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3915,Z903,Z903⟩,(R u32 Z1593 32),Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1798,Z2481⟩,⟨⟨Z555,Z3564,Z555,Z555⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),Z2665⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1449,(R Z2169 u122 122),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3129 u53 53) u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z3936,Z948,Z948⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4023,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1840,Z2560⟩,⟨⟨Z583,Z3596,Z583,Z583⟩,⟨(R Z1344 u59 59),Z4110,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2686⟩,⟨⟨(R u32 Z751 32),Z3778,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1483 32),Z2255,Z2857⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3244 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z3959,Z990,Z990⟩,Z1715,(R Z2406 u63 63)⟩,⟨⟨Z457,Z3432,Z457,Z457⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,Z1883,Z2597⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨(R u32 Z1382 32),Z4128,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2049,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2272,Z2897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3307,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,Z1745,Z2437⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,(R Z4146 u63 63),Z1405,Z1405⟩,Z2117,(R Z2778 u53 53)⟩,⟨⟨Z872,Z3868,Z872,Z872⟩,(R u32 Z1540 32),(R (R Z2328 u105 105) u125 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3084 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3919,Z911,Z911⟩,(R u32 Z1604 32),Z2358⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4008,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1812,Z2485⟩,⟨⟨Z563,Z3570,Z563,Z563⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,(R u7 Z1974 7),Z2674⟩,⟨⟨(R u71 Z721 71),Z3752,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1453,(R (R Z2191 u44 44) u59 59),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z3944,Z963,Z963⟩,(R u65 Z1673 65),Z2378⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3616,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1354,Z4114,Z1354,Z1354⟩,Z2016,Z2690⟩,⟨⟨Z778,Z3784,Z778,Z778⟩,Z1487,Z2260,Z2875⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3255 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z997,Z3965,Z997,Z997⟩,Z1722,Z2412⟩,⟨⟨Z466,Z3439,Z466,Z466⟩,⟨(R u32 Z1174 32),Z4046,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u117 Z1890 117),Z2607⟩,⟨⟨Z633,Z3653,Z633,Z633⟩,⟨(R u32 Z1386 32),Z4132,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2060,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z845,Z3832,Z845,Z845⟩,Z1525,Z2297,Z2905⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3315 u96 96),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1043 117),Z3984,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1751,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z513,Z3512,Z513,Z513⟩,⟨(R u57 Z1231 57),Z4065,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1940 70),Z2653⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1415,Z4151,Z1415,Z1415⟩,(R (R Z2140 u44 44) u58 58),(R u117 Z2783 117)⟩,⟨⟨Z878,Z3876,Z878,Z878⟩,Z1572,Z2332,(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3088 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3925,Z925,Z925⟩,(R (R u32 Z1611 32) u64 64),Z2362⟩,⟨⟨(R u1 Z382 1),Z3353,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),(R Z4014 u63 63),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1823 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z570,Z3577,Z570,Z570⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4089 u63 63),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1988 71),Z2678⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R Z2196 u59 59),(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z161,Z3200,Z161,Z161⟩,⟨Z973,Z3948,Z973,Z973⟩,Z1695,Z2382⟩,⟨⟨Z440,Z3412,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,Z2583⟩,⟨⟨Z609,Z3620,Z609,Z609⟩,⟨(R Z1369 u89 89),Z4119,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2025,Z2694⟩,⟨⟨(R Z791 u96 96),Z3791,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1492 32),Z2264,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3971,Z1001,Z1001⟩,Z1730,Z2420⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨Z1190,Z4051,Z1190,Z1190⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3660,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4137,Z1390,Z1390⟩,(R u57 Z2070 57),Z2765⟩,⟨⟨Z852,Z3839,Z852,Z852⟩,(R Z1530 u96 96),Z2304,Z2909⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z3992,Z1057,Z1057⟩,Z1763,Z2462⟩,⟨⟨Z526,Z3519,Z526,Z526⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,(R u70 Z1947 70),Z2657⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨(R Z1422 u96 96),Z4156,(R Z1422 u96 96),(R Z1422 u96 96)⟩,Z2154,(R u117 Z2787 117)⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,(R Z1581 u96 96),Z2337,(R u123 (R u121 Z3038 121) 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467552 ok2467552)
