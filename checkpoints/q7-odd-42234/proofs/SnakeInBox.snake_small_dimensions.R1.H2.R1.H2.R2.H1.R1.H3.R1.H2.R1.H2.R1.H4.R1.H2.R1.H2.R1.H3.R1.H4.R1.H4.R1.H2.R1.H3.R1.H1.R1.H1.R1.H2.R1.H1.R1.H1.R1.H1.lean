import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 8560118009301034123428) (lf 17046757502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 123710025113761)) (node (node (lf 3422724115) (lf 3424553) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (lf 128107668906183) (lf 136904835899561)) (node (node (lf 120409073885339) (lf 3342673) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953542185) (lf 123159664394326) (lf 35737953542185) (lf 35737953542185)) (lf 1008921229187940496) (lf 69826438291535)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 9150593986187843240136) (lf 17249018073))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 1867793) (lf 102815948431523) (lf 102815948431523)) (lf 11953832472922519257092) (lf 6913024035)) (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 138550679928886) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 109412288176132714901618730)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184565) (lf 126458870415456) (lf 136902151184565) (lf 136902151184565)) (lf 12544200349672429731908) (lf 1144046262788341934)) (node (node (lf 1368103) (lf 12885426181) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 68725987057741) (lf 68726792364093))) (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315365933) (lf 15302066200) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 13208364209916567371846)) (node (node (lf 84023517438318590189256710) (lf 3522875) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 116561118134336) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 13429788193594314162220)) (node (node (lf 6375596055) (lf 3539303) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665754) (lf 139653412798566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12617996332616565440534) (lf 141303419363561)) (node (node (lf 100617059360931) (lf 2031621) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 9298167940976408625308) (lf 141304358756543))) (node (node (node (lf 647199) (lf 3391773) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 126455112319016) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 1621353597059530792)) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579666835947558) (lf 128656283091016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 100949364644900102929465414) (lf 9298240007368016167084)) (node (node (lf 123708011454617) (lf 3506545) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 53332287332377) (lf 811091)) (node (node (lf 31339370061861) (lf 13422878792) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779502624) (lf 139652943790294) (lf 141304358904001)))) (node (node (node (node (lf 548899) (lf 3293443) (lf 548899) (lf 548899)) (node (lf 8560118009301034107016) (lf 12080783412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 141302345474257)) (node (node (lf 5570224147) (lf 3195179) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 102266795671606) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 2214830107) (lf 3424597) (lf 2214830107) (lf 2214830107)) (node (lf 11511056563710617518104) (lf 131955757547606) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 5839167571) (lf 140203907735787)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 122610379350171) (lf 16711884985))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 2031633) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 15906709733)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 116560715481146) (lf 132504104607913) (lf 132504104607913)) (lf 5167996997) (lf 130857723322538)) (node (node (lf 12684861589) (lf 3440993) (lf 12684861589) (lf 12684861589)) (node (lf 106115288604825) (lf 138553498501216) (lf 106115288604825) (lf 106115288604825)) (lf 12544200349672429617172) (lf 62129856946257)) (node (node (lf 56628540153895) (lf 14228168788) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148527) (lf 12839366271999003951132) (lf 14020088513050138345532))) (node (node (node (lf 7379382255801213173892) (lf 3227927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218155) (lf 16644243480) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 13208364209366475784230)) (node (node (lf 118209782161559) (lf 3277119) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661834789) (lf 15302393920) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 35736342749209) (lf 3391851) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399583387) (lf 139653681234026) (lf 103916399583387) (lf 103916399583387)) (lf 122060287959190) (lf 141303419347177)) (node (node (lf 6715398561535624495238) (lf 17046741118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 53332690001951) (lf 140754602934462))) (node (node (node (lf 11678122118) (lf 3277089) (lf 11678122118) (lf 11678122118)) (node (lf 4228243495) (lf 138549740404776) (lf 4228243495) (lf 4228243495)) (lf 48933703852103) (lf 128108608659657)) (node (node (lf 101715631349897) (lf 3342663) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954168998) (lf 139651399532616) (lf 104465954168998) (lf 104465954168998)) (lf 62128917192783) (lf 1957999)) (node (node (lf 1008911880453030032) (lf 3424627) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 35738221977629) (lf 136904298930391) (lf 2072825)) (node (node (lf 57728186064937) (lf 14362402902) (lf 57728186064937) (lf 57728186064937)) (lf 106115691389089) (lf 53332690018385) (lf 141303956250849)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 32438747488291) (lf 12885426193) (lf 32438747488291) (lf 32438747488291)) (lf 13624713411) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 2214830101) (lf 3408215) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297269) (lf 15034171488) (lf 136901614297269) (lf 136901614297269)) (lf 5839151123) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 3506559) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 1153058409375531192))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 15906676933)) (node (node (lf 30238247673875) (lf 3522871) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827363070096) (lf 15302344762) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6241787981) (lf 1941613)) (node (node (lf 2214846491) (lf 3162467) (lf 2214846491) (lf 2214846491)) (node (lf 7084382990303170461848) (lf 16107995248) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 52232641470535) (lf 62129722695729)) (node (node (lf 88859811084653856798556166) (lf 15033475168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 139103322218715) (lf 69827243532351))) (node (node (node (lf 630829) (lf 3424537) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 100066832859176) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 963870385950048390) (lf 3440961) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11363464596172608782356) (lf 16644571200) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 139104127639757)) (node (node (lf 53330676293661) (lf 3342701) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844155546) (lf 16913465468) (lf 855787295844155546) (lf 855787295844155546)) (lf 1777753) (lf 9445818464107210014896)) (node (node (lf 8486322024707295297670) (lf 11275395112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019871287656622) (lf 69825364418591) (lf 141304359002361))) (node (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485877828) (lf 132506789404841)) (node (node (lf 7969822186296669536392) (lf 3457353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465886920854) (lf 15302557780) (lf 104465886920854) (lf 104465886920854)) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 136903762043033) (lf 2072805)) (node (node (lf 89464347826477860678582280) (lf 1867911) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728441) (lf 12986944728738600517664) (lf 9482770506747171700960)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 42336097181763) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 3162419) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 126456051843126) (lf 106114751783085) (lf 106114751783085)) (lf 58829174300739) (lf 109412288176133265261609034)) (node (node (lf 85837127663781805736280084) (lf 3539287) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107875993) (lf 2031834) (lf 101717107875993) (lf 101717107875993)) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 6641602578041397330052) (lf 11275378728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 1810525) (lf 8523833451))) (node (node (node (lf 1630343) (lf 3490067) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 109961363914776) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 61029942616163)) (node (node (lf 47832447000599) (lf 3309881) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 16644522042) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 68726792478765)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 128658296356966) (lf 1531963) (lf 1531963)) (lf 103366625961301253300994070) (lf 13577312605488242360368)) (node (node (lf 127004935774371) (lf 15436128358) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 139103053766861) (lf 1720444884831944766))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 1035937878814244998) (lf 62129454243913)) (node (node (lf 84628054252200188107210772) (lf 3391811) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 132507057823917)) (node (node (lf 87046201075363972919820304) (lf 3408241) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026805) (lf 53332287348809) (lf 9445818463007429755056)) (node (node (lf 57727112241189) (lf 12482723847) (lf 57727112241189) (lf 57727112241189)) (lf 35738356228129) (lf 140202833862875) (lf 141304358969585))) (node (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485861384) (lf 136905372803301)) (node (node (lf 1270031589472165906) (lf 3342667) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 31339772813337) (lf 16644735060) (lf 31339772813337) (lf 31339772813337)) (lf 123709085556937) (lf 61030076833871)) (node (node (lf 3422904355) (lf 3375485) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 136904298930377) (lf 1876149)) (node (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 123710025212113) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 8560081976655523119240) (lf 10200743953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 123709890961617)) (node (node (lf 5570207763) (lf 3457321) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 16644472884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 128108474212521)) (node (node (lf 120409073868947) (lf 3277139) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542169) (lf 15302574166) (lf 35737953542169) (lf 35737953542169)) (lf 1080978823225868432) (lf 69826438291503)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 9150562459341049888920) (lf 17249018041))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 1867921) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918561476612) (lf 7181459523)) (node (node (lf 83418980732527781374738436) (lf 3506485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 139650191573046) (lf 106114751766697) (lf 106114751766697)) (lf 119860459299010) (lf 131407546245323)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (node (lf 101716973658265) (lf 128657893703776) (lf 101716973658265) (lf 101716973658265)) (lf 12544200349672429731860) (lf 1144045712696983726)) (node (node (lf 56627600613411) (lf 12885991488) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956087) (lf 68725987057693) (lf 1711436586065690716))) (node (node (node (lf 79791760605864921497911300) (lf 3277077) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686315) (lf 126454038577176) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 84023517546408279781031942) (lf 3277117) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 92484965266054652776169490) (lf 117660629778496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432133) (lf 132507057873125)) (node (node (lf 6375858207) (lf 3178857) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550600218) (lf 131957099724906) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 122610110881943) (lf 132507192074449)) (node (node (lf 127005338427555) (lf 2031749) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (lf 48933166964805) (lf 1621357445551554600)) (node (node (lf 119307280507017) (lf 3162439) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437260579666835947542) (lf 131954818023496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 864779649611399312) (lf 3539313) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723570860077) (lf 48933972287513) (lf 811059)) (node (node (lf 57727649128485) (lf 14227767303) (lf 57727649128485) (lf 57727649128485)) (lf 11806208974138999439392) (lf 1843297) (lf 141304358772929)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 12214255633) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 123709890896033)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 105565330604086) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 1946378261) (lf 3473749) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719541) (lf 16644751446) (lf 106115288719541) (lf 106115288719541)) (lf 5704933443) (lf 132507192090799)) (node (node (lf 29140078370853) (lf 3408255) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 121510733373595) (lf 141303956185305))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 2031761) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 15638241477)) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7084346957107568115856) (lf 117660227125306) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3473761) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184553) (lf 139653010145376) (lf 136902151184553) (lf 136902151184553)) (lf 14832804037) (lf 62129856946225)) (node (node (lf 56628540137507) (lf 14362001413) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148511) (lf 12839492374438441746460) (lf 1711436585126035516))) (node (node (node (lf 7379454313395251101828) (lf 3277079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286629) (lf 126456722931776) (lf 33538930286629) (lf 33538930286629)) (lf 15906480325) (lf 139104127639781)) (node (node (lf 53328528793625) (lf 3441003) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 16644964464) (lf 105015911211163) (lf 105015911211163)) (lf 118761685827734) (lf 141303419314385)) (node (node (lf 8486285992611741450374) (lf 10200743943) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 69825498701903) (lf 1153061708313116862))) (node (node (node (lf 139273) (lf 3359011) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 139649252048936) (lf 7449468967) (lf 7449468967)) (lf 57729796874311) (lf 128108608659625)) (node (node (lf 6789122479188201341064) (lf 3375433) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168982) (lf 117661971955796) (lf 104465954168982) (lf 104465954168982)) (lf 53331750395977) (lf 62129856929895)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 123709622509721) (lf 2040037)) (node (node (lf 89462576903014139050622984) (lf 15033171975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744825) (lf 53332690018337) (lf 141303956250817)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 13422362641) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 14631223350) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 61030211084387)) (node (node (lf 4093911069) (lf 3424599) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719529) (lf 1867994) (lf 106115288719529) (lf 106115288719529)) (lf 12470386349580669698066) (lf 140203773485287)) (node (node (lf 125905692565667) (lf 3539327) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 122060556427418) (lf 8523849851))) (node (node (node (lf 1122439) (lf 3293455) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 47830433718291) (lf 3211577) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (lf 7315529805) (lf 68727060930667)) (node (node (lf 2214846487) (lf 3195235) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594024) (lf 2031844) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 52232641470487) (lf 13577312605488510992464)) (node (node (lf 88859811120685952352403462) (lf 1867781) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 123709890977949) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3473689) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 127558852591782)) (node (node (lf 1253401) (lf 3473729) (lf 1253401) (lf 1253401)) (node (lf 11363446580124630417428) (lf 138551351017536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 139104127639725)) (node (node (lf 53330676293657) (lf 3285391) (lf 53330676293657) (lf 53330676293657)) (node (lf 103366643761306) (lf 17047683198) (lf 103366643761306) (lf 103366643761306)) (lf 53332287348821) (lf 8892402629997261095088)) (node (node (lf 1384489) (lf 12080701492) (lf 1384489) (lf 1384489)) (lf 1144019321196298414) (lf 12913153249393488019486) (lf 141304359002353))) (node (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (lf 99135754491495030974873608) (lf 136904835915977)) (node (node (lf 7969822190145161576584) (lf 3490121) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 2886000675) (lf 3449251) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 123709622493385) (lf 2072789)) (node (node (lf 89464347826477860678565896) (lf 15436144742) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557105825) (lf 12986944728738600452128) (lf 9482770506747171700928)))) (node (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 10994736881380318609451) (lf 14362484822) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734143692867) (lf 9445746396616225063072)) (node (node (lf 46732801122323) (lf 3375413) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 128655075131446) (lf 132503030849709) (lf 132503030849709)) (lf 1486230763086635074) (lf 109412288176133265261609002)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297257) (lf 16913219708) (lf 136901614297257) (lf 136901614297257)) (lf 51133264076869) (lf 1144046262788374758)) (node (node (lf 8412526037914533249156) (lf 12080685108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244527) (lf 53332555767885) (lf 8523833403))) (node (node (node (lf 1122313) (lf 3522835) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 116558433779736) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 57731273482311)) (node (node (lf 47832446984211) (lf 3359035) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 68727060930637)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399019) (lf 131956831289446) (lf 34638710399019) (lf 34638710399019)) (lf 12617996333166656897046) (lf 13577312604388730732592)) (node (node (lf 100617059377319) (lf 15704563818) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 139103053766813) (lf 1720444884026638398))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719403) (lf 117659019165736) (lf 3288719403) (lf 3288719403)) (lf 1035945575462789254) (lf 62129454243881)) (node (node (lf 84628054252196339615170568) (lf 3178821) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 123158724870216) (lf 34638441930791) (lf 34638441930791)) (lf 6375989319) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 3441009) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 53332287348761) (lf 1007715)) (node (node (lf 31339370061863) (lf 12483354682) (lf 31339370061863) (lf 31339370061863)) (lf 35738356162593) (lf 140202833862871) (lf 141304358969569))) (node (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 15302295604) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 1270046982769180699) (lf 3490127) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 35737953558569) (lf 138552693194836) (lf 35737953558569) (lf 35737953558569)) (lf 132505178579145) (lf 61030076833839)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 123709622395033) (lf 1745077)) (node (node (lf 101716705222793) (lf 2031623) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545760) (lf 141302345490649) (lf 3162371))))) (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 10201735192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 141302345474265)) (node (node (lf 1812127763) (lf 3522857) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 102265051635858) (lf 3375445) (lf 102265051635858) (lf 102265051635858)) (node (lf 31339638497305) (lf 126458199326806) (lf 31339638497305) (lf 31339638497305)) (lf 1080987069898653840) (lf 110620845065368920025317422)) (node (node (lf 93469629776035) (lf 3539325) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 9150593986187708924056) (lf 16712016089))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 105565599039546) (lf 132503030833321) (lf 132503030833321)) (lf 128656552321218) (lf 130307900137643)) (node (node (lf 12684894365) (lf 3375457) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280873) (lf 131956428636256) (lf 136901614280873) (lf 136901614280873)) (lf 12544182333624451366932) (lf 1974385)) (node (node (lf 30239724216359) (lf 13422862408) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956079) (lf 68725718556749) (lf 1711436586065690684))) (node (node (node (lf 110512261243017) (lf 3162391) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234469) (lf 128653061865496) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 13208337187768711561254)) (node (node (lf 100615582834835) (lf 3162431) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 14631305280) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 139104396091627)) (node (node (lf 1318945) (lf 3228009) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 16644915306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122609976533143) (lf 132507192074417)) (node (node (lf 127005875298467) (lf 16912449541) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 53332690001999) (lf 140754603065566))) (node (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 131952670539816) (lf 4228243499) (lf 4228243499)) (lf 57729259987013) (lf 132506789404901)) (node (node (lf 119309428007063) (lf 3211591) (lf 119309428007063) (lf 119309428007063)) (node (lf 11437233557518980268054) (lf 16644636744) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 53331750412361) (lf 9298226494919463764140)) (node (node (lf 1008894837687255184) (lf 3359091) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570860061) (lf 123709622509781) (lf 679987)) (node (node (lf 31338833158153) (lf 14228185172) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421873) (lf 53332690051153) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 32438613270563) (lf 12215001142) (lf 32438613270563) (lf 32438613270563)) (lf 97322144410151951708749891) (lf 123709622460577)) (node (node (lf 82814444134824463330082835) (lf 3260715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 109963377180726) (lf 62126769446957) (lf 62126769446957)) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 4093878299) (lf 3490133) (lf 4093878299) (lf 4093878299)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (lf 5704933395) (lf 140203907735783)) (node (node (lf 10773096719422698307588) (lf 3441023) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139101174472861) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 15638241445)) (node (node (lf 7822230220957885309060) (lf 3473719) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855234388183685070992) (lf 14631256122) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 129758144315562)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 15436906598) (lf 136902151184537) (lf 136902151184537)) (lf 990910679573102740) (lf 62129856913489)) (node (node (lf 56628540203047) (lf 14362386518) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 123709890978005) (lf 1153060608667254972))) (node (node (node (lf 368669) (lf 3375385) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 130857454854342)) (node (node (lf 819738705199775878) (lf 3375425) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 33538930286613) (lf 128655746220096) (lf 33538930286613) (lf 33538930286613)) (lf 15906611405) (lf 130307900350669)) (node (node (lf 53330676293663) (lf 3457387) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466222637226) (lf 138554572243056) (lf 104466222637226) (lf 104466222637226)) (lf 999917878962077846) (lf 132506789224625)) (node (node (lf 8486322021408760414342) (lf 10201653272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 864796144299327662) (lf 69825498701855) (lf 1153061708313116862))) (node (node (node (lf 270353) (lf 3391779) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (lf 57730333745223) (lf 136905372803303)) (node (node (lf 7969714099905612644488) (lf 3408201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101167352037526) (lf 14631469140) (lf 101167352037526) (lf 101167352037526)) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 136903762043081) (lf 2040021)) (node (node (lf 89464347826477860678582308) (lf 15033491552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171377) (lf 53332555800609) (lf 141303956119745)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 111063963566275) (lf 9445746397716005191840)) (node (node (lf 84672462880915) (lf 3244337) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494649641645491191824) (lf 123157516910646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1663051) (lf 59930565173291)) (node (node (lf 6241394717) (lf 3473751) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719513) (lf 15705260138) (lf 106115288719513) (lf 106115288719513)) (lf 1744981) (lf 131407411994799)) (node (node (lf 125905692598437) (lf 10200743941) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 120960977551514) (lf 8389615723))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 1062977070777794724)) (node (node (lf 30238650343447) (lf 3227961) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 62129722712141)) (node (node (lf 4228128799) (lf 3228003) (lf 4228128799) (lf 4228128799)) (node (lf 9150418326558640242840) (lf 16913301628) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 52232641372183) (lf 13577312605488510992432)) (node (node (lf 96218610196643) (lf 1867909) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 121510733455565) (lf 1720444884832075870))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 130857387475110)) (node (node (lf 18143619768341) (lf 3522881) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464594523139899412) (lf 139650862661696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 139104396091621)) (node (node (lf 87045020344130017658339344) (lf 3309935) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466155389082) (lf 139654889193596) (lf 104466155389082) (lf 104466155389082)) (lf 48934106603593) (lf 9445818464107209818288)) (node (node (lf 26940786663461) (lf 12214255623) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 12913288357932668928030) (lf 141304359002337))) (node (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (lf 99135754527523827993837576) (lf 136904835915945)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558581) (lf 128657088397396) (lf 35737953558581) (lf 35737953558581)) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 136904298930389) (lf 2072757)) (node (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 12986944728738332016672) (lf 9482770506747171569856)))) (node (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 15033171985) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 7181492323)) (node (node (lf 29139004497941) (lf 3391797) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 131953610063926) (lf 106114751783081) (lf 106114751783081)) (lf 120410282221763) (lf 109411845445267746617638954)) (node (node (lf 10537361557) (lf 3211615) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297241) (lf 17047437438) (lf 136901614297241) (lf 136901614297241)) (lf 51133264076821) (lf 1080995317913796782)) (node (node (lf 8412526040113556504708) (lf 12214902838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 68725987057749) (lf 8255266875))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 61029808365639)) (node (node (lf 47832447049751) (lf 3391803) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 139650460008506) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 68727060930605)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (node (lf 33539064487979) (lf 16644882534) (lf 33539064487979) (lf 33539064487979)) (lf 12617969311018801217558) (lf 132507192107241)) (node (node (lf 127005338443943) (lf 16107044869) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 139103322218701) (lf 14093884496544365527102))) (node (node (node (lf 647175) (lf 3244315) (lf 647175) (lf 647175)) (node (lf 3288719399) (lf 123156577386536) (lf 3288719399) (lf 3288719399)) (lf 1035945575395639430) (lf 57731273269289)) (node (node (lf 84628054252200188107210760) (lf 3195205) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638441930775) (lf 15302459464) (lf 34638441930775) (lf 34638441930775)) (lf 7449731143) (lf 139104396091565)) (node (node (lf 123705863938201) (lf 3457393) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 48934106505241) (lf 1007699)) (node (node (lf 57727649128487) (lf 12885426183) (lf 57727649128487) (lf 57727649128487)) (lf 11806208975238779568176) (lf 140202699612375) (lf 141304358969537))) (node (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 1270046982769172498) (lf 3178833) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 35737953558553) (lf 139652204838996) (lf 35737953558553) (lf 35737953558553)) (lf 132506252353741) (lf 69826438324303)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472891) (lf 136904298930329) (lf 1135043460841767092)) (node (node (lf 128104984289417) (lf 2031751) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595480224) (lf 123710025179297) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 123709890961569)) (node (node (lf 3422740499) (lf 3162411) (lf 3422740499) (lf 3422740499)) (node (lf 62125695688745) (lf 139650057355316) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906181) (lf 136905372803241)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 128657222615126) (lf 35737953443865) (lf 35737953443865)) (lf 1080987069898621072) (lf 132507192090855)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 122610379350219) (lf 16712016057))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 129204361715875) (lf 16107044881) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 13060772241828601151522)) (node (node (lf 99516071190675) (lf 3359031) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 109963645616186) (lf 132504104607917) (lf 132504104607917)) (lf 1679437) (lf 130857723322570)) (node (node (lf 14832378013) (lf 3408225) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280857) (lf 16644833376) (lf 136901614280857) (lf 136901614280857)) (lf 12544200348022960848916) (lf 62129856946281)) (node (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956063) (lf 68725718556701) (lf 1711436586065559612))) (node (node (node (lf 6198790635083801870468) (lf 3211543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992683) (lf 131951596797976) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 13208364209916567142438)) (node (node (lf 118207768879251) (lf 3211583) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286643) (lf 123158187999296) (lf 33538930286643) (lf 33538930286643)) (lf 15906513101) (lf 132507057873101)) (node (node (lf 53328528793629) (lf 3359083) (lf 53328528793629) (lf 53328528793629)) (node (lf 94905178124557991190806554) (lf 138554169589866) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 122060287959238) (lf 141303419363537)) (node (node (lf 127005875364007) (lf 16912523388) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 69825498701911) (lf 140754603065534))) (node (node (node (lf 1433735) (lf 3244321) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 16644374568) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 136904835916005)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437260579116744491030) (lf 138551887888456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62127843434569) (lf 9298240007367613317292)) (node (node (lf 1008911880453062800) (lf 3391859) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 35738221977645) (lf 123709622509769) (lf 1666398938913718322)) (node (node (lf 57728185999397) (lf 14362001415) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744829) (lf 53332690051105) (lf 141304224555201)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 12482723857) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 141302345441441)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 116560447045686) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 9150666052579047833768)) (node (node (lf 6241361947) (lf 3359063) (lf 6241361947) (lf 6241361947)) (node (lf 101717107974297) (lf 139652339056726) (lf 101717107974297) (lf 101717107974297)) (lf 5839151171) (lf 132507192058031)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 122060556427466) (lf 141303956054201))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 92369177608216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 1237015) (lf 3506487) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 123157785346106) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448837) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 15705342058) (lf 136901614182553) (lf 136901614182553)) (lf 1761367) (lf 62129722695761)) (node (node (lf 88858040197222780681601030) (lf 15033171973) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 123709890977997) (lf 2089087))) (node (node (node (lf 630813) (lf 3408153) (lf 630813) (lf 630813)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 130857454854310)) (node (node (lf 963853893275631750) (lf 3408193) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363464596172608782372) (lf 131954281152576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 3309933) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222637210) (lf 139654083887216) (lf 104466222637210) (lf 104466222637210)) (lf 122060220711062) (lf 9445818464107210014928)) (node (node (lf 8486322024707362447494) (lf 11274616839) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1144019871287689390) (lf 69825364418639) (lf 140203706269886))) (node (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 57730333810761) (lf 132506789404873)) (node (node (lf 7969822190145161576596) (lf 3424585) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 123159530176596) (lf 855785096552431766) (lf 855785096552431766)) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 119311441666201) (lf 2039989)) (node (node (lf 89464347790445215167578120) (lf 1867783) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171361) (lf 12986944728738600517712) (lf 141303419248833)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645356941328) (lf 15302311990) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829040083011) (lf 61030076801067)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184567) (lf 16107913328) (lf 136902151184567) (lf 136902151184567)) (lf 48933972369429) (lf 140203773485231)) (node (node (lf 125906229469349) (lf 10201636888) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 122060489179290) (lf 8389615675))) (node (node (node (lf 1368199) (lf 3391763) (lf 1368199) (lf 1368199)) (node (lf 7315234859) (lf 105563317338136) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 47830836387863) (lf 3277113) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 68726792478797)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (node (lf 9150449853405299277976) (lf 17047519358) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12617996333166656897094) (lf 13577312605488510795824)) (node (node (lf 100616656707747) (lf 15435874309) (lf 100616656707747) (lf 100616656707747)) (lf 96111964126363120197550110) (lf 121510733455517) (lf 1720444884832075838))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963880284776317062) (lf 1908841)) (node (node (lf 31337759301653) (lf 3547567) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608667668) (lf 116561655005256) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 132507057823949)) (node (node (lf 87046200935750735069642768) (lf 3375473) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1548349) (lf 48934106603545) (lf 9445818464106941382832)) (node (node (lf 31338833174565) (lf 12214919222) (lf 31338833174565) (lf 31338833174565)) (lf 35738356228145) (lf 123710025195735) (lf 141304359002305))) (node (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 117659824472116) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877768) (lf 128108608430249)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 131955623329876) (lf 31339772813353) (lf 31339772813353)) (lf 101553901350691461298487312) (lf 69826438324327)) (node (node (lf 6644097059) (lf 3219847) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 123709622493337) (lf 1876181)) (node (node (lf 101716168319113) (lf 16107044871) (lf 101716168319113) (lf 101716168319113)) (lf 7121298999747529801888) (lf 12986944727638820388896) (lf 9482770506746634698944)))) (node (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 15033573472) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 16644489270) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 109412288176133265261412394)) (node (node (lf 12684861595) (lf 3277151) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703145) (lf 15302656096) (lf 106115288703145) (lf 106115288703145)) (lf 51132995510293) (lf 1144046262788374702)) (node (node (lf 8412526040113757855876) (lf 12483338298) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956091) (lf 53332555767837) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3195157) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234853) (lf 123155503644696) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 84022336846697872777953286) (lf 3440955) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 109964048269376) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 13429734148749316948012)) (node (node (lf 4228112407) (lf 3506535) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665770) (lf 138553901154406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12617996333166656798742) (lf 141303419363565)) (node (node (lf 127005875314855) (lf 16107217008) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 9298154428528259072156) (lf 141304358887615))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 15302197288) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 62129453998121)) (node (node (lf 84628054252200188107194376) (lf 3227973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772698647) (lf 126457259802696) (lf 31339772698647) (lf 31339772698647)) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 123708011454621) (lf 3482023) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 53332287332425) (lf 1007667)) (node (node (lf 57728185999399) (lf 12886007872) (lf 57728185999399) (lf 57728185999399)) (lf 11806208975238779568160) (lf 139653010940118) (lf 141304358904033))) (node (node (node (lf 1812111379) (lf 3408169) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 136904835899593)) (node (node (lf 120407060603027) (lf 3211601) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772715033) (lf 14631485526) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353737) (lf 69826438324271)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 136903761928345) (lf 17249018089)) (node (node (lf 6789194545579406164104) (lf 16912539772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 141302345490641) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1902672c01501263202671c7990f6d33860cb81fe99bf1ba43544cdd8a6e190448ac93d122932862ac8ca099b7326c3da4cd98372193a4bdc97d0d6225ec3d14cd7887614da66ac98f0e72334e4af895c979f11142788470921b24345e782d099a30e7c3db4ccf8dde1114666cc2d0f69332e64b82e2999319ec3ac4b9b85c62e6c170482f905e0192496c92f1259331e3ca86b30f45331600a810319012e8e5d1869a99871e5c1b087a691071e5c4414cc1921e249265fcbab12f1261e4c389579312255a65ec7210d4d32ee61a87a699731e8c65bcc350f6932d62f887a719672f8c4934cb180ea01cc064831d01e532be3758cad8c3a1902655c2b3059d321e3cc8c8697632ec40324ca9830e329e04f82d2994b06a43214ca38abe328627885ee901f06a43b38643101e259a64fc2e1193b2634455c9731155326e4c6893b92e624ea64cc0c9062a03ca64bc917125e22ba64ac91112fa259a649c555190930a66148c84992302e429d4c8999120b42647c28f0e6932363748752991714242904c89921e226a643c6ed0f6932162848522990712942c74c81894a165a46ac99307be205e40b88d498ff1bdc3204c7d8b8e1ed263dc4f10e7531e6222864498ef1bdc3214c75817231ce1cc82e298e3142c2868b6a914f229c4c4884c97730b845dc88aa88cf14f423380da8fff25dc3ff4b7996f20192256c6a10d3612b424d4c6f813a0b425f4c09f17d131b61ac83de903f207c0294c6b8a1231a604f852298cf19ec31a4c65872e0d325b8ca2b0ed6288a3fec7fd16e1318e222853698c3260c40a852298bf0dac3d34c5d813e0b4247ac97511e90e4620884bd086d0e3e1c88055071d20663c987a712f220644c38b648dbb13f436e438b871a0e2a62dc70f0386193a62cc31305d1315e3e28b810f91311622a8c450c99315658f85691605314e6298adb0ad22b62629c56d0af22c02628c4c9086d313e5988add0cbe297a626c70f0ead312e182803d01bd2c462dd8b108f9b0f0c38887cc98930f043e44c4786520584079489d8af6186243fc87f113931163878068988719bc3274c418eb209d43a74c3f836e0bb2478c95f11e130f621d8654987706841704c3987461eda61bc7a3186b2f1c4bc4c338dde2f4a618c709174121fe4be887e985f0e8c3dc4c2d977614da615c973122530a65c48536921f26244874c2780ca0edc418895311912ffe222864097cb134c5ff4835804200745f2480d80ca203441a48079062201c48f85d2984b0d841a04c23926e26244754907920e25f44934c21881e116260fc10306a9307636b805a983709ec1a64885902e221260cc7010f6922064b98880982f2d6c3d34c1588a6152a36ec6d70eb11b6e36d86dc96b72d6c44f4c1396b62422608c3b905d5303e0df864e981b171c3dc4c0b88a61932604c7b5180f2f1c4924c0597fa213a601c27d00d12dee5bd898698032ff44674bff89aa1ed25fec97d11392fee2eb85488dbb1b7402d4855925e21525dccbb90f6d2fe62ed87c897ef1bdc3244bf5914e2624466485992ea21625f9c7b909be1eda42dc97710b52fc629b84dd0f692fbe37987b497db0aa41ff4beb804200745f4c5090a49220e1ad87a69027204c4414be78ece226c4c4896497cb16742944be392fa25ea5f0cbc711352f7e0df82ec901f203c49c4bdd8b8615225edc30b05d52f6618d82ec97af12842cb4bd58b5a164a452c81711492f4e40c89870f6d0e2e1c5805a902b20544864bd1921a2f3e49788a2979b25f44834bcb978e23aa5e4c43b0a9d2f1e4c48986978b17742a74bc38886190243dc97110f52f0619f88bb903222ea5dfc01f003a0b4a400c065100220b2479c81511e52ef6224853709be1902400c80110b603e25ddc913177325cc4c64bb793822ed63b589b29767114c3294bb1905e239e4b888e6975f217c446c95311192eb615a8361059d2eae4c4893690230acc4c3898d1032204444d88cd11560b441ef80d505c52ea612d8216974f1014254849b084223d44ba88da974b06e433a8652974725e44a3c989128d2e863ec87c4973f13042ca4b95843a0d421c2c38516461e545ca8b28973b1f4c3e24b9b817a02ec5cb4b9985c2190c456c8ad127b257c49e4b97835606b45afcb5f00152e563b88b1e972704b41a74b918206164a5c7c0b905c52e362aa8520971706a41704b8996f6243a5c2c4cd0d4d0e161c28229143f287c4f680689707203c44e82d096ff200404d87ff00152dee40c8904962316e402d438593da287c1c28b2b162201a4368c3c906a90e165888a1f13621e4c59486d106a61e4c594838516fd1b4635686d1070a0d4a588ca1f13da26c4588811f16fa2dec595879316fe2ca436886ac96fb1aa435782550982016a588cb7d136227b450f834d17061aa435784c1170a0064588810100b601a41298b8784fa06125c2c4a116212e0e50f89ed17030a040344b7f943e26c43c98b2916220e0c24f805a96fb040c5884b7b8e2e01a25bcc82d16ef014c5bac80110412dce375864296e31fec0054b6f89421ab25b6c0a116d7002c02987fb12ea207a5b4c00b11fa25d43fd4b679312229a369c24906991b4636986d100b52d961d687b696c70dac3d24b6188a6151a5afc0650ffe25dc4164b5d905a01925adc81112fd2d660df865296af2be45858553164d) (ReplayFast.packedGroup 6 0x1ac01f404380d6010a00dc02b003500fe015803e808700ac0214011802201a2007c00f00d100360068068803327e400c496d93d200624b5c9e5003125a64ef801892cf275c00c496593fe00624a9c9ed003125164fe8018926b280400c493393ea0062498c9e1003124be4e980189243273400c491793e60062481c9f1003123ee4e880189197276c00c406780ce006201cc039003100de01b8018806700cc00c4035806a0062029c8cb00a5002e465800a80cb2484032480992422022412c9531049202e4a9880a900b254c402483792e220da401c971100523de4b88944916b25c445a487392e221ca424c971109121064b88840903b25c440e462792ee189a46cc97711ed22264bb888890e325dc438483f92ee20fa41cc97510710b0e4ba82c2918b25d4462488792ea221a43bc97510ed21164ba884490d725cc43548d792fa259a206c97d081905f64be817c823325f408c408d92fa023245ec97d117921864c4886090672624419483191ae20c2460c8d71181215e46b885689c324bc2704829925e20a244cc92f122d1d9e4b7876690db25b43b3486b92d21d9a430c9650ecd20ee4b587668c4f24cc31348399262189a41bc9350c4d144e481851289c323ec270440d91b21032161c899058505f6436817c906721ac0be411990c20462046c837011920c641d808c905320e4046406590660192412c83100c9014e41480529047208c029480b904a014a005c80b00152026404800a900b201400548039006002a408c2f9102131160088c44972f00bc5cb4c578072315a3fdc01f0ff52fde30e8bf69a770cbc6a04d05865e34ea5d3c7e10f99030601680c0852b01bc14a429380de0a4a14bc06f052d0556036815482b301b40ac415780da055a051c01d01452d963cd8b64852301bc148418d803e0632061c02d018502fe01680be836300bc0d841af805e06ba0d9c02f0365112e018844a889b00c4226442180421082279c021174d010603884f28037006c020403f803600fa27bc07109ed13d603884f48087006c0214cb18f262d8a628c7930f6d30861228d3e80ef01dc6c4407980f23412283c5711961141601c8c20805300a4628450380f2141a22ec03908b9115e01c845688b700e422d44598072116221ac0290869012e019804a8a0301e428042b180f21412054c0790a05009601280a88157009405542ad80ee0ab2155c0770555058e03b82b080eb01d40b1416980ea05a2023c033008d01260198048975308cc5d4416580ea05925c0c0391701033601a80cc819f00d406741cf806e073a0e4c0370391034601a80d0886300a421840ad804a02b2157c077055d067e013819e82cf01d40b341cd806e07320e8c03703a1072e01b81ca886f00a421b4433805210ca21cc02908710676013819c8337009c0cd4199804e0662694c0751a510246012809099f712f467d439180520e426c5c5690a8d1fee30f8621001606343fd897510dd362612182ae9b0f054c18183de9b0b04b42e08d8380b20e526c0c04501e535fe30b861102c2160a603c2f9171d257e60385f4929b257c4a64d7d808a03d26bdc195041135e636686349ad32f1c643489f92e6227a4a4c97d129120b608d83fa90431e4c6b586fd00ca20b44bb88211ad21ae435b80529aef10a420a4d758d8e1b2402d4d7384460d32415c82b00c935c6124822e9adf17643e44d6d888a3482656c4451959108e23b84790806108a6b5c5a306e61e9a6b4c7a50f460dcc1b885a100a5359e136826b05c135961da8d638b9a1ee26b0c09d06e60b426afc3b316f1357608b82d0900f201c032482780a624844134d5b8f2a356635987a48c1b18343ac4d578ea2131c3ab495d92ba257c4954d5597c6244260ecc1d0e65354e6438d51986a331a6a7c5a10f4535363c987a48fff1ffc0054d4b8c8e02bc21d854c96eb0a440298b751125237e4b888de9a9306f43294d4784be09741704d4584520d326a1c357069923764bb88dc922725cc489853a9a831a2c2bf87908123024408e80aa9a7f06040ce4d3d83060d324c3c9870e6934ee022857f01e534e638987ce9a6f06ac31086429a6b1a2c2b687909a671bdc3da4d3184560d32697c44f0a9534b61ab83f89a5717743e74d2982360592690cd210c81349e6918af892af1ccc49bc957126d349634587909a471dac5784d218ec214f268fc7ef09fe1d5a50bc9e5142e01a268ec735183b1e945becbe312b11b861aa834d023e2df236cc6d918391b7e36f80590dc1238e4ba88e29a3706fc1744c59837e316268cc2bb075a0d0268bcb650f6e34561cf8a8a9a2707141784ccb9996342a688c97f1252168c3d381130be1343e1da8d0d8ba21ee2685c0b90aba14f2673c75f0ec6339c3db41f783f207dc24943f189a214da1f3c3f107ce0ba2684c4f10dd6196435987329a0f154c6454d05898e1402681c2fb05760e64170496792ce1d9a231c46308c217ba5ccc61d1731300e01b8c029a031c441e487c699ff0ad41598a8899fb27f4034482b92ea20aa67dc411094932563b38c950a6d33e603280bf1062254c4254cf7856a0b3a67ac3c705e133ce06a8c8498fb1e4c63e4cf18f261e8a677c7a319db304c290490992e6242229ac53508ed21464b9885099cf339c4c74ceb92fe23be4b988ee99d3187437b8ca49163235c4584ce7927a)) (q (ReplayFast.packedGroup 6 0x281c4e7882516ba217c07c80a105aa148c0b78e168a0f242470087b90b9617342e187b704ce303444f82b51c4e0bdc18083050a0e280c4e58e3a8a0f141c7078a8b152215c47064e4381420b52707ce011c1e38a450c8e3b904a2d7442f8e3a9c5315c46dd4e0f93ba383c4f34e27921238043dc85cd0b861edc1338c0d113e0ad467b8de31b5a0b447208189013e217442f8e271c5222342b8821917ba15246f580c913aa200a71ec5cb0b9a170c5338df38b3a330c4bf889f0a2a0d8471e855116ae15844fd8a2914922d7442d8e4105ee37ca720c2b51bc60b4471fc09b01f138f62ce8cc312fe227c48482b506c220d44fd8a2916ba216c7008e3b81f2028471cc2d50a4638de0c48e169c03143404d852289ab0ce470c89a509aa38047184e35927a20ea719c6850f2138c63b58b1e97e3173c5f84c2d8b9e30b460c4e019c0238863b58a5e9c030e7c7168e21060a0eb470085531c5638be2a88e0c9c03388418282f30b3a330c4bf8909106a38ac4bc8983125a25fc6158909075a0ad470085c70a1214ec2f7853710c200b45004e019c1a1e147004e218b3a330c4c1892d12f22f1c4bf8c2b113e24241cf83af075a0ec415a8361177e33dc6f18dad05a2062404d809f1c4215442a98e2b1c1a38b63b58ac89c571dac5204e0d9bde141c700876b1606383454b4e219c5a38ac50889dd1c4138b62e385090a7635040168e209c57389c2838e290ed6383c54b4e2993ce28647104e279406272c7104e018ed61e442b88b0289ab299c593839f075e0eb41d883970f3e0ce42ce8cc312f2260c5e3892d1c4a0bcc18289fb14522b4454f8a491c0237fc2f887b50bde051426a83fb07fe20ac12688630726041c0aa4dff872e37fa712c59d1986260c4968979178e25fc44f8909073e0ebc1d683b1072e0ad41b08cf71bc636b45df82d10312026c04f89fb14522a7c5248e2115a2388e18a8e009c43107450dc5cb14351076415841d16b919be3378c0a883b207c20e87fe9c3f08dc1a24e1d8b8e37a270dcb250dda2c8a70ccdf71c25385e285850d0ffd38560c1822c93ff0ec44ff4e1396a238463b58b3497bb22a44c582e30f7202bc5ee4e0f865a15c43c88e0d8192152c17582ed0c960efc00781ca9b0f0d646c34e0b8a122c3a704cad507322a8a703c90d190938160648c158ade3052701c1c51bb9380628a8daf16ad37fe2e38daf161537f61718a9e9bf70d046fcc0f70b251076285841d0a4137de3b48df58ee22cca4fec2e31ace27f40604df39b762a7a50dcbe50bdd141e5068a050a0e286a6f8c6ef15952ebe07c8baf043137be19683171465078e39981e30e6d37b62b684929bd7142c311886a9b0f027c6c38c0105a137a6284853a9bcf0d640a683de9bcb14244354de3856a0d7c6f0c0a105a1377e3bb8b349bbb004400680369bb70b4408583409bb3216c4448219068a375e03f80f888f300f423c4dd582aa17ca6ccc993102e262c45e898d113e0ad41cf83591b31200613388009ba7373c1a04dd18e0e19326e7c8c1132537362cf859b16ed36b615a8dac9b971bbc5b24dc9880e10826e3c0db10ae2502638c189031631c26e2c7691631370e285850d0ff937062cd84ea9b7f03240774c698ac231a26dec4f10dda1cca6ddc0c90a9136e60aa85f69b6f069c0d18b5e89d713ac2f74db594ce366c5a54db3851e0f726d8c3151b5f03241754dad86ba36ae0c582ce9b5307cc0f8816d0365369e5a184f115c134fe2a98509131a26444848c2b1a7e21aa6d2c6ef1812328a6d1cda315de155456d4da38aa6156456b4da1902e264a6cfc2bb05f60b826cec44519b9366e147830107b9366616883411b0e0f7c084807f026203e4051884110b9365e1d682e29b2b187437b88d71b27262c3da4d918cce19326c7c3b1075e2de26c6c0af05d536263ff8847017d2ec601883af0f6a13745d8844c9a8301c403685f49a7f24b429b8a010bdd25b6147896c9a2b108400588e09403102c26885230a42026c23084af140131de15a88d69843200c42e4a018842236c47187fd0c4211324ffc3af19f127f6424882e93f3235c4c549f582aa202c43449f390c605524f8c79b136127b615d82e093d308ac37049e589de13a45bc49e184f609fc0c249df838619524edc22b1aea1aa24ebcd750d4d274e3cb87951569274601c80350a9527363ca8b149393187463b49bf819a152a4d8c9bf1361271e1cf83ad151526fe3dc89ad1a2926ee4d68a9d190e2a6a4dcc6eb0d3126c65528c2f1511268e4d18b30935b0eb43dc49a98e821d2435349a58f2e1e4c55e407380e6012a4d1c6b3165d267e4e18a2b00b5267606582ea9337090c3544999998629ea4cbc0570209262601c80370ca925f635382490dcd25de54f893303060ba24b7c18112dd25d654b831d148125ce1cc82fb07b925c6250841484931a9c12486ae92df09140cc496d85760e6417d81a905c225ae5fa83dc92bb17cc4ae873a803326fc00c4969935a25b24b3c9a912d525964d1896892a726744b34945938e259249ac9b112a524ce4e189449263272449a492f937624ca490c9a51261245e4cd892e9207265c49048fb9372245a465c9b5120501de4cc88fa8067267c4654023804600ca013c027184101a613780768097008c02540478046011a024c0230091006e035801a807f) (q (ReplayFast.packedGroup 6 0xec41b082b503ca0134028818b06ba37244f9844d0136154c2af85111d0e20344178e9b10b6240440e887b0be603e400d84f5068a1bbc145872d041a06cc0f745118de61c0454e8a4715c62c247028b3a889b0e7c1d783ad07620e5c5478af714761bcc3778e87101a3a6c41f88e90be636bc05184f115d614442264dc9875e0eb41d883970b3a2a3c57b8a3b0de61bbc743880d107e23a46d780a315d6144422685591cb1079675c8983125a3a9c3cd8979178e1ed415a836112fe227c75788ef12123aec6918dd5009e028416a81e703ca06247428dc91d823a1a6e4c90911ba385c4358dc90a4d3a163cd855f1d0a148c70b8e869bab1e6c3da82b506c2227c757839f075e0ec47608dd51d7d3aee2d18eba9c973ae44c1892d1d4e25e45e3897f113e22ec5d68dad0312392c75ec76b13dd3a9e50a859d1d4d392e1b082b5113e0b4475e879b0f6a0ad41b0889f1d5e0ebc1d88e4b01363b04761ce871bb237ac3ff4ec18de63afe3b58b309c970ebc1d8879b1c953af60508d229c972bdc3798e4a9d7716842ce8d8f0de62bda75cccc30b3a348a751c3af07620d843cd82b5060a3984751897f12f2227c45d8bc7175a0b446d687b50312027c50a89e315ee321c3798dd91d0d3a8e3cd82b5060a39841d7836119861e942d0859d134e28544f18af70d661af46c788270de6223c3da898d1316227c45e8e71975a39c47514eb78a1e14da75ac00500fe0d7410c4eb383c21ce2758c28b0d7a1cd2757c01d003e0b52756ce871b1e38dc14586bd1142334c39b4eab8132062424b4ea998561502753c07100da17ca5d8c79b0f720ec44d68bb113fe1502752ccc3196617ba4f2c07113c93a8e1a281890431361e1818d869d4337cc74fc7691c2139560578de89c7b142429b4dd596ba20946e688691ba938de1828c6f1b5a2dda712c39f1b370d646cd4e23873e1ee26ffc76d1be50d7615a835d1ca937ce26a8e8d0f3e1fd41ea8a671c4a0bcc18282f7153e144c57c8b270b3a330c4c1892d12f22f1c45d897f113e24241b0879b056a37fc3dc87b706820cfc5f985c30b9a099c6f94dff949228a44fd89c1164e1e6c15a839707620ebc6ff8e2313e6286c16a85231c6e3a1a712cb2714ce0d843cd82b50a26389457c859d198625e445d8bc706820cfc3db87b904ce38f2712c79b1c4a38ea6efc7731bbd3a762ac84f1194204542fa46b589da1ad4399444d8146001c03e844d0a8137564f28dd49d37055441288689d33071c32a4e9783820ba274ac8bd119d030e42280c29abb0ad46ae4c0b8cd2302a400c2b505a20d0419f809b027a20026aec35f1ab93a4e25c8b7698df0ad41af8c6e9b0f0ad46c3406b80e201b403585f701be21444944e91868a3a3e10586a89d1b37d45a84e2395a2388c5244db993ca36e2745c54901922922744c3630f4a08dc19f4e8787620ebc5ae4e8597ca137423b4d978576365a741c39f1cfd135626a8e7c9d0312ec2804e7f86b6054c1ef4a0994120034008800f122d39f65418e7b8ed629ea73cc0d50be127ce6a08a1b0be220ac08889f29cef30d43dc4e758ed62c4a09cc139010a03e2739c1430b8a2d72738c13b1c81273e15a836119861e9425c89cf10fe043c08b834105a2227c45f4e6f856a0d8466187a5097207cc43f8115022e358460280de90ff16a4405891a83e7062c6d6823b10fe07ca736c00f00ed39ae4118e6990e60632733c05f043139963b685129cc7003c4994ddb856a0d846b5897f12f2227c45d8dda9cbb28544d382b506c239743dc898d1316227c4558be3117a0b8c6618341027216847204e5d93c628544d382b50b8e397472f8aeb17c628ec2b88bdc9cc335ac5ad8d609cbf172c2e682b506c239744bf8979113e22ec5e382d106820cfc3db8099100139762e585cd056a0d8466187a50b42273c5bb882716ba253c72e87b7131a262c44f88bd1c820d0272ec6ff0dea1afa4e7c2b5139d396e4c1892d0be113ae2d084ea9cb301f4288853a9c9720947258843000a028a72bc6f71679135626a8e529cab062c16a4e539ca238ea24bc3af07620ad41b085cb0f6620bc5ae880316ee376424b86b70c461a62728c76d1a45393e34a82189c9b2a3c51d8e2915d510be21786349c9720945ae88431bb2028c041807f10d61a5c1a24e4999ee36b4723c18916d5391628880850a75390615a8dad05a2202c03f885f01f138ee57c85138eee2cca004c0050012144a26ac4d51c4d38be09a85f09c4f2d4c283c76b166d135670c8339134a13542838e0f9c622c9a5e0c2b512fe25e444f886b11760d0419f817b0d2e0864026818b01f2026c16a4a07856a0d8441a8bf3131a262c44f8be3117a378c6d68cc3068216947208859103d20d615a8361104a20ac42f883519861e942d285a7103e273e6d682371782226a41ac2b512fe25e444f88bb1c820d02283c2b506c21674661897f12f2227c45d8bc706820cfc3db87b9181a099c2e185cd0b9638f428385510abe158441a8a07139e296c52b882510be151c720845305e629843c886ef0d0a299241ac97f06c220d417b83011c5638bc545888d9c522b0a41ac267113e0ad467b8dad05a239040c4851710be21ac44686970431141e2ce8cc312f22f1c3dc85cb0b9a1edc1b082b511760cfc1338341130624b44bf889f12122f8c41a8e010a0e) (ReplayFast.packedGroup 6 0xd843cd82b516b62d2c20587b9131a262c44f8c2b17c622f47578cc30f4a0d8c19f83410b321ac435d86b3041603dc0878a2916662d1440f87770d5221644438af9163204e42c985d7161614244358ec50a81102e1b0879b056a0e5c1d68ec905e60c144e08a2b13f628a454f8a4905d6058405780c91616144c57c84d50a122ec44c6898b185621ac5f18de90a82330c3d283630c4e102c22485a70b4a1474359881f05aa062441c4ec9875a0d8415a8e9105a2025c5998a9f0eee2be42f281e5161629240b08dbe9d8f043c15a83611d5e2eb40c48a2904193ae635d8eb89b5321ec0158da89d8b102c0bd8839043218dc12c872083c337540f082d49bab142404d851d1ba9078615a81e70312078410c8739068a134409c8540976314243cd82b50f6a321c37786f306ba025c04d80f513fe012c22f862712fe30ac435854108162ec2313c79b19860d8c760435d9d0e0d843cd82b506ba0b540c48ec1198625fc484886b0a4e101c3134ec18b4e16946c745e5875e36b415a8bbf06c21e6c2f2898b17c622f466187a514522be42d385a51d731acc28b45e593f628a43cd87b50de6321c1d783b1175a06246d682b506c20b445df8e871d72244457c8de30bca37646618ebb9182261275cc2b506c20b445f188bd198635746ec4e9186c21e6c15a889b114a22ec5e389850f721ed46438cc30f4a0d8c37486f3168a1ac435d89c113f628a46c7810f1d2136fe18a8dbe9d5b20544364eab82c2185262ec30318b936ce1cf8db299ab1e6c5ae8e8719a93a9e4fc87b698df00f4284809f060a0ad44848851113e21ac29280db05a631bc6d6841f080e02cc7234da186023682751c86502b10cee19d87b69d431e6c1d78e858dea1eda73cc161062a0fea738c8f31145399e06d886502660562730c41f08e132660b0856b1931397e7258b4b1b422b4272ec031005a14f2721c61d11ad0d7e15a835f1c85396e6dd8a8a9c9f15ac6dd4da18f360e7c6d98da10f71393626d84768a6b31bc01e8dad0f3617442e78e4d0f6e1bd44128b5d10d238dc0ac84ed0a6a0372726c7b31b1e13b439984b708f1392e1808ad09c0b36ec5614db386b236ca6ffc09f0a4936d656883591b6937261838e8296b737245ad8e7a99ab1bd41438cd486c70d8c6f9c6bd0f4933ce615890919e637a26f7c98d13222424615892d190a39e46f44ddb905620bc448887b1b520a5411d83630f49335666a87b69bab02fc29d4dc996b62a0a6dcc56f1b7536660d489ec99af18840d186429783104425e843296b701ac7134a11996617ca505ce5b198527ce27784b70e65277621e8eb693ab04f41334835827a20d24d0c17b1c9d223644f82d0907f2f8c45e8cc30f4a3a241a086bb0e5b043c43f46b58142107c6c745e987620ebc41588fd0b4a169c6c78eb10d7a0a2c32f80410e6d01ae0358e311be5179615a836103ca0eb42d285a71b1e0d7428e809b13fe37a228bc827111e0d8415a8e7089ab0d843cd889b114a2f1c4c287b519861e9437985a50b4e1af46c744978d761cca226c3af07621e6c7438d8f0d6a3762035cdf300d638820d9c50919ad01be5f188a880d73a841b08df30f360ad426a8dff036611343f5806b0a2e1674661897f12f2261445588bb178e205c1a087b9181a2fcc3db813d0b861cb4133806f142225cc24b451780d61e6c56083011b32376c3dc8c0d1cba170c726406b86c20ad428b83050f362b040358d990f7111363cd8361056a11342f285c30b9a172c2e385e90b3a330c4bf897917c622ac5e387b70e5a099c5018a19092e15c417b8bdc8e5b00b401789cb13ce0b9c71489d484cf0ad44bc88bb067e099c1a0897f113e3abc032882516ba223c42f8bc10a1a385c07c81891c8517a622685e50b8e170c3cd8e4d05ee376c72e45e58f361ee44c58be31d7111363cd8361056a11343dc806b0a2f16740f2851196b6330a035c30500d61e6c15a8e61134e278c72f444d860a01ac15a8e6106c226344c5889f17c622f475781e5175a36b466187a506820cfc57b81890b421acc106c8271c82223c73341b386c21e6c15a839707620ebc1cf81b31582271c4d08a1113ba1674661897f12f2260c484889f178e24b40f28a37041a286c7438e3913e6170c2e3888c841b0c742a98daf158507961828c5c83670eb43f581b30b86171c0f2844d1c9a125c10689cb13aa38a44f344979406282c7148a18841b0eb42e185c70e5a0ad41b08cc312fe227c7578979117626044a68cd312121ecc2e583af07621e6c743882f10b614442f2809b014203e41a284970d7a0a2c10687371c2e200c2f4886b080e148224bc2b5198625e445d879b06c20ec405085cb1d0e216c04d80f9068a0ebc412886912fe227c7578983125a26044a6839f092e36e40bd851710d51cb654e8a471c522c222f2ceaf05aa079c0f081891c2e148c2f487391d7d144615a83611d5e1e6c5d682d11b5a378c0c4809b092d11362ce8e4c83cb0d8415a830500d607944f1859d013e330c0f7cb5b05a101ae50a859d013e158403541e58f360ad41828e6106c20794661897f130225e444f894d11763abc5d682d11b5a3aaa0f2c79b056a0c1473087b30b9616842ce85e5134e3ab457b41b3875a3a8c6f78e4b1d7a3ae44c1892d1d4e1e6c4bc8bc70f6a22ec4bf8c2b113e22041cf83af075a)))) (q (q (ReplayFast.packedGroup 6 0x102c434802d0056272c4f381591bd2037442b891888d31e6c51d89e3134e2b5c4118d8f0cbe00f446f86f309ce1ed45e5842288330d843cd82b513ee26f45138a4715ee2c24571830503ca027c2848c6f007a228444d88a310c225fc4c68813121e20543dc89ad0f6a14dc29283b1075e0e7c31e84dd08ca376a085c3610f360ad42f18ebf02161ee44c6898b1212227c49d8be3117a3abc66187a506c60cfc1a086bb0d66043c226880b104e2ddc40f885f111e23fc75e841909aa05ec10c8dc300be1bd4131886b01f2001c04d88390cb6191c66a804108c211a4292417b913e06240bd82d50a3221aa26ac06100c63ad407c4419821e1134106c5e310fd078615a8361175a06240878eaf0419042e2268ebf1d7a07847288979178e0ad41b0897f113e3abc085830505e60eb46d0876b1592288c52087ed02c22ec470641e19b420eb43cd83610f4a11345da8ebd0d661aec1b18cc302160c141d783b1056a39442d38ec109aa202c41386f310be212c44787b5131a262c4c78c2b117a334c3b58ac914821fb4706850903c1042e1d783b106c21e6c15a8ebd089a10644bf8979113e22ec5e38bad05a236b43da8c8703121bcc5ae888904320d140858dd8889b1dac51044198f360d843d286b30d76330c1b18bb51d7a0ebc1338d8f0de61ed44c6898b113e22f428b440b86c2330c3cd87a506c61acc13386bb075e3b0426a86f30a2e373c3da4267875e0eb41d8879b056a357408788a11136204c45d8bc7068a1ed437786f30e561c9c1338219111e222c6d4806484cf06240b981ec83cf38641b0879b16b6102c5a589c113f628a40f38551089a10641828a490af615ac2bb8ae516162be42e885cf042308444bc826717a5084628483610f360ad466187a506c6169c2d286b31016208c5bb885f16ba3a844c6898b185621ac45e833f0682084407c8139000e14f422288368833113451489fb13820d843cd82b50bca25fc4bc889f11762f1c41a8bad05a20d047508bf315f2062409e841916b917962268a2913f627041b0879b056a178c66189cf0b4e169441a889b03ca267c52485d10ad62c2a226c551145227ec4e085e30f6611341828a490af615ac2bb8ae516162be432f85cf0c4e25fc4c0890919a63ac42f48c8b0d6a321223cc0a11b1d11363d98a2913f627041b082b508f225fc4c08979113e334c45d8bad05a236b40c485e515f207946f18a490af615ac5728b0b0cbe173c22645e58aca17942e78b0a88f30e7c1d88551145227ec4e083610f360ad42f18cc30f4a0d8c35d84790c4e169c2e7880b161621a42b3856b02b22b945248bd5813e07946028c4a88f3154451489c10bc62be42b9857715ca292432f803d1cdd079e23c8ceb16960bdc54f8305149228a44fd85c306c21e6c15a8b191b762c2c2e885cf03ce25e445d8bc706821edc07b826717aa2be20f3ce4b060a29240b08a2913f627041b0879b056a330c3d283630b321aec30984e31c76169c4058b7710be2d7466a8ea103ce26344c5889f117a0b5471f834099d711e45998b4b145227ec4e08ceb12f220d471b4ceb969628a44fd89c106c21e6c15a85e319861e944e786bb0b4e20d4466889b1b6a0b440f28097149205844cf813d0ba205041a08b0b117e36fc4558dfc933f0d843cd82b5140e39046e98ea0906b0d843cd82b511762f1c1a08ea117e620d223ccb4b08f20c145248ceb12fe227c5a58305149233ac4bc88bb1302334c4bf839f15a205841d68a9f0f6628a44fd89c10b860d843cd82b51b762c2c2e78e5f1c761424430899f03d21aec35e8b7f9b1e0d7c0f38eb2933f14244fd8a291d0e2c6448483af076227043cd82b50bc6138c30985b30b5e267c1188e91095e3a2c2938deb0c4a2dfa748c3af076220ac47e8e87056a363c02080a10aaa38e2745c85b056a013c25785270136376407c817b068907a639981e90e6d397e51489fb1382178c2f48e3a9c6f1ddc57c4ceb8f36330c1b183ad153e28a44fd89c10b8638ec76085cf1b762c2a23ccb4b06c21e6c15a8b3308f2226c45288bb130a330c3d283630d761acc58c8599075a2a7c1d78a2913f6270c4e085c30f3638ec2d38ec1103e173c4438b0b17f6151c2c785930196104c07b8035068a05ac10c447986c2178c5d6818908f225e445d82b505a2025c6d6839f15a20eb454f83af076228a44fd89c10f361ddc57c81e51bc6026c52481611b7e2c2c2e785091d0e21846ec86230ffd11e66d683ad153e28a44fd89c10b860d843cd82b519861e946ae86bb1016363c48d85cf0b522c2c0f28e8a881738641b0879b056a2d6c72f840b0aa22d2c4e08a2908f21ee44c6898b113e30ac5f188bd19861e941b1833f06821aec359810f103e21647638305149215ac2bb8b0b15f227fe09c8de888f328a44fd89c10aa211e41828a490af615ac2bb8ae516162be4489c50906ba26344c58c2b17c614dc220862686bb135428483ad0f361ed464386ef0de60d74313809b12fe27fc48944798aa20d843cd82b51d222eb4168818908f215cc2b2857715ca2c2c524865f007a179437984e708821ed45e584768bcb0ebc1d88a2913f61e6c7438419883220ba23cc361056a2be42f281e5161615ac5244419945227ec4e0855106c215cc2bb8ae51492197c04c8e3710061aec27684190f4a33ac23c440b9c32) (ReplayFast.packedGroup 6 0x164c2cb812d097e016a26ac03116ee10f2234c2d117a2148a21ec4db0833050c5ae440b85c609a4172438f8a1e10f429e4267837e0c6c102409981320ae416841998d06011424740c38c3a2dca025ce1902f62d6c061804b16660ce43cf838f0fde0eb41cb89c314562a7c0cc8a490af6058418a807307fe09341508393025203ac06281f3801e004401a4199945227042a88361073e0ec43cd82b50bc60c1471b809f03ca226c45188a51176205442a898519861e942d285a70d621064572803d1896036c0ac886310ca21645bb81391c3d012e599817b16b60ce470c879f01860e3c3f78b71075a0e5c0cc8a9f009629220ccc17b16b60ce470c879f01860e3c3f78b7106c20e7c1d783b1056a178c06980471c6e027c0f289c313f628a444d88a3114a243c42a8985198606642cc85a715ca2c642b18c4b028a056430a88630b86175c4158b0b088238f20ccc17b04ce2d6a061ce1902f62d6c71d840b0332030c5994199873e0eb41cb81f28187154428a8361073e0eb41d883970f360ad42f180d3013e0794568889b114622943f7881510aa261466187a50b3216943588b190832160c572852f0bae312c0cc80c3028a14941fe8617082e1d3431a4419978e0e7c56887ef145227ec2a8879b08be13fc2b3867b16161d3c28486e90a4a21843da84070842173c46e8e8688172ccc1cf83ad072e05ec5ad840b03e72b443f781f2881738ec28a8e1906c20e7c1d683b1072e05ec3cd82b516b6178c069809f03ca270c5158ad11146229402387ef10aa261466187a50b321ac41338ae50ac6312c0cc814507fa186c15084fd0e9a0044218863486bb1c1c32742678fde2dc43cd84ff0cf6124c318842d0e9e1d6437482a700b6057c30d86190b32170c65b8cc283e72a7c73c8a48833328a418288a310aa2edc01e84b91896066408a8159167a219432e81f316ed066601e88a310aa0c1462580db153e051405783fd1a260a9c0cc40c3807a0c1462580db022a056404480c310c5012e0b0831507fe09341c9812d0252186c07a84ff0095084627e861a83d30a9c1fe41e7854e1d520bdc003021505c60b782350431042e7108a6680c31bcc2208ccc80bb0b5471f8344805705c40c640039c322d6c2f181e702163afc015805d0afa15d42b48579176e0ad41b0855108161e6c0018305139628ec51e8a39083217441084003856a0d842a8840b0f36018420c800312fe25e444f88bb178e07941a087b713962752001c361056a330c00185a50b4e226c0f289cb147a17444cf4061856a0d84205835d00c2099a02ecbb5089a39441b0879b056a3af402e897911762f1c1a087b717e6275202ec05d06020bdc75e83051ca2170c1b0879b056a178c66187a506c616942d386b31016014c5bb881f10be24040f485d10b9e14245ae86f5050e3a844c6898b131e24ec43588bd19a60cfc1a0817b04c603e400388390cb61ce43238445008107a671584691cb62b0a030c3610f360ad441f405d889a39445da83610f360ad402e81e91ca22ed400188cd113636cc03040039986169c3cd83630b4a209c44783610f4a1acc15a88bb178e20d419f8ea100060862030ce511986169c3cd8363176a1694405891f06c2017415a85e303ca0b4428c851d00c239044cf85d3068200c401688bf185614f2030c79b027a17440a08341117e22ac17184691c5901763cd806100ba018c5034267919e36ca0f4c97f12f2227c45d8bc7175a36b419f83411d421edc0c4813d0dda08644478ebd00c900ae75f810b06c20ad42f187b304ce15442be85750ad215e4205802b060a28ec4e58995147210643138e870cbe25fc4c089791212227c66988bb178e17a475881e91c721aec23c402b856a0d842a8840b073e2edc1ae841909aa228c4528855130a189c016802b1396027c06d44d5875e0ec41b082b503ca378c5d682d11b5a272c0c4809b1d82189c609841c883315442e784db09a6314c51e865f007a0794738847686bb0ad41b0840b0f3628ec4f18aeb15ae197c01e8e6f12fe26044bc8851113e23bc6698bc70a69099e0858ebf1ca2178c1ae826712fe2604669897911762f1c75e844d03d21af435d82b506c2227c75783050f66170c26a85cf08322dfa26ac3ad073e38ac2348e05138d11a671587ed1c1907a63d9879b03d22f9420cc3b1075e2034491882f056a0d8444f8eaf0f6617a474389090f36174c284886b08d212bc20c85271bd6189404d880288d30ebc1d8882b11fa0ad41b08eaf0bd2010432f8eb11d2110660288e8a86bb1ecc1d783610f360ad45da8ebd089a099c4bf898112f2227c66988bb178e378c5d682d11b5a062404d835d1d72078a1aec3af07621e6c5f28ec284cf0eb42268ebd176a0e5c2e183391986189c2cc85cf04ce0e7c71642678fda18540af876b152e2c4c58183170b26267408241e181363922085c3610f360ad408585510afa15d42b485790832102c13387b9131a262c44f8c2b17c622f47578cc30f4a0d8c19f83410d761acc087880b10be07841828a3b13fe28f2133c2b506c2102c13383051396265451d8a3d122628e2133c2b506c2102c2f18bb704ce25fc4bc889f178e39440f289cb06ba28f2205c06d140628545ea8a1284cf1e6c1b087a50d661aec1b18cc304ce11a466183610f361e94359836304ce1aec1d88da11016)) (q (ReplayFast.packedGroup 6 0x44007898898072dc46014ddd801e37727bac187082e18d27b9c3ad13d93dc62ce8d069edf3b3429e4f6d86d632ae17a8caa9ed733ec2c74b798d721adc5bc495789e219643758957139d3da62e38c869ecf0f1c1744f658ade124a6dec65f1b793d8e3cb83611a8d3d8604f82f905a13d7e1ad89e29ebb172c60c4f5b86c21e927acce5f13c53d5e11586a89eab06dc1744f53802602aa7a8c58d069d3d3e15982e49e9b005c22b4c438e1a310a603c2b3180d009600a80249e9732ec3db4f498b3a33c27a3ccb319e13d162e385090b3a14dc6aa8cf09d870c0c7614f43863a033a7a0c59d18bd38762a98e1c9e7f26346158de89e7b104c22c4f3b8f7204fc29d4f3986de3cde2d387a69e6b169420f85209e6736fc6174f318d7a0a3439a4f2385fa027c1b582b30aea3c8a797c80d12461752796c09f05ad3cae05b85d10a752fc64878bc717e13ca64c687b49e4f1e5c1ad87a49e4b134c26f87329e470e8c5c74f218942163a021c04301bd2d663358b588d6b0c1435a4f1f892a163a0a5c14b0be13c76081835291ff23fc27a4cef8d6633ba78dc93d131e31f26cec5091b393c6672f83de9e2f16746634f1582061652789cd090b3a25645f18cc69e23326c3db4f0f857638d2786c90f178e1104379875d0f693c2e07a80f3011e0342784c4f50be91176248845d09253a5615487509ce30bb473882ea92e70e6415d89731d2a0cfa1c0c22b0d590dfe1bf838100b52e1e3518253170e1b82783c3c90e2e1f3a782c25f1d090d963d187a70d760d9440f43d385020f4a781c4cd025a016a2b9c4ff0ae61842780c6711dff06f432748c586c20dc41db88c5103d044e27585ef0be213940898b789dfb1f5c77dc7191df30f0c3e34a0d941a003c006801112a509863db8bf31d6609845ae4ef789fe1fbc30d4ef38c9e3bcc3264ef588a200e2779c451038a00e2502c05312a21afa481ca05001e004400689029de30acc17a82e09ddf13bc2cd8ee09d6f05442cf85f0936b293c53e8a6d150229c44b68a6e8807100c75b44dd936a13720f9c9b503e522964da88a49bbb26d46ee4e03936a380a4edc9b513b527a64da89e880cf26d403349d7936a275a01ac9b5006900de4da803693a326d44e84039936a00e24c4c9b513111b664da86d88dc326d43704d75936a35d236dc9b50db50e2e4da838a962326d4588405b936a016a776c12d02420d42775c11f02093ba6122822c9dcf048c1fe4ce1863e338220cc4d308313b960b981b09dc717441d387ba9dc3171c2f74edf86d61eaa76ec53d09b614ea76dc3130772346a76cc31305dd3b5e34387908a2314445d64a2b8e2a28aa76ac7130f8d1f4e3e987c69da719c46074ed188b2153a767c1a11d9b02bc1784ec5807a3b12765c5cf183137866f081ca9d9304142c94de184fe3782763c6f719c503660a980d89d8b10fc23a4ec38b3a20543b28c689d830e9c5bc4eb9888a20fa75ac59d1915099e33a82669d6704d409b87b88e831f3c3a087c89d5f0c540648c109d2303242b58bfa9d170f1c3e74e79862a033a738c27d039539be147836b1a39397e5f188ce9cb70c540b083f69c8f1e5c3d24e438f2a1e9a720c2e905e2032419b4e3f8dd61cd212ec26904b938e60ba816d059d097612e83dc9c6701f45b54e2f8f2a390a70fc5571921383627887389b570d9c6d54e0587920d326ffc367059e37f611c83dc9063026c4184df38b3a330a6f3c4db0c81378613b86a89bb708a43574dd985020f42368c2290da1374e2cc86149b7f0dac1d182b305ea26344c9889f1156205c16782e103aa36d61b583dc9b6708bc1a943a185660bd41d080bd05c536b60c58e469b530da46f044418b9e110429b4c6d85ea0e646364a278dda338a2d5c80b123616aa4e1ca270f7120561b5809f0b3a158416888a3113e20544bf85230eba317a233c5090aae027c35a82d11136228c487885508cd229e06d88a705c926d64e189b49b431fac7194d4783de1e92675c1c90ca9147e28f847099ab16643d346fd8dfa20aa668c3b505c605043dc4ccd86e237ca05ac3b5016a0b8a660c5a50f453226131882a98df101424d4c6b93aa22ba1f4c3e90c29314e2e48e2e918702f429d43759016230c1ba4bd38cb62f4a602c37d0699270e3b589c297ab0ddc1a64bd38dd618744074bd184ea0ab25e5c39d1bcd2ed63cd83b11ac52ec66a3873897131f543e244b1895e12c464540618b9e01825c1c1bd16ff0a741414b7383760efc1774a2b84521aa2513cbf3100d288e1d182e094271e6c668466f8e0e19ba503c79318bd280e32686530e1e07224ffc7930dde34724fbc445007a195c04f85570a12228444d88a311e2243c40a885508ee318c2918c4b09c6170c2cc81450c2e1e2c30949e3851e25ca4eac8991a15273e2228cae939714242ab809f191232424dec50918c63304651499f8fba25924cac3bd0fba1f22489c86112f124362a9850919222e2463448a58d9e1b3402d48578352187c17280bb1005212e02b80550dc920fe29e89150c8920e66118476906f1a142494835888e11245af474d8a12155c6ff472b8202165235ac5090aae027c48685248c6313fc248445d881e1172313c4ff0c3517a637487508bcb155c6354575970622a2123c34f048e0d5229ac35b12d9145e1318173042d143e1e3834c89bb) (q (ReplayFast.packedGroup 6 0xe2824c12500e925a6008800d001e25a2157c883068216646fc424b840e081412582ae861b0c347cc50478152184a822c64f038e3dda821c1c707960ba2820c71903e540fe039858101e1183e03980f101d6183c2c0503d8e160a7c3a94c09981217ca7f3c50919293a4e13882ac9cc30cac1fc83fb0546049c02d46fd8dfe1bf2719c4b11cc137fe0dd8ddc87130e241c3805a84bb164c2c78101093e016a0eac36b04ba0f741678dff03aa06c47f3818c8c7f1e4c1d1863f0c3e38ca130c36b0f2623444bf898d1b6a0f7c6588c5f0476098408a8e929ba70dac468897f07be317c0a28dd2973722ac435861f173530061ee8c01059d40ee18e831b008d40e603a861a955b1e745564e3386d60bd415987b7131a262c4c9889f11562f8c40b82e105c6317c5b18dff05a238e408b84b91c65336e37b8cdb1391089e113800ea06f1954327866908ad40d638c87c6a06707140db868e8e971d2c30a503186f60de402d4dfd87720ba211ec23d1bf92e1e385800c96e32dc45c34f0396e23c0a26ecb7109b922965b888a49c072dc470149db96e2276a4f4cb7113d1275e5b889d6801f2dc4007400d96e20032008cb7100211b665b886d88dc32dc43704d7596e235d2622cb7118891b6e5b886da87172dc41c54b1196e22c42023cb71008d01265b8804897032dc45c0405b96e2016a1bac24106e940be3b48b32a05b1dc43b58b50a05739ec814ca83204f1de45994b978a1614345cb502596e20d341a782230202016a2dbcb711bba0034008800f007219422dacb710b6e16d402d502384a20672810c3191b5d398e5b880111cc533f65b88cfca03f2d3c1d18acea03b185430c84c501510dfe5b8837ea0372dc4339848d091615fc02350198a8e153c2b780cc9cdb2dc40088e6ca02f2dc43298b810c9d40565be8732a027165c5e2858f202304847d7500f87920d3413d87cea01b156463147bb87461eea805cb1d0f262c6a804cb4d0f262d3a803c6ad0d4e09ec116500596e2003c00680110065400e0d4865d0c893b5e19587eb1dad245648a853e8947104c25150018cea193a5d9c67717653ffe06582f09ffb06444f04ffb88ae00540674ff98e321f3a7fbc6650c9d3fd6334864e9fe704041a94ff184461aa27f7c6f714fd3fb63448f5a82d303240b480f29fd7300c1034fe98fde3a527f3c87710dd3f960b086189fc71a243ac4f478eae1d4427186b11e8e17ba149c23305253f864c58b649fbf0eb415d82e69fbb1e143bf861099731e4c65c4fcb8cda3f2a7edc789040d3f66105869a9faf15b479e4fd5942630d47934fd3837208127e8c1c70c9d2d862b68b609f9f154c7a24fcd8ede29ea7e5cc030c9d3f260bf8b7f033d3f1e0bc8218827f17443dc813f0a813f165b884a1093e0404081805b170e019a7e1cf271f8330d47114fbf838606127dec4a108ad3eee5b8868509fe15e46d08611065a0cac02388370922103c0144fb98d0a15e42454e7b8ede39ea7dbca6f057629b27dac4bf09492d865b087be9f670bd46394fab8a123e9648987a294a30bd41808a50936b29c4537835b13693e8e2cb858f1f0b048408247bf8eda1dac3b4876f0a8e152462b877f1cea3e747cf8fa31e7a104c24987bf0f9e300c7c281f304f209cc7d280c7008a27440c2819f00b2094c7d584a49f4b2dc42a384130a92315c3c1877f0eda1dac3b4876f1f4a011c7bf80130402164c0ce84bf1f6301542e047bf8ed2151c2a48c571cea3e8c20987dd0ede1efc0f9871704f6129402b8059097e0e542c9834d1f5f024c0824c5796e2315a7d6c2fd073239fa7d5c7cf0d5209e40f9cb71001a07ca7d4c2790d5d3e9e5798a7d16422b2c7618a429f4b2dc40f989d11f4a033223fc0c7015603d223ec47d08fe133a7d2cf851d2d3e8e5b885490efe1f743b6876b0ed21dbc7ce8f9f0b2e163c04981211b0a170408284cd1f4a124c2278fa303e53e965b88e9f0ed62cb458f8b311ca22b747898b2f07023c1c00888ca9f47008c1e48fa1844a0d327cfcf9f0b2e163c09084c50b813e7e25d82b09f3b0e442cb858f024213242e04f9b9c6a32ba7ccc1bb05d1036604f830301b105a60b38169024601140784f9796e208a43704f9582520e527c9c3cb1f231c5c3e34f8f85021c722bac575171d3e365b8800f002200344a24f8b891e124426184368bb71f6c2ed8bf89f133c4c5974f8784e6081a2edcb710ad2176c3e28b810a8d3e165b883cb1806003c008800d13a207cc3c482ec9f0701141044f5b808a081a74dc27f1bbb2dc46ee4a018ec22802462c36b1189012e162804a8007074c001417b8f5e05ea035c2c500d5272e15989ca918b0dcc4624dd5813e3752025c1d30095000e3d7800299df1e546774835806220d2679c55719e505ee162817a9d131e5c7444c71803e31c2035c7af00d536563cc8d949b6f00bc6db49bb8f3626ea4e5c2f9139501b60368e9a93e30ce44f84d178f36345a711c79b1c45205618188149b570c046d543638f2e0d8a6e0c55f1b8131fe30e8c7e9e031e5c7ad49cf8cb2273a20cc70f1e0101c60388418887b00c421e49ad8f3626b268cc79b1a313e06389865496e70c4c5b949a1846e268270ac2771c293ba60c08ee89eff024c0664f7d96e2003c006801111f53dee5b8800f001a00444b24f798126033a7bbcb71001a) (ReplayFast.packedGroup 6 0x2a845698b3f169a25b453447c1a13e265a244d02f0866132421c8489090e00a42428391082e1f042cc8b330d0a19cc59a909f21fe2f02612c391005200547c2859697830e5c3e1c7a312f22f1c6288b368f8343fc00a8f850b32165c3e087c30bba176400890630b8209cc068812b024e1d54076909f21462cd42ad87a312fe39444848c8b1605265e5f187a3166910ce3159139132e44dc0068c2508662f0421388ca97832f04731513b953a29945678dbf150144e64cb8c250722398e356834b0b29265e3159137184a265c006876d1cc544de8778c24932f0e444cb913585021a9a612c62b184944ce86e913199363b1a0eace3903a943a655c8b4516a22d2c8748a82a25f2d1c5508b3f19d229a2896cb4916aa2bf45748b4f16823c4c5955071856a41c2895c54f0a8e15c47bf511995f22d1488c8b50a2371c7c7bb43eba2362bf21f4c3eb07d144a625e84110861449e55c8b4516962a0c15a86b320e1449655c8b5302f62a0a891cb2516422c8c54a90dd14b9448655c8a83056a0d0288fcaab02f629da88ec555199d446e5748555161d44665728b27167a3c4c5a5511796a62d145728b0b167a3b1c2228c9b18fd44565a486b3169d444e15a8359068127e657c8ab9168a2c2c59e8a83056a142430e89f91d8d444637b87bc9b7b2b745978a5f163e36f45984fef9fde29f2887c011001a2742612cddf184944365a386f7167d442e2848cdca21327442ef4ceb8cea33aa883c55f160144162ca81030f0e00d47384c2588663094881c011001a232a86ec1a90185309686e8391072e0a0413e83bb07920f142c7902f1849440654f82f515a1309682785c3166619543b78c24a1bb43744cb50fd8d1643ee3b790e6932f0e442ca8011001a265c21b4fe7888a3f9a86ed02f21b943e687c879b0f322ad287ccabd0f3a2d2286ec3910b2a43e41c885950b1e43ec2e1839716662cdc87f87b913162f8c59a90dd1cf543ee87f90ed072e0f2c2ec85dd21f619cc34590fca1ff274c55d879d168d43f687e8abb168e2bec59f8b4d154229a458682bb0a122f4a87ec0f7134639ec5588cff20e143ee20b90a396ae2be45a88b0b0a12428a87cd0ed0d0a2cca08ec0931efe047407a50d1966e1ee44c58be3166a268c86850f393461e92876c435087200544cb4485890a130c21c50cf89861d52827c47b081e10d2219c00f0866413c31790f8a09f413c6efc76d16653096855865721e61a1c59a89a3166e1ee44c58be30f4a1dee564836b14f510ce0078279180610cc3178184886743bc2194773851e2b22219d04f04fa09e42198185002633ec7d18c25072e420408280550ee61dec0cf868921da170c6ef8b368867005c009843300ae433a874c6b31e01433e0829080a13f268c59a4ddf8f72262c5f18b3513461e94558836114f5309687790e9209e005c009839719f642042c780f7020a047408d85dd00ae03442198487091203b43bd876d1cfa33fc84f88bd184a377a827d0cf209e18bc00790f984fa43de1128184a1eb0f24007504fa19e005c1cb8657072210d41c0847b209e003c1e483c513be2ccc34590f3966e431e52f8b2d165e2a5c7638c9b19d142ae85590c6a19f18ac86750f1934a1e6c55d50ef850209e435450ed934a431e8638b54a1d71fbc3aa50e98796003a873cb5b1561047608e8104a1cb2d6c55d50e395ca2c2c2ac8b26a1c32f1c7634c79961e2d0463c8ae8984b274c6128ab0a1bf0ad461250dd93463c0455850db94fa29dc53f89cf14e5436659e8a6715722b445a28b510f3a0a3c37586b31a39435e07880f3024602aa86ac61d0c85434e5558509155143463d190a5a14a2bc2867c3910026005c21b90cd80ae04142ca50cb931a24ec864cb2f16062cb456e844518fd431e3c98799168d31468628c509caf395c5a250c5965e1bdc59650c38fbe1842860c1a919b542fe5818b2d139e2b7285ecb55161a171c59450a7a14e2c0a85dcb210b8e2c1285ccb4f1612171c59250b7888a2c1a85acb4f1676336c5a150b39676111457150b1965e2cb4857c79919b542b6597861d165942ae3c987951691428e5a58b4515f2428c59350a99616171c59350a78b8e2c7a852c59d163d28f62848b028ab728f48528a3b0ab62bba852c5530aae28fa51ecb0115d6158451e50a38b3a33ba850ca8d153a2a6c54c8d09152942764d1909ca13f22a454f8a49180e2c2a84ecbe321361e54597509b96c61e8c560859d158d4266080812906a5425e2648414a12b016c24f89d6a1271aa43638d7506fe3fca848c27d07a1423e04980d0a11b015c02c83929fcb1fbc7f2508b87520eac5ae5089834e1bec3215051801e4142108c7ef04213e6e30e8f9aa10f0a74842c3bf07fd420e1548671040d420667d8594a0ff1c2c0f9507d8eaa1d3c13782430cfa0aaa44ec4ff113941660dc9058a0f7193432a866b039141e60f98548a0ef19ac327507584fa0722839c6b31cdd41c61b08f0120df3aec1a0506d97021f12835c0c920d30c5417747d38e221f4a833c04903fd41960dd82f0a0c70f2c008506183760bba82fc455007141761e28f76a0b73a6c32950598cd6194a82bc3b9069d405e0df8671202d41561c587aca02f405c62c505384e61d52828c00d002224c2827c281001d41364398822a00f12848034fd99fb20d32825c455001a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4465e51f78b2a0d2435651f5836a0a0a8f9c5091b2907e60db82e903f206128f8c7c30f69456638887e122b146568ca8b0aa3df00344994987990e1bb44c351ed87462b228f5d0c30386003a89bc2210309308e3e18cb697471e543598ba31ab12f3e5e78c23226d47a63e389e10e39479e033911aa03f407c54e51e58fde35fa8f1cacb07462a628f0d1c115ed477e1b58d58a3bb088402d51db84560d52863ca9715920e8c86351d9801e475e0da90c2a20f427c5968b351662297c5648b2f214a1e54375828f0f82441a8e9c34d1a7a06048615193801e430c4f082710ea945b600781c1218543de59d8af31672464c6774cbf997e3562861d0f7001d41ce2ec90c2a09f1c2484a4029a2be1da48af876d0051327e0bd8a7a98f3474c29ac1c705d100a6315904f22be10d43458c3921ce30e48af862b086a19cc3458685090e10dc02b8391090a00a482784330a6a1fb430d816118f2294e59b8cff14a62ac263cc317193d14d661c915f0c5610d4339868b0d0a121c21b805707221214014904f086632f487f865720e62cdc29a8c78a0e7474c64fd16d05d530e63b7915e94a705ec5408a7d149e28c453681a90dde0bfc1d68c9f16c925b66df8c388a6b14d4529817b1cc62a0453e8a4f14e225b45364a5394a62acc55e8ab714de2a9455a86ef20e532f68c88cbc8a6b2af45a08b4f14d62b5429a8aa2a3ab0d840f251d38f1a0c7481c504fa39a413a8e8c6670ce6473e3b68434a39b1da48af504fa2be1db4827406f9a0601bc44151cb94be2b2429a8a96a3932b8486e8a56a38b1c5c007504f8866457c6b784170c5610dc21a904f00ae016424386850d1645448e287dd0ede1f1c8468bd107f20ff41968164a38b35bc8e291c78ede2ac45788b1f166a1e5c8b3897f1212341c58151c59ade2bc458f859d1669441e4ac87349b47368c56c910715d5470e8c98af296032c045864997932e2b4a8e0cb4d0b3a2c928c9d193167d35be3ed8d6ea37f27245a24fc19f82220a8dec547087631fa8ddc883186a284a8dcc9a50f4e398c55e8a6f140e2a92681c1a91a05459e3d38e6314de317c5524bcf967e2c345a68b29179e2b9a75ac5d70b1d2b3e3cd8e23159e1ed263cd12f1936459a48fcabd16922d045358aa31c160aec0d4861d18f220ea464c6f70c3a31fc4e487b5006209a426d8143104a247c46485d3076e2ffc52b804b14e5367637b861d1b392d1e5a38b0716463ad457a51b79bba07cc17751ab8d661cd24ddc9bb23562ad28dac2f305dd46ce55b817b150146c655a817b14fd43665ad8aaea0a7436455c905316a138267048abc98f324f463c51af95762abc2ce8aa8a35b2acc1cf8acaa15342a45a94e0b9c162bf28c5d18b0f6946ae6438ab6a35341f43544ed98532095a113c227030937c601a80371db12b3e6f88acea00b3dec8028e2320a142de1268392a0cf0c4c00681bb16e60a7406290669b4f2ce45708da7216e11c28d3c33f027603e2724c61f1c9108ee39c823b0e6546965858af90aae29228c6c3450682099410c51778f2e45da07fc00d01fe4632416c11f1059468e19980eaa3430aec64a4ee782523b9a8cfc05501fe019c116519d9a822872580cb010b3a2baa8cdcacf07322a728cbd197151d1dce3b98a5ea3330aec54f49df9eee277c4c4408f811e00d28cbc399158146564e58a48a327167459051918d4e09ec356518f95622d9454b518da302016a8c5d18b0dde2a744d68ab6a3172acc4d68a989f6f00347db5189961a2bec5428be91495461e0c78184a30b1e5c5585183956e330c54051818e2e087c354513ba27645fe0dd82e905e20c647bc517d8e3206f432a517b853a0fe28bccaa507462a228bbc361068945d611386a89f6f003c4654cff99fe3eda8b9c2eb05d200d40e081f2a2e31c3c15090eaa2df071c178516d9f5e16528b5cb271492158457c5169952e0eb4558516795762cfc5a38aa10dee2d928b2cab1073e2b228b1cabb073e2b4a8acc2a10ea9455e0068104a29f16b4014513b9bba07cc1784b4387322b22219c62b08651f0e3e186ef0dda2ce23e1cb3b0dee2d0a244c991125a2b0489d8ca3157d10ce219852b0912453c8ac915f086613242cc865708721a14345867322ae1da40088397078a2cdc855909f0f861f0449c912ea2c313242958436a2bf18ac599515d8d662b3a6d9c3c51b65456e11186aca2b343bc0085157879200428a7c4330a56453a8aaccbf139d41b62ee906d22a1454e5868a851542301c52551518bba151a8a7c4330c5600a28a6d0ef0446452e39086a8a29345145a85147866a1002899cb53168a299c59e8b4b22662a7a8a2cb4514ce2cf45a58ad115061e5435986eb1cdd12263158488a23f447c5874f858f2e398c7c28cc2936b26d454251439572330c541514194d62a1c0f28a4ca27f16cc02d4b0595b22c045838b051e262c2289eca81198e29fa89cc979178e1edc5a94b7d968a2d445938ae5167a2d2c8748b7d1a11436e86d8a80a26f2d1c5738b0d167e273c5a6513585021f12829c35b15a140be15d8bd2984b299c5a58a8320e62b42244c489086630942c391350a5600440144c25886614ac612499786b2265a7c2cebb067d398e1b0835b14e136665588883159131464558ab914ce2cf46cc8a9e891310cc295848897830a0482949979576) (ReplayFast.packedGroup 6 0xd5c3d3897f12762c4459e439187222a1c62f8ad4872347fc6714105967a31fc5a2402980521324082915f0a5612121c2c98119a636f21c1c0a100d904168e683850c560e0c219915f020a35bc7ce410588f60e1401484c90c5610dc00a839107063e742cb85b3020911ee1c28029099218ac8af847b086e0e441c185990866195c7ce85b300b6456c008821d0e36427c85590ad166e1f043e18b2d1272256432181a105060a1439a8b30a16b2b441b58a82884f109c0e549c7938e382284ec073234542062d986070c0a07a402d4eeb96a62ae48dd8ad09b4f2fe4302915098f3182c1fe4bd192722f8c5a98a83179f281c5684b9594b206a45474b93969229fc5038acc968f1fbc153903107fa0fe40b08334962346fc5a9454d807200d42a64487854e40c412b44858cce19cc21c447b8cf21a1421c4383a2be00a42c484c9086612142eb85dd243a2d1c243847b0cfe1a2c2a581f321f62e4c1c18b1097272e4c2e04b47a43a00a4264862b08712c165328b3b153a06a485a4915a0620d42242d15f0ed21212317ccad088a2452242c62f0866457c6b78485005216242648599082e48742e08055024e04b431584390d162c141a791c68c5f457c3b485df0c5612148af80290b0e170c2648599229e16b40088439232219cc59b90ab23e21f044c54485a2be00a426486790d0a1212215d0350021109e13b920687070e0c5ca43858a5600a6014841122be1da42c790cd0052104461c915f002a10cc32b8385085635bc84081051dd6015408d862b0c5e109c3458673220e2c163ee83fd17a21f1a317d081020a015c242c76d087110ae1c280290822457c3b6842b0c5643f4876442b8eda104400a862b090a43b42438595020a046c3bf861a870b18bc0148411219a30e48af8433082e195c2158b050bba00443b6862b18f21a2c33a8e7b1b462f3c84e88ed168e0e143ca8da6968f368c5e7909d1272427c598909b12fe242485f8b4698f318ac32b8c790d1a43463bf9034960b10ac31780290822165408090cd0b8630e48af843300221db43158b0521a20c6c7cc50d1a1562cdc84f90d1220a407a582c5df02ce103c00a8657160a31e63399106960b10e403980590f0a1e1c3b7854b01560e5407a834d019a09dc174442b8c5e00a42088595020243342e18c3922be10cc20b8657242e17743ee87c7002231e481a86e9085642b43b6921b0d16349c6d18bcf160a142487b8cdd088a2b7290dc42b002e066c34684252425485e31780290822165408090cd0b8630e490e801108562cdc84f8b31220b2cd459790a50dda32e276cc6ed166134b657b8b09153a272c5234c7986ee0c845f4462f805210440088c390866457c6b785d70b2a0404866862f0eda10440088d6f2156165408085c30c5612143c2876f1a5a2cdc8f88c79240534b64c58be3166a2dee5988b2f14f6477c564462f8b861fb4215862f0cea0cac14e8d2d220918be2158b370eda10ac24287ed0b86005c20b87850ede186c0cd81610c5e19cc5bd4be9869a09bc1fc4b7b965e2bc45818b3114f6290490a8c8716f62fa2317c42b0d1a441421283571db110ae317842b242740c476cced900b5433e15083fca19b00a420890cf22be1a1433c8015243a433421c50cfa2be1da48af86790d0a487421c8059005210442ca81010866484c008877f0ede433c90b5213a426457c33c8029082230e490e921b166e121485585950202170c21987eb00220a848678755069a1ba41ab8b35243f1ed44c58be323c148763b6915ea437474c0085213a2be1da4014915f2426104434286790eda43b68768594a43315542ab8a38a42b2b74578856314813f9e56e8af116063f9c5965213805200448af87e90822165408090cf086635bc8c8866d0cf2175c34285c30cae484c300876d0872016490a876f242f0e541a65215a1561fa415087550dd22cdc86587b4a4271fa433c876d090a1e1430d51cf8f6a1bdc8e7521185520c4c1fb474b8e96184a907cb45167a2b9457c8b0b0c3a1bdc885520d95f214245854b4396862ac2885c4450aaa442a905c22f241309dc13d8654a40f09c412b520586f23b62901c7b9239e321c80f4ed9843a3b62900ca9f07462b428ffcfef0dee2cfc1b58acaa3fb142463150cf84de433a8f4c2430699478685287a6a3a308741a651cf959a30bc54d50cf843a09ec867805a9ed71ed45a28ae5167a2c2c7a8c98d0c3a24ec5ff4c39a322004248bca81164a2c2457b91e1153a243452344bd853a47d2014d15f0052163c31591ce8053457c3b480291ed612f48af8c390866245c7a8800f23a618ac8e8877f23d21db412884350d16067a8e9c7d91a013d468af8f6b097a0d5c8e885c31ea218ac882d0ab166e1f0c3da90c193162f8c8798b34933f2a6c58389cb1489245e67d8f15122e25144cf90c09ed712f48af8029187210cc3b48f6b19f63c5488291d3122e25144cfd1fd119624bc00c86b30f2a019c32b86670d0223ec38e80770dd61f1c737899ea3fb19e44655105a3a643068558cfb1e2a170c49788cb1e2a24c432b86670d0223ec03b91052182254a25ec4bd005247dc315915f239f1db41c84f51a2be19e434291ce897b00a42198f51097a163a7a8c433005234c43158f511e2a232a8fdc3810b1a476a25ec4bd204947be8fb858d23b60d5411491eea3f3)) (q (ReplayFast.packedGroup 6 0x1ed480f86ef23c534f63e187b69a030bc473c82e88da70de43694b79a4022d4a56dcadb15cd1d0e2528f14844319ec33e82890e861ddc316877904420f2467e422180521d041108b79001e430c68082251a7a1f841aa8d4582020e525bcc5dd08b62de46af87e11a0200346a24d5f86ae17642ee90e30b860e5402b8101025204941aa8595045e129413b80151abe0bc40578b0b16a22d145938ad1150638ec3ca859d1bd2355462f4d5f8b86034484e8d5e96f30d341a7822f0206183e2c6841500cd08862ec85dd08b6170c02c82470a02040c048858d082a24cc1108b7922da464c1a6833301a2183c1ab8d5f95062a7c8ca8e3a95b72b5c2ce8ada8e8719f414485990eee18b43bc874311e636743f08d851abe0e5c1e38e7d16a22cf45a28a6715a22a7c3ca8c5f035225fc4558ef09b3b23cc6808d9d1b0a0ef43a0858906aa003c1174d9d9abe43d4680822f1e3a35126afc34f0b121d023a1c0590a5617643ef87c51a021d0c8c98cc51a8b004449942898ee20a2265fc4950d4130de1e2800e8b0f06a467482b3115a288a1c8c283001d0a261c88289197e30dc2c38cdba1de33f265fc38104562d1c24f86a90326016c390810121de476a61bcbcf186e24ca2c3ccbd0942161c8f791f8986f2dac877800c979f128465e4b4784560614354827f0e410a261448b528b6b30dc3db42898ef20a2221ec44f08290a265a3868307221f0c855843d05120e5c3db898b17c6252459e8b4b16a22d1430e86b3198e2f3c34c443da156170c8f8898d131e24ec6698b3d15ca2d2c5a88b45139e342458585d7164d0a265a3868307220a2421e81910b6a2e444998bd18b26163c080849d00b516d62da88f3223110f63bb84dd16d6446408088f300b6163c24e91d912650a2659e8b450c3a0e445a58b510d6628a43e190ab0672195c1188bd1069a0d5c1bc8d591a3a2e8c568897f12f20a2449d8bc70c8632bc8f887b7087a145a5e8c21d19f92f3e2cc8f1e96d7040c5c88247069e165c2da88f3025a12fc2e04b478cae0e445b585c3215647c44c5894917c62d1c3e18b3d16962d445a2861d1ab21acc1ab8fd889bb091c26e4b47968e45225b5c62d16d510f6444843c96d70e4434790ab0052195c3bb8b3d16962d445a291450d662d1c5b590c3034234f40618357197d2de61bc8d3d226d2dae57c8b6b09ba040c080893300b612742c7841511e610ec2278b57164e3d145854b6b80b201549098cfc968f0e5c1dc913287eb18441fa861289bb13741a743918722213467e4b1191e609724b6d0ef1a8923ce2d7913e919315ac7f2484da1de1f02419cf3d0a9d1f063858f968c5700440f98ed087230e445a94603877241a2219c3bb219d0e4621983910b8619ec32b8777241d10ce32b867d0cf642ac1c885c30bae1de43bb89c113f628a459e8af914ce2b945a88b4515062c9c2ce86f719b6157c3da81a3131a262c4c8890912762f8c4968e01020a3d246b58dc1087e1ae45b543918eee0e42213cf5118f90e4633d86570722109c5a98b5708662cf2213c779084e2d4a2c2c189056e068c4194427884e0e44855867b0cfa195c4e089fb14522cf457c8a6715ca2d445a28a83164e187437b855f0b3a180c54f83b90b0a24e449f893d17c62524479892d131e35ac7a487a71d8e1ed450d86b70d72050c462805304ca23e46d886a118de2924762849a8b0b2d1459e8105139210ec0d0854720d61612301c2f7056606a46748cdb127225042e585cd17c622c46b58f4905c21adc35c8d5e8a5701647d8443395f22b945a28b0b21523672213c6570cf60e442138b5321562cf45a290a90dee3daa213c3910cf619f4213858f1e7a1de4855854f0a8e16140648b53167a299c5a88b4515a22a0c54f86f712d9109e1c8867d0cae1de45a985990fea42ac2138433072e2cf45a88b4515a22a0c37b913918bd10ce6c2834f069a04842e08059098a41f413d822f1a7a3902213c599167a299c5a88b45153e2f446744391872219ec33e8657086614ac8f284fd0b260404213805a8a5710cc1c8867b0cfa195c29587791d6a3cf42c983d50bc6153c2a380af1efe15445a982d9215628a459e8af914ce2b945a28a8314920c1401e809f01b6214c426893d178e2324763452b8ad605843a544338cf614ac3bc90ab0cae2d4c4e089fb14522cf457c8ae516a22d145688a83222e2c2c2848555074e0e94219844512fe30b479c8b7916c514ae3bc83910cf63ad479e8b910cfa195c2a78547015e15442b58337019a14ac0d082e9078a07ca295cb3d15f2299c572902b16a62d145248e4b139200f404f8dc688f709441ca43918b5e16cc02d867b0cfa195c1c8847b084f1de42138397222d109e1539031168e396c123834d1ef20884122842705e111ee3bc85af0b66016c33d867d08f6151c79e84850c5a121a23dc5af0b66016c15387ef20624204303856b0772451a1c8cb510cae19ec2cc8391161610cc4bf8b53179e40aa219c47b167a111457243918ef2195c33d85af0b66016c2cc90ab086610ec79e847b12fe26343d38b930a560e5c1c8452b890a42ac21d847b12fe350c3d344858b2e040c110821d002200e223dc93b020a2d4a219c5af0b66016c33e80290cae151c2a786050c0615ac2198bc103e510ce19b8599048e040c2c58f7f05d2068420a80351a7a) (q (ReplayFast.packedGroup 6 0x438c8a88af923fa16745a2822112221e544bd473d81ae2ccc1168771128a1d0439e494581ae1dc482787419e0e33f2116cb330ee22ccc33d8ae5167a035c3a085dd1616111467e871104b217642e18ab90cfa299c5a88797128a08b45a2861d22ae2a7c15d88ad0eee44128abd1170f8d25165a8867b0bba17648718b271616170c55c8ae50fc22b443bb8af923fa16744888be311051d06599877115722ccc33d8ae50cfa299c59e80d716a2455c4a28b0b088a1d048ac8ad10f9a33f28acca9f05762cf44569145073218744548b450e123a3a8abc51316a22be455c8b330cfa299c06b87df0fc22c9c568859d110625fc4558741228b451459e474199fa0f2c3a048ad9a0622b4801473d84421cf43e2504f8e920882116c7090d86413c28086a922ea46a40f39159045944ce2c986170236455a640cc811afe163c27e9132990316cc2d78c80a32b12fc2cb49ed95522e544f68a8e90af1e5c42b519387921f4a8afc589048d45464268d7502021b428a5c6c521dd441657c850911ae2444435892913f62c9c882859d192a344422485f11bd23244099806ca2930f0c67e51478e221f1a8a2cd03153d3a3e1ad879717c622f4793833f0d623a3a88bc3cb19f93f963ce8fe49df31c4477c49458bba251488b5139a2722b7289fc015094925164a284810e2207ca89ccb2d15e247f45815137801e440a640d15700223202899c0110949445e2ee89450e2218aa883c71107961f1a882c55116ae45442ee8c56a1fb2b247938ab0a1ef42946cc50ed879227a40334e479cc6391a827c05700b2413a61cc7090f892b6e2508c3892cf2b9c56d896692cb1eac3d28797235d25162ee87c4926b2c345808ac311062aaa019c945126a00cc4418964a1c3031c01a48d591aa3b1a867c2231e39433613b818303a1364e3cd8d9318ef1e6c63b50bf8f360e7c1ac82b51b8142762a3844f062642064ce8f55119541f61df917ea0d709444b650699bb225f2833c5af09f21842041c0830145415600282bf02de0cfc1a2839d01f140ce1d887bca0133fcc080900784f20d3a7f2c2b510c13f663628fd90f5a16548fb9191071a455a7ecc6c5093e41527e3d03107760ff2699c7991a6537c61898f55133a37c206bc0d716653ec60a78d8e9ea33d440074f6b802e401a7a8c70b22e93d1619481610801092625082489e6f2acc4418aca92cf2a9c4418abe926b259c2ce89349e3f0e5c1aa4f158eea2a0a768c10306aa08a40064ec5870234c424f90309a430e946904ec18e0211243204e7983420ba21a1c3431f8e0d0221ec4a1087939b681890249cb7003473644f591fa13d2724c37f2049390642c87fd01f620c26fcc3731e6d348679c8ec08a632364472440989b614c4204844a99b7058444e4bad86fa1eb25bec36907bd2ad608d807492ef13fc2b386108c5b0ee41a642898196113c01c421995661bdc55a41f989e22ba206bc77101ad075e6fc90de81af035c5a941058b4e169440f40d78ef239043418ae51c922cf40eb8b4b0dde0a2455c8b5121e2195c541897703f22c2c22280d7131a262c615893b17c622f45ff86470c42068410c839705de02bc66d8d6c81af39043418ae5167a075c5a8828915722d2c3778e49020a2a0c4bb81f9161611140e982d9145227ec87886570f6e284c7508ecb072e0ec4568882500ca336c45b889701ae1ac45e7862d05d240cc8338df081af0d8415a86ef1a9a27fc4bf8291113e30ac49d8239175a0b5469080d7061125de1b082b5145227ec4e082f306260c645688a49073e098444f82d1013e38da0fcce49150604141448ab916a2075c0fc898b17c63c043588bcf19fa43bc4ce917283f33924720810505b22cf40eb8b4b0dde0a2455c90f10f6e284c3da839715a2170c4ce8b7d12ee07e46f84b7d89422f3c790859702422292082c1d7051243c432b8e410d061de45728b45167a2d2c3778ab9145227ec8748b7d12fe25e42f1893b178e04144e791f10f6e3a8422183b1100d392659e81d716961bbc1448ab921e2195c54f83ad16ca26344c5893b17c622f469b877904332ae45a88b4b145227048748a8322860d8c3488f0121be215c25c86b1021e082c3548827111e1c8412c82189c83075c1448ab902f61de45414dc78c3e19026decf2509b6256c49d8c7e9b3b37846de81c1229512062a784810a91075e5a98779051243c46ce86c30cf619f4392865716a22b9455c81d716b5336e2aa8e3698a3203448084f683af2a0c55c82b506c2299c59e86910096370444f893b18a2371c58584451c820bcc0eb86e90d5236f466d82e883af2a0c55c82b506c228a44e087b70c8e262c0eb8be3117a0b548a18e891a9a045c25c8a049c831114477889f12120ad41b08a2913f62704168877715f2378c2aa85091c66026c724886a9b8f3a4452481e51c6d31465338a9f05ee31426e0c8bf131a0cfc3db8cdf8416337a06ec14101b936f60c18de090af0d8415a833e826f188442b40dd826e037227bc47508ee12bc27b4db18ba21ef26cec7790cae0a2433e867b16a62d446ce90ff167a2d145338a831572012c5ad8361222e3b1c2eb898b0b2622f407b91209b3b2d4c5a88599167a2d148a18a6715062ae44bc804b21c118a61b08818851318a41444d5fa062415a3ddcd5f20121e4c59f8aa115a61bbc3dd4d5f8f72) (ReplayFast.packedGroup 6 0x31247884b85966a0784240891f19fe3da407f865716622bc45588add16061e5c22285091f362cbc62489bd1ade1f6c3e28717079912067b480ff123e078456b84811b3225166b783cb1709120607f8945090215b40658547089e315c0f9854d0f1a0f2c74b494581fe251454d878b1f2618aa6ccce33166a1a2c4d989ef166228845788ab114be29ec58f8b03214a2b246cc8e630f2e0ad42a98509060225fc4c2886b1c0e30ac40b809b1797366c5e5839b1ce538ce32b8b35137b368c4d989ef166228845788ab115ba29ec58f8b03214a2b246cc85090f2e111415a89bd12fe172448488ef185621ac6428e330a7a187c8c04f6981fe44cc34581e10cae3da4553833b1cf2454459a84799cf6269455889b313de2cc45108af115ba2cdc58190150a1211142aa806108f145460548fdc88f315542cc88f3198608c44bf8979121223bc5e38c851c6611e43db433b966a43fc558909f166e1f0c5978b3115ba0cec5814f6981fe44cc34581e11ed21e1454d513383c2247c82950c994be000c59b4b9b956226945788add152e2cdc58190150a120eb42aa8445152e28844f789b3231e26340308b9aa0fb164c2c78f3d225532264d28b3115e22b7459b8b030a1215542228ccf00c2174464450639cf2164c054907d2265414e5588c9f166d40be13e81d0a02b2cc43778b36a0231fb41fc500395762bec5aa8b2914962b4c54291631b0d08b61168a4a9fdf13343734f69966a27dc59b4f11a3962ac2787d18f166d35663e186eb1691251607f8a9b0f16251241cc8390c810cee30e89cf127224f45f18949131e356419d869a99cf2a6c3c587c90f8a0a043154b9b985624ec5cd853d05be191a644c6ef15621e5c51089ef13662b248b2835b1faa284c8dd8ce70d7a1aec4c6898b0b4e24ec45e881f0c8e322419f4e79893e36362d7858e9aa340543d14c498fba1f241e1913695af1f7462449f79b462b745988af1163e429485389bd160508665988b2f163e42945818d511ed107860f080ff0cf22cb20f0c0ff0cf208646188b3703c203fc33c8b3483c303fc3b681e08e970ad48ea41e181fe1a1410c8ad7154e19e461890f10d0e26cc4f78add14422bc45588a5f160614242aa876f14f60ad41b089f714821d2c564916506020984484889f10d63cd41688de30c3e07823a5c74b1afd27de4fb81e49aff1a143438073195b0cb40b0857d1e151d2e18b86850d0e01cc0b0857d01e603d43a580c50b6602aa640c17f006d2b8656490a71f812a6e54d854895af03fc33c821918621a1c5588b5b123f1dbc07f421981fe19e410c8c810d0e43ea10cc0ff0eda03fc33c8b2d01fe19e410c8c810d0a195c5538add15e242b487f8b371606342486491650a12111449c8ce711ad088600a80cc8433320407f86870cf21a1432b8aa704421db45818b2d04322b7418b90ad088a247c5ff893f11322bc428485551b1a14f248fc445215a32b428485551b1a39e441f4219a1fe08648b4891e8443195c07f86850cf21a1c6408aa70eda08845814aa78ad22fec54dc5471e7a0f02110c397044208645964221877e44da10cc52f215a43fc48f82190442295c5708ad7154e2a342848f0f19d108867888bfe843332b46bf82190dee14242228a6304422a6a7c7c2b51cf53c1e7f78a869aff2b8437b8ae89a13431459b4cad95ea1bdc57e4c8181fe1f643e287110cf244da4a2d1510f891a3e3e68c80867b13f42d78d7e85ff0bdc5414221857638d480140ff81ae195c1108b3301fe2d2c55c8b451bea0bfc3418ae5067a1ddc5a58b4516a21acc59e86eb0c3a446434787c51f1e2fe2347cab90f3a1f8c5688f271302253434c84951d6a0f04783433d96a21acc59e86eb0f3a18745858cad088a24e449d8be31292256c34c869b1a121254593833d0b5a163a19ecb510f3a2be42848d59067a3e6a17fc221169603fc5a28df516a21acc55c879d16662cf406b86570d1e0bfc24083c1092a26e44a689810ef243a21e0c58f2022165a17fcb4b0eee2c2c5338b4516a21acc59e86eb15721e7430e8af920a614248178af916162cf455c8b2716ae16747d587a3128a0aec4bf8a9f12760f041858e790c850b9605c82ff05c940be831902f153d468e0ca825693e70ad46cd88170ecd03fe599877101ae456407f494596162ae43cb8b3d145227ec4e08a8322860ad44bf8981121224ec5388cd31a0e38046428cd70c3e3ac44f98b6c81ff03fc67e894501ad03fe06b80ff22b31c5c67e40ff95a22d4455c80d722b23c842c9858f1bca03dc24f8a9f20de1ac407f5159966608848ac518180fa14241ad87970f4e25fc4848979056a179405088610c42200c3ff885d1046211c07c86bd20de02fa8acc0d70f8a1fe447986cf230233f207fc0ff19f93eae2ce8faaa0df0aec3cb835b1e4e0e648374de5a22e1f3a538cde5161528de5608a71194e28da8abcb890faa45467c787c8a20b0f2c3e74baf87ba0f7c12d8131175d41c618780cea0c71f8c624504f8ad60332783c60517f5339630f84208127024c6728597097e164a739c61f0c421ffc41a8e730a6d03fe8ba80ff00cd26e630e89b8970b418c7db497b893e2e124a2c3c30f9d1d0615183f68e7b1e5c838422d95f62c342f28a848443035c599867b167a2b94116877116a21cf42e185dd0bb233f43bb8b0b164e)))) (q (q (ReplayFast.packedGroup 6 0x284c2cc85a70b4a268c35986bd13163c8441388bd1f6e164c447825901ee0d0a188cd8b0fb6315a0ebc4f700de03fc0eb87ed165a2cc4558831115ba1964190876f1cf62b5c19d847920c64322190cadd166219645588a97057631245cd43118fda15e41888791166e0c841958c9e87d31fb42be832d0f210c463f685790f220cb419580471ade315c1e183e9091e00448a741d789ee01bc5788b2d16622c0c28481d70af22b7432c8311115e2a5a188c57d14822b2455882bb16860bf444e41d7965a2ac456484f70f2e01bc18887db166e40548b287b72376262c2cc88bd03ae39ea192c8ab05763464435833f027226840d68fde86232ac4564835b09ee2cc43cb8b2d00de03fc3c882f3064a0b643b7831b062225d453d8a5f1ade0ad40f28397113e374a192c2f315922ac43cb8a971e220aec5a1832f064a290453d8b8f1156374a457c4f71912251403748ad86b60ad48a846b585760bf463a431186360c4482944f780de1fa427b82f315e21ad418b8fbb06420cb45538cff15622a5c5818a7b14822b7405c836108cd1ad627b806f0fd203fc4568569154e13fc3e686b4915b2ac427b88ad0622398c3cb831b05b22bc44d989ef14422b244ba8b0314f6297c28482b503ca226c43090ad18622cdc8b29150915b2ac4596806f09ee2bc417980ff136627bc5108ac9152e2c0c1cc82bb0a1222744578327065e1f3453d8a5f15ba340c22288ab115a09848568c31166d22be1798b030a122274520855701722e3c45788990a7a11143968adc913b15e42be8add148211146358b8e8f9b1fa427f889d0c2203a441b8491081e453a396c7e909fe1ad630c8611024e01d227bcab100de03fc3f487910e5a1f342be85790092178c3b7860d165a39ec1b082b50f2e154439289b313de2bc462a8a4115ba2cdc52f8509088a197401e81e50d6a0c1461688a11136106c23388f110c202cc27b862116d118361548207041205fc811819d0802094c30647cd8fd21f3489b472d80de1cb407f87e90f2215f44f68e7b056a1dbc73189b313de28847288ac914822cdc1cf915093db35bc61883cb02551cb603780ff0fd21e442be85790bc62bc45968ac918aa2a5c5208add07320bf428480b905761114665455b9d121cb41a0406f80de312474f876f0ab526f640a8a348ab726f4037855b16c22a6c2b88af1163e2ac45648a7b226629024decb1f165a46142ad80ff15e216748b3897f130a2424615881713da1d843b18a7b159226cc4f78b3114422ac458188150aa6290470089bd14be0c045e549bd96622b844de865915b927b657889ed1f1e2ac24f6c59d22ce25fc51e886a905b15b4315455b80de2e843888c31025700340088fa3094a015c25f8ec880df04ac2ad8a4700de20b4719406f966a291c58f8ab100de3e4c829406f85e60c44192832700de27b22adcb2d166a1dbc07f812b163e27dc3fb87911ed204ac58f876f20a603fc2ad4a47864237224fbcb2d166a04ac3b790e701fe156c5598b3702562ac4578859d13ee291c3778999186a3c3a523ccff15022a74523918306c20be404f81ee956703fc2b88ae1153527de0958af10b3a2ac44d290e71c5227dc59886ef133225fc4c08979130626cc4f78a2115ba290490a8a7b1212334c5e3892d09e2196404f87b70a52286c2fb823b083e3ec24fbc56d0a8e427422783bf1f6d156e59b89f715c22bc42ad8ab295c315fc0228f9d1f3e124a559c59d202a2c0c52090a71bde31f2416c2f3167e2d048e191ad1e6e2acc4d28be31c5215c41938cff17ba2a62095cae11c6a20b409590bb06220c9c83e85930ada3dfc2a4406f8b3a3a0c56a8aa300de29aa741c59d1592220c4bf89851156205c7418a331a0628ba8dfc86b04c14546181809f111b22341304e359c6a2c7a72fcad51cbe2a1a71ace350ede20b40958f690a92164c54d80911f5e046c8a84e33a38638ca71ace35166946a628491699c46458e63b898a9c6b1dbc416812b1c6a2cdc4d28aa915d62b0453a82b506b60e7c606898b1bf722f46fd4e358b3a38d2416c76f1b9204ac4168ae096431ba463e482d81fe1fac3c8856d0b26163c83e8f3d0a9e3ebc41683bf03e52b86095876f0b262b848528e1895c339ec70c8b37134a2ac407b8b5b056a0d84661897911760d0468c839722762a5a3c1c2750e4504ae59087eb15c21dbc3c08783153615241e084bf0b8204ac093915195622d6c6be8ce695c32c842cc8ab10fd62b82899c2b51029397e40a8a4c96432c843b78e5f01fe1e4485dcab116b63e4e1978ce69cbf1dbc72f8f698ae2339a739cc131d85397e2cc8e3595622b8659b8ae116692c863b780ff1642372619590e69643381c15490fa95672acc59f8b4116422b2c8d68a431e6e397c73f49ed95f62bf48cb8a5914762b044f68bf51b9138ce5598b3f168242ec7e08aca9c0f366470385c09b3313346cc4e07825a049c2004d99898a1d626c3cb5b1551078632e8a5e81ff03fc3b481e099cf2b245588a7b166e2bc458f8a41073e361a5c2c17b166d26d6756852083c303fc3b58b2d01fe1dac0f0496b92d63bc24cbc1f3001a435a48fc61d090338d45ff41e181fe1db448f81e101fe3da42408b8519ce1a2c2b6854718ae1f744da89971e222cc24cbc9971575339e67380fe970b12047b481e1170a2cd407f868b1662) (q (ReplayFast.packedGroup 6 0x1aa2384c81f10461ff4439852581360b4416a8301031913963ef8c3884d701bc55c8b510f2e2b441ac82b516162be42848a29138221843b38979113623043d288831e7209ac25c851d05a20b54180823f1016208c42f887320aa063220dd1170f9109ae0378af915722d443cb82b51616142446b8911107624f43b388c110c225e443583590016178c59e89fb1452270416287a511063ce435884b904d61c946858ccd21d22ddc405881f1046211c42f888711be42fc20d839d0892137c76e8649027231240b9918c88370ad428488d71222318c272439d86b21e5c3d2888309720ad420d813d073a444a272c2b50a12235c4888767118221844828c951bd2111c09c8421222614941ce83991ba909ae0378ab906b21e5c57c8b0b0a120ad443089790f4a1ac4435800b167a0b141358b53073e37044fc426b96960d643cb8509056a21844bc87a5110612e42cc8f391136317452488d7122220ec49e8767118223342f189fb145227043d7840715ca1114637853d028202bc135865d0836018c26f86490342139411f8e89195633dc1cb91b5153d13965bb880b00a6219443c885f12a2055c09c86bf18da312410a81ae8837175448e892316ee20341cd8e8884d7235c48884450a7a050441d893d177a1204322826b1e5d101e27f857b20e5002e0378af915722cf458580ff16ae2da4599800b07aa13943b88b4b0c3a2d1459986210c3e1d6c59389fb145227045a883610b3a1e9c20d897f13062294484892d020e3dc470087fd10c6236c20384af09e21082272c3d516661dc4599861d168a1b0c59389fb145227045a8841b8b3a0d84310861f0eb60ad428487a711e225fc4bc8983121230ac45d892d1ee2380c70084170ffa200c3ff863510c6236c42e8187080e12bc50084210a7a107c2728139211630c2005c06f167a2da430e8b4516ae2c9c55c89fb145227045858af9058a002c5688b9b15ca38643d7879f0b3a1c2420d8b4a9c0702842cf85229b271bbc6c94b6980de2c9c5858af90a122ae4404806f16d22d4220fc555083d37ee1b5915090431bfc410436586c60d926e4c2c51b9136266c4819c8aeb0acc2ba4def8cb64372418c2b91061315e3928c569a831c4c3ed87c50bb21f1c60186551eee09e435790ef0982128a400c4df1001044e6a081129a431e4c6904dc18f3637022f4c7930bd10d963cb83648c1b1fbc3064dd38f5e480a6e7c9d3224d18fe017863e940300c4500496b85ea25aa4b2c79f12c9372615a8f849b13009c7e44d7f8b9e3c32025c7af009530b62248c2c96c31e6c5b04d599afe0fa22c3c3010b0d342e3ca91de97d30eec5f446a58d4a3f123dfc7eb1f75176e2ed87be96e308ac5b84d038aa63bba001c2c50005121e02c848699db187484440d98ac20362665c5dd2025327615a8f6299130acc7d948318a1a20c263ac7e51fb131be2aa91fc98d71c5c8764c578c6e35622c2c6210b093156080919e98930ad48bb4c318f2e437a610c313210d304e27f8fb897eb071c70149c78672271a5c4c5d9171112a62548c6e97971ebc8784ba184aa3c0a404c2b50b3a1e5c4898cc2900b0ca47c144078a1231a42f785f70b9205521a1c4e90bdd002e22f8b69001504c62e4814d0be1002e0378ab900de0d0c3488b57138227ec59e8af9164e2c2c5418b51216a142415a8df30b3a1e5c4bf897913060cec4848a71117624b42038e010a461884404880500160284447885f11c2108402884af231a17dc09880f897372d5c4e089fb167a2be45938b0b15062b445a990a90a120ad41ac879b073e388c4c6898b132230ac43588bd125a387430f862122423adc09c8e4518411bee37d81ad21a92e3e2e38d3296d301bc6fa470980de2d5c57c8b2701fe2c2c5a88b530a1216743cb87090676105c59986c30c6a1aa477482790f9d0d0e57c8b2721fe2a0c15a8b3d16162d445a28509068637ca037c76900dd2d861cf8a131b9e444a5a1c5491fae153a144c56d0a920a242a34aeb8a021d6256bc2d11fca226a037c76b00dd2ace64e8d96954f054c46a4a818f8a1c4441649ed93da2bf2529ca530cba19645324a5395c6196c52b49f7842a12b24f6cad5150e2d5455e8b2b226629324b1ce9b040d25162788ea491e3330c60985e48b57462425a85aa88cf02e417c85570dde142432c8ccf088a119c24085d11a160dc41b9861f0c42244448c8e41179a3cd440f4575813e0be42ba48af8dee38bc4c58ce2864b1bbc1d687b7131622f45f1898d06c220642d385a5064922b65b28a948f9b15f43e6488586b6221244ec6ef1fa917a61cf835b11a225fc4c683dd1e4e1edc14286b10bd10c9e2be83270f210c966668f01103e21644438324910b284c8dd898b0b3237ea3e6c32f0f211cb61cf88ac8a3f2a247918a3489ef227c477851f05a9107e2228509113e30ac43582d523fa14f430f8621013605046c4441b888a14243cb9167067625fc20f841b121230ac64291fd0a7a05048c04479910a258a1a1c61d12250cee67691668643465c5478ac114760bf45778aeb15822a3c51d8e7f17ea1ad2037c06f1669075e3f481d686231fa42bc81d78f221f34396406f80de03fc27b81d70ad20c4419087ed07d21dbc3c883170656294a190c06f03ae0c4427b8ab10f2e26cc5968b3114422bc4564835b166e40548b291bb1faa) (ReplayFast.packedGroup 6 0x15442fe8579009221b44b4829d1fd60ffa436c2b50a12325422290b31b262ba2432c79706c20ad4162817b1c162f9c8a046798f2e0b1419e8d23056a031431c850910da226463788650cf21a1456e48659076142490c886d11321dac89c483b8af213fc76b80f3808e1172062c7ed07d20584196857d09ca1a1c0398f0b01ea03cc06281f301560a841df8ee68c1b1a1c218c32b0c1a3b5a19ec2b50bc6156c19e8a19161e26ac4f38ac3161a1e6c7e0839f06b216942d38e23131a262c44f886b17c622f4286850b0a323a2419f82d5104605bc401433d8a120ad4162833d0f2e21b443088d7113225e44c58c6f1c8e4014358883b108e10c428348478fd21a1427f8c4090772afc7118ae88d1f2b2462e8a4080770a7c01d455b856a2b0450a89a715fa2bec1ac879b1f820e7c7e18e230972262c5f188bd0ab50176005805d0d1e177a39dc76b19cd1a3e34787dd0c760f0c3e387170ed642b2347cd230b86050431c8e9f1c620cee3b0875b058a154c2ce916706763a944bf80210c7b24246158a010a6d01e63ab80790ea118ee0068011001e1dac46546398ed62c0a27bc3c31f211396196857f1b41134e1e184758fb2451a218d163159d107e28c82d088370034008800f12410d7e36190ee867b2b4c58691a916a9017674f805d02831dac558405d9a461dac51e8809163d00ee3438750801701bc07f8b3d001605041af805d16962ae4599861d0ee22d441b08b450c42187c3ad83d5056a2c2c57c850913f628a44e082c509a62d4c89286ef00060c9454f833d01a600ec3588f0112fe25e444f8bc71d963a843db83b11d0e20bc3ff88b501360c24168403b86c2106c0698509145227041928a9f06261bbc15a89fb08622b942aa865900c200ec4bf8dc10f4a37e466686bb1b1d00ee2aa844511de24ec20f8647030e068431a8205082e00ec23a44319e420584189857b008a35f4623808f03e63ff48ba441b8a1216642d988f30f4e2294151819512fe18d44028909082e2e34572433d858a449455c8b0b149223c42cc85931ef22dcc67e405d966618745a284e516a61b0c3f78ab90ee22d441b0875b056a2be44fd8a2913822c2c162805d1136227c5e3897f1b823b2c8a18df9072e0eb40258e870b4a2a7c5338b7706260aa411883f90dba0ffc092805a80bb2ccc30e8b4509ca2d4c36187ef15721dc45a883610c42187c3ad82b516162be428489fb14522704162805d073a29240b08cdb15ca0cf422285551e6a30b420d8f210c2e164c21884e301ee18d40c3863b05aa450c04d87ff1d0e30c46e088bd083e13dc4c5863916c918ee15a897f12f222ec68c841e8837166447985231c0208c45b6405d920a242445d897f00b90d7e0378b330ee201bc0a0800b15720ad45858af90a122cf45a8879706c221843b3886b12f2226c460835f0836134c5a987a50d620172292c2a3032a2012269c7e322921f2220dc2c521d10d7e0378af915720ad458585090f2e1d9c4608861113625e44358b3300162cf41af86c309ca01745a9439d813e1d347ba82d480bb263455c83610f2e0ad44fd8a2913820b143d291431bf23b2c6e085a51b1e3a1c1d8823f046e216c02e435f80de2be455c82b5161614243cb886b131a21844bc8b3d13f628a44e08b4506be0e745a9440784a218d21cec3610f2e1e946fc8ec71d961ae435b8d8e86bf002c0a087ef00de2be455c82b5161614243cb8861113625e41b0841b153e3d845248cd50fde101c347426b929a20ea0a0cdf700de2cf4135861d168a2ccc310861f15722d443cb8ad100162c2c57c850901fe05042a88555234a2b941ce8b4b0a4a134c08380a10b4e3ce4452897f1212227c2938f7506bd149659982b504621af4146836311e625fc4c0889f19a636ac53380450a4a138c309849302ba1756216805a8a4b1cec31c873689a72d2c5a88359056a27ec51489c109a62d4c3778fd514261aec4c6889f0e11134e5a28b510f2e0d6415a89fb1382134c2d28c5f12fe25e444f88ab117614942ea8c89153e45646f2452590e6149440145d590ba222c09c918c89a72d145a8879706b20ad44fd8a2913821c24405881f1136227c42f88870ffa2d9c45d897f231a01ec44181390b3232247908a9f126647146f2439d80de2cf4135861d168a2ccc310861f16a22ae4568835900160ad457c89fb1452270436184e5108e2d4c85f889f073a16942d38708873b0e7c8dd8cdf1b9105060378b3d0c3a2d14310861f15721e5c00585e316162be428489fb145227044328b4b028202842d38c611e710506310861f0c3a1e5c284839d0d7a0a341b1897f130225e46158cd3117618ec29e8537073622740a0439b89be134c39b41418282175448e892310b6203409c839b222518ee31d863d1e610e763cb8359056a21e42d28709073a226c1cf8c3290f31e5c1ac82b50a12317c4bf8979121230ac45d8e0110062174445918d027203e409e853a873b1e5c1ac82b50a121c24405881f1136227c42f88870ffa22ec487897f231a04e47228edd073921960378b3315721e5c0058b0b15f2142459e89fb1452270436184e516a630b485f8909113e211c43280a10b4e148a432c359056a1c242d291bb1c023f0438185d10839211e361806f1572002c2728b53073e1e5c15a823111e63dac4428e790b261ba402d8f5118aa))) (q (ReplayFast.packedGroup 6 0x3bc2a28971099610e2269c4d311951eae2b88daf078a443a38ec137179e1c741158b470d52067c83587208e3b15b4465910f078a3b4231cc0c9063a36bc61b8e708b3f300c17644d3818e11642a5437587fe0fe40928164826f04dc31c41ef83de1e9a17bcead18d104de3b7859f06ea1dac09b84d3226d04de3b58b2d0b3e0dd43b4876b05ee2bc409b8b1e85ef1dac578876b163e189c2cf83b9062e0bac05782f70ed6154c5978b370b8e28f217bc76b15e21dac58f859f06ea1dac3b4871d165a04de73d8b350b3a154c3f589b313de2a5c59b813705661e4c2e382a90d0e34fc5908f46826f16742a98509136627bc5108a7b152e2cdc52f82b30f26171c17b8c2d1a7e243463e8d0f14821c0c41784e522723f9c48c88b1026d1c762cf862707720c5c1758e6d00ae016483f909486eb1dbc3b5859f0c4e0dd446287dd077a1f1c74d871d14d6096413d876915e22c7c84f87dd077a1f242e190ad07aa25d473d8e9f069a0d5c2ce85530a121eac4bf8983121230ac4968e030bca39746f485370be204cc224806c92eb29f459c8b3f15321e541598faa918b1dac1ba8769213e2c7c5788e11215616743d18979178e2b3c59b43758ed6189c4ba859f0ed21dac3138af11c222cdc58f83d50672231416c83b9062e304473680af094e0dd2462cb2d152e2cc42e387930b3a1bbc63e89b313de29ec1598d3e86eb16742a987930b8e38744888c2b179a2f8c494898d1a222fac7a487a7233a17c463e8c0d06ea3acc13688c495c72e548574acf8b8e47c2535c3171ecd28f679f8d328b3f1dbc2cf4a25965a2b2452f8b35165e196c14787950dd63472511cb31165a2c7c59a8f8915b924de49b8b4094332cb45988b3714be196c8634a019402003a50ac509185128063858229212525ee4bd805a93fb1b9c7f78b9e93f309dc10046e380ae0154371493795aa2d545a78b49154629ac88a8c570cb637bc49b8c8e93cf196470649b7856e34524d5cddd03e633d450649a7848e08ba44ec4471b8d20fe84780f0907704041aa463f85660bd431f889c8b3f1dac41d414f89de16842f78cb31dbd00c62cf814f0be100be018802d005e20fa41dc83b14f525d689b86d192ea040c368468187921a024bac717045231ac491c4a10d5d20ee70c883b12462c7c59b879315e216745968ac9214e405465b8a069247189c4ba879512462cba4bacaf10c4e2c0c5648b1f214a14242a98c5f12fe24246158ec3134e2a5c4ba83c705d63d9c05781f304fe37a42e18e8a934f0acc43590ad1247248c89b49338a563fba491c3c90e2e3e5a044c79305660e8c17a889d1aca0b8c3db8bf3011227f2460c7b90f6a0e5c37489e8913b1e4c15983a305ea46fa432c7931cee426a41dc83b0bbe1da441d8e7b0c4e2cdc89b88791c322cb456490a7214a2cbc4328d32910b0acc54b4879909a1b246ba825d1b0a4022436c167024a4022432cc35140d20ee31391d3226d1a0687a91028cff1e5c3cd8b548cf3002c814463d8fc233f48a491468c4f002c815455b8412081413881d0867b242429141d99922325c35a400b858a002c2e1805d15f22c2c4e08a29167a2ae428482b5067a176467e8b5301ae1e6c2ad81d90c3a2ccc5a2877116a20d843068b4b0dde0c940bd87b5153e0a745b98313131a262c0dd80af0402227c6158be30a76061c8a1851d05a918363f782a10d861c2c3a841d98bb22d4c3cd80d7056a2c2c59e8a71129625fc6fa85d916a633f428485c316a207646c98b4a83b30d842848c77122231bc57282b50f36218444d898b127209644fd8a2913821fbc15084ff1a3e1d64374870b0d621ef45a287a90d360eb41d885a50b4e083c10a88271046363c43e884908923b046ea864905aa07640d7455b80ba002c19e85d915722be45858509167a170c2ad861f0c422ccc3b88b5315a20e7c1ac82b513f628a44e08b511f863f0471184b90b4e26344c5889f17c622f474487088ab72d4c8b48ad0867b01745858af900162d5c19e8b33164e142455c89c10b860b143b88b510b3a450c752863d12fd0cee5938ab906762d4219ec05d164e2be4585850915722024816833c87d70c64830433d80ba2cca062d14b0fa50176005805d067a05042ec85c30ab6189c3b487631a46141c1f580c50ed61d843ad8b031662447456e40c5858a03143b58049058a2cd45818add14820d84637891117fa07943068a5e87d71fb4162857907d605ec2f4c32b1a49156e3b487630eb617642f185c30ab617a44db8a251efa2d045658b3f04b246b47e08fc30f7216942d3898b17c622f47448857104e223c4d045e98b86178c2ec855b0eb617a4283876b22ca2c0c56e87b9177631ba2f4c5c30bc617642ad85e90a0e2b3c4c6898b113e2f8c45e876b0c42187c3b1875b058a2cd48b28ac9144227bc4d9899906c237e474485a50e1117a62bc861d0fd21a143c886790ed60bcc3b18b35159228844f789b30e5a17a44ba88ab0c7f18fc5114679a0a22cdc5a486c3108d0cf619e86278ed62cb219ec1410ed20cf22fec5790c4d0cf6005805d067a38621f5c0c50d0a20ea19ec797058a17642e1833d1a461fb433c85fd10ca19fc1f58b030d02447a1f5c50910da15541f58d9315c519fe69d867f170921963cb88650d021a2c581921910d917f63cb87ed0b860fa4432832b0f22) (q (ReplayFast.packedGroup 6 0x130e25080110e16376a20fc23d010a04dc3b48e7b0ede1dac31c8b350f7642ac58f8b371ca2107c2b884c28f7726bc2e18b3705632cd415889eb13e118e63b5823d026e18e459b8ac90ed61da459a8e7b1ca22c7c2ce89671481161e1e287c085571d643a782750555130e11e8e2d12be0e8c2618a7d149e29cc7838a7f035219746718c9b1391130e2ce8967148628e45178a450cba161a247c59d12cd0ac63c98ac7152a29747998a78847b021409b82b10ede08f457e8b2b0ed220545aa8aa310da1eea11ec76b026e0214158876f047a1da440a90ab1022170c436848f09863862436c56d0ede0cbc0228997053e21b47f68d0501ea09dc0639099015520462b681630a8e1524197844f018e07cc4e8829f036a3fb2261c81115e62b0454791cf0746130a11ec137010a1a1c158856d0ede1dac3b48e7b102a27f424788790b8627c459a823d1ef61f04426839710c921e643c907893fb15b43b7832f008a265c3e0829f18063fb240ac31b102a2d240f947ab93a20334697423d8f26257c617898b132208f45f1892d0f55257e2ce8a6d12ce28ca158c5070ede0ac23d5c59d1e9217bc2f886b109c6054c81e890285631eac3b580850ed204dc4fe90ab056215c473d8af1083f42b470c8a9715920acc1b583a305ea2f745f18bfd11ae107c3d3408992f22f1c4bf88ab136627bc5108089152d0ac6247895f15e62b2c54c8a4314fa0ac459f495f891e28745608af514762a3c57d8a7512be0dac5534a1d891e204459a47f78fee2b224fec769026e39ec4d785c313fa27c65608a8f15f627c450b49fd9c3227ac5638a95143e27c61d1884d10cb1ac443249eb8b3a2b243c98a0712f22f1c61787b9141a0e5c3e049af90f218aa408c8111591156e0ce855a92cf39cc5034811952e29041588a7a8f571dac57881370ed21dbc3d5876b10222c7a40ac31b17b2300c175481195922cd42ce8a410fee25fc4848ec314f51fde5038a7a8f570c6c46287aa8f772db4543473ba39e478c3dc423d93162f8c4c68909047a0e8c261856114623d0452544c394762bec53a836b102112262a385491e7a1222247caef135e27ac50e8ac716522a5451f8a7907460acc6fd42b18566205211ecaa1151e28cc7618a6c81b3124424784c30561021604280d90ed643ea042c0d9010a1dbc39d8d3b0ed21fda042c76b166e1da409b80d900de170c4fe80850ed62bc458f87bb13162f8c4b3855f047902163fb8571065e1dac3b78791163e288c32b8691010a2cda11ecb2d202a2cc411e8a4092bf2b0451d82fd151d08f65648add231e054c278895e810b2b245968b3119fe2ac44f8898d1316264c44f88ab127622f440b8a7b073e1e6c377835916c20cfc54b8c6d191232ac69b82f502a2021411e8bae93fb03644fe8a618ede1dac82949fd8ed21fdc09b80d900de0c6c3b58b69226e288c0dd82ed01920124174827904e60a0487786af03fe094c2c689fc8497377412540ef96b62a9206cc13701de1da406c856d14a71dac5114a3d94a62cec530865f15bd28668558b05225e167453540d981de03643b58a3d14312e162cb8fb50b2528f607787690ed6288c5788b1f01b21fdc09b8d3b0ede39ec0b185c3147a2d545518b6d8566397a51ed09f147a2cd20b1c54901262db206cc0ef0ed21fdc38d81370ede1dac5788a2316d218e40b185c303ee036459b4163851230dc007822503820d340b1828296d30c6c69a4a2394462bc206ccb2d15922c7c5988a7b165e297c5208d330cb62634858885103423b3406c4163849a058a5a4c3c51f312c868988c7e95d30bd417d8a4e954f0e8c5534a6b9946472456f471d835242ba244cf7f0b2d03be3b7876b01de2bc20fbc3c5226d03be077876b1d3e1e7c58f8137091215b457481f711961c7459b8a6b0b8628f400786b1170929ae2a481f3137e24cc2c786a50b2526fe5a3896d12eb09440cf471d973e1c72244c0ef0ed63a7c3cf8b1f026e25d45a4848911961e244df800f170a1ac44998a6b186e45ca4dfc137159e2d1c4df819f0a5641f2567c9330b26163c352862a937f08ac6ce86a905d20a043904489826e1dac74f8975169203bc3cf8b1f0b3a3b4473d878908b22da459b8acf0b8626fc3dd836b09112b3e09b907d159e153a4bac76b01de3a7c3cf8b1f026e07dc59089750d6224cc5358b9fa2da2e6e129819e972b151c79e858e83ef1dac5a48e9e81df3a7c3cf87f70ed604dc077856d1a7634d418d8b4915d227441158b6d001e06d48c38185170a1b9c26384cb03ed2e1687791fa96db03342a44ae99da2040c574800c959f3614499896d03e526fe3cf879319761eea077ce9f0ed61e7c58f813701de01245a48b6d137e1e243c28b85159e08ac0098b470d5232043908b8d84ea081a5c2d081036e0f1412549bf802604dc5c28459137d2e1618d8c3721012db64658b211da21e243c28b690ab6009c8118f1c96d3032c1e28ddd05d92d263cf84a1179e24cc2ca8011020208a4357828116830d3459cc25507292c864658ed1020611642a581f315d308a48778f1d09a709544fe40ef9d3e1e7c3b58b1f026e15c419780ef09a623144ba8acf8d6224cc535d07d0b862cdc51ec79f1e9225e45e387ba92eb08ac1c086a91e7a1c8414091fb0a8d23160648c3e81df12845e789331e421654008809110da) (ReplayFast.packedGroup 6 0x2c3c5518a871396293214cc6c3109908f65c88225043a2f4403341fd9ef63e344b48a1720a228344818f23141107e63598986839f0a647e341cd8fda0fa419681610afa3c2c34681fd07fd06ee195917a831f012454b8b3715e21c6c8558339005e195c0dd903100b62fa415180110412063c46541bb80b2156c89b83bb044a12f2017cb2d160648645208509215a06ec0178add1366288459882b308cd06ee86d8a73146229dc49f844513a903662d790310e4203620c2c7930b69036647990cf1a62036209bc2b31ec103c65c8858f04ba03640078b7112da09445a340ef89423c844798ba122b503664658f210b5e10e422d897080f33acc1ef4077a13e28945984033826e00cc2ee806f00ee1f64540906d0f9101de2ee85db0f021f241e4882c806704dc019807700de1dbc3b580790ada036476b90e681b31dac3b787690b86291c578913701b22cdc58f8bcb2316262c5f18e190b3a266455840d98ada0ac41df82eb05d215140dd8271008e03643bf837480f31dac3b7813700ee00cc07790e70fd60cac76b82a90d0e15c403c804912c503be3b58e7b0ed204dc03b806f0b8600cc5238af1226e2c7c51180f101de157c56e40f1877e2674174917304ee09fc49140ef963e2bc459a89a50b3a03bc6618ab081df25e44c18bc7125a462c2f781f9169d02b604f82d4810b09fc3574077806604dc042823d0ed203bc03b856d01e2170c3b7876b030a1fac2728685008e02b43d5800f044a0eec150834d20620de42a68d56815b0054081800d1f161eec2a280ac830b2c7c8558af1213e38642ce8b37184633c2078c13700ee15b43b480ef215608f4042803302c6151c2a484e50ed610ec227809303e642b484f88cb077608941a6835706ee0de40cf90c30342386459b87a50f8625fc49d8649165901de0778769047a0214019813700e606142e181cf0fd61dbc3b58b35087a073403b801500220eec15083cf050601e43c2878717d20ffc818837b0692059424e80ab01e216542a29096879f1ba413d83cf069901de22c842500ed10f60e7800f07760a84112834d06f2067c86189e1034201e432b90b1166d10963f58103001a1eec1dd82a106f60d5413d80790f0a1e1c2a583ff018e05921e7c3572156487c59b40779262248403b892f11f6254c32e871c839f42ac51e912d23e226344c789911276334c4969123225e428450c8af315c62bd20c2c769047a0214019813720fa14ac3b7876b033e0f3c00984250776073c0c2834b0b2e2d0c79e80cd0ae2151a212c3cf002e021409b84dd08b244aa1e7c13700660224077876b047a02143b48b3500660f3c3f5813720fa2dac26e8381020244ac2e0843b00220a846cc86570f0e2fa41ab8b2d215a42ac59b91e1152e25fc49d864518fe06a453143cf8ed203bc5294381807200d42a740ef806604dc077856d084a130c1c083cf13a1109609b80ef0ada08f4019842507021dbc3b59137077608a47cb8e6d1d36016424f819f0d5a430c265843d221110962b68547089e10943b7876b226e0eec4df8f970da615360cf89e0884b0e042a640ef80661dac07784c30702232c1e7c00f07761f021c0ced107760032077c7690ed600cc57883810ed203ba11ec76f026e00cc3b4832b010a1dac11e84250ada1a2c6d0871b226e0eec14e83cf0fee08948fa47f78f56040c1238355033a27e21e7c045100a081c013817f079d10961958a231dae0aa434385710092081c1048c031bba09dc0da83cfa0460d3211ec23d0ed600cc3b48d270703170c58f9137084a0eec7cb83cf23f508f63b5813700661da419580850fee41f411e83808fef1dac09b80330ed20cac042856d0d1636842a48ae11efe1374390c3bb226d08f609b80330ed20cac042907d047a03be3b58033026e03bc567822b1d8a1aa41dd8720815b02541bd80ac8c730be46534425963e44dc1dd82291da2232c2508b6f0d5e0f3e35886e9166a167465c8b368703288c11ec7eb05521a1c70340ef826e0214019907d12662f3c4658ed101130eec315408580660ee43b48137062e30444ce82e91b5e1dac0428545236e3a6c8b9827104ee3e5c1a6835520621634694841507fe10943f58a22810b021401983b90ed21dac18b81371b5e03bc174808909ba34a451187eb07fe0a846ee40ef85123a5c00740899cda016424f825d099a0e046f0408580660c5c1dc82e916923772019c08900de170c3b7876901de1dac73d8085006608f487b8e18847b43e44bc8bc7047900ce70c89a50066262c11ec9b1166d00ce4d28be3117a426c8dc86b1235e3d4456d89c710ae00cc1058b870d5103be3b4876f1cf604dc04483cf21ca0ac44f680ef047a4362158c0c9063a0ac21e7c7690ed61dbc73d8137011201bc2e1831b079e06ec174863905da03244f69003102243da31cc397079e107c4f6900310ca43ba1e7c3cf236d167e14f81bb040d107e06482b18b3e36ba11ecd8716b6123c51a4089810a08f43b48e7b0ede1dac31c80890b862cdc15890ab166a2c7c39d8e51186a1fda158c5c30561022631c87690ed61dbc73d8137083e15b411e808510f2151c0b18b35163e10ec0698b371ca21fdc4bf893b01122b2c5458a55159a06a45fb4089a15a14bc044481192fe25e44848bc71f4e34cc57a8b23148a3b0c56647f78b3a1fda3ddd00706a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbc76c8b368067194c74d864c805f19d422b8ba508ae00dc3294027804e1dac01985d900de1a046b74027806639ec013805d0bae01ba013c76b0ede1da4019802f0bae15a46c5854900761fb403a87bf20ce07cc1dd802680eb175c5ca8f3d0b5e23cc818848501120d3201dc033005e175c2b4876b007601d434281d680eb00bc01985690bae00ec2a481f300ea362c227876b0ede1da403b83972122376413980d902c61fdc345832f1eb503664168b11229a25f402a8b390d4901de2eb854903e62dac07783810e3608941a6839106ae06d403b40758ede1da41448815186e45b44b78645069900ee01780330bae362c2b485490ed61dbc3b48b951e7a16642d785b311e6121401d848900ea1b4c355843880eb0d9c83480ee807700cc01785d71b163cf42b48b9511e612142d98599087615243b587691c5201d401d87e90d56186485590ad09c618ac40a83c503c20d341ab80d903c21e9c4bf893b215a2cb4684864081b32b9c59f8b5515f644345348a4b007a158c41c403b806600bc3b581f70ed2175c6c58f3d0ad22e5447984850ed61dbc1a680ef06ae205403b402f8ed639ec019803b0fda070401785c301b215e45788a97226e1f64079878717d20d5c81885af0c3605843ab40d98ed61c843b5876f1cf61da406c8431226e1f040c740d98fda2bc454b9137039a2c0c52089cb06ae0d340dd8229031d00be01d80330fda1dac3b78769005e15e43df90670e42009e81884dd01b20d3408086df004d00be01d81c10ed61dbc3b4803301e200bc6ac818f16221b24426841a831f2bc40f090ab166e43142da40d9905a39b2017c3390ed600ec0e0876f0ed203c459a81e100e600cc5788a97195a2cdc3c980d9005d03c601d81c10ed61dbc73d87690066349c2188a970566063c1cb80d9215642b459b8b030a1221ac37340d981b203c20c7c03300761da43b5876f08622cd419581c10fda13745b58101039a063c818805b054640420c7c82d031d070601987ed07720c5c60882e9236e09dc138835507fe05847bc403b8ed61dbc3b480330b561fa40e08311007615e434284ff0f2211741a481fb066203a42fe915f11e507ee34283490f5607ea01dc3110382170c2d5876b0ed200ec89b81e1166a2cdc3c9854d0f8221341cb86b11aea156c1ab900880770c4401981c10b8616ac3f4876b0ede1da42f186870da601240fe829f045a0dd41a490911bb213f4101803b04a61b921bac29f0d0e1dac3b7876906ee0f3c425803a845b1f044268229072e1ac46ba822d06ea15b47f94311806616ac3f483110af21a1427f879120761172188c1c1102a170c2d5876b226e161c3b58e5103c242b45818add165a342488541c18b561dac0198781062207041e8843983c2431c59b43d1838200cc3b585ab06221e043b786d30092386422d839706ea0f442cc843887a31b4c34387e90b262ad41e890910c2a0a7c7ed445b8da61a1c3f4876b0ede1da426e810103fa0f3e14f83770ea2355c1e786e4838300cc3b585ab0622070221cc77b1a12119a188c685062107063b4876b006644dc1e28b6b09ba16ac3f4845b10221f3455a8f790f12186430a82f109fa162c0e08439082a00da408c8150ed61e0489b83c5063a3a5c73882e9015e06843b58add1ca207848568b03165a14242aa8eb88f9b13747bc82ea8f0316ac3b5803316221b2442691368da71fa434387cc8d1b1ba423345ab8ed61dbc3b4868d0b8616ac8558b35166e47c44c58be316f516ae3b58769226e1dbc40882290da61e042d546d3869a0d54080858d167232f2346c7690ed62bc473d868d0da62a5c1598b37152e42b48558b030a1221ac8f686e7931a34f2369c68d0ed21dac3b786e7072e1b4c59b46e780661a3426e913b0ed644dc3b4876b107623cc10e86e6907708f4373c34d06ae01da346c76b0ede1da4019868d105a03bc1e885ab8b560a04373825512fa1a9635287ba81df20b426e8b6b020240940778b3908f62d1c465482d80b216bc12e468d8ed607dc01987690ed61dbc26e913b226e08a47cb834d1d361a32408c3c51f2e08a474d8c1f05e23d0c17446aba0fe35d435547f78da624da1c8c391069a0d541268d4486cf42ac54b8b35166e47b41b340f38fda15e42f483e901e51f6627c86012062073c804805a804f009c02d9205226d1d5e58189cb148107ee3428d3b03f607f43ab875904f61f0e4258b40869337641a483d08f571a1469d81fb03fa1c2c3ab4781893e37647d483d08e77187434d471d8cb6323a2d5d0ef07a10dd657e8b0f15aa2a8c5438a4d06d615d21b3cd3d13162f8c5c98cf1227a317c8ae422d961a2bec4e28b55145a2b4c5508a8514960dd4603855706d20d9c4548bcd0b5608b2371c65b1cdd1b4e84f87c3166a1e4c3db898b17c61dec6a6437595a60e8c1ba46ad8dc62ce2346cb6b01de019c861864592de176e41d847a8837285c481896908363df45048a0d1cb602e42ab809f05f200f415981a9114d07860f08adc8b6b42b456e8b030a122c0c5968a7b152e0acc24044318fd21a1c21887cd009107860f08b2c8adb0d5c2adc7930f7230d46a6454da1961cea25ec2f11ef20d52233c7931e9510f6126834c884b23cc5e843cf967247421bbc27b1d360d541a68203020211ea1bacb0d15f62a142ba8a4a869309cc3ab42b195fa) (ReplayFast.packedGroup 6 0x170c1ab8e7b0ed645bc1588d2d166a43cc4bc8d69165d02a601380a90cda0c4401380a90cda08643838dd106620d9c2db4219804e01d4054866d0ede1da4198821901b20034112c1fd183d08663368331002a00441bb870f03fa09343f4876b0f861d42054c769004e01d43b782190ed602a433a85c3001e47ac112838312ea0d3461b822c81530cc400791eb044a0e0c2ed80a88433009c129866700ea08641c8d137070728ac38a82290d5e163426987ba843301d401382530cce1dbc2e1911b0432192c1168787078a0ba2116cb35215608b45bd421984a6009c33386df005201d49048219183e183c1aa4219862e08621bbc5df20be00ca129c25300ea009c1bb85df00660cc4768905e8703177c825803286ef094c03a8027031e0ddc2ef81fd0662307c82f4377a236009a1bac9a706a9094e013803306620cbc1b3876b04a50d9e38a82290d5e307c2508038865f004400680d884a7009c03a83310bae446c0fe8c1f04a614d47a1916e84a742ac03a85c3045a2cd46a190f2849b09d4138864e845b25e45e38dd3166d07f613b827b0c9d07365878a871546301c526406f80de2bda0e0c97f113e01de57881c10d1d01d601380770cda0c4403a802700ee19b40e6808901b210940fe80110cda0874198834c83fb009c03b866d00ea0734044822d01b210943f4824d17421d443878010839b1c1c58880f184461b2435440a982fe06043278317069901de07880750ed201dc85580270ede39ec3b5909f001e47ac1128187039a19d4339877f0f0e067c02c825104a602a41a68be91fba0e5c2cc8b350f4625fc4bc889f178e07f456a8f6d154507f601b87b6839b003c0e1822523d61dac3b78769031e0cc401d8275069a073412887ed07d2067c19582070f22120c02441cd802e0d2c252858f0b6607f2078c0750ed201dc01380f10cce1b7c33a876f0112066c8f3832f039a1094902911a865f417c6c541cd81e20734013876f0ce619d4039807700ea1dfc3c28787203a094c1978091107e2ad2197c7bb2235073601386730ed21dbc1ab80770cce19d43c381cd04a7094c12bc2e90a6a3772129c31720b903c603b80750ed2009c0c7876f0112417c01c822d08a216bc47980110662094c3b586df01e21fb490290311cc2066a078c0750ed223cc10e85b3069a009c32786e90ede0d5c23d825701e20bc4174831d1ff5095e13a837704020cbc0244253843a1dbc13881c7037a1dac36f819b04ae48141ab81cd806e03c6627909f21563864078901f0ee6347203bc075004e01dc588800f23d6094c51540f194f62b2459b8a9714be1e4c0784077804e073433380750ed220b458880771722433c0068ba1145501de03b8989094225f20e6c0750ed2009c4168b1106622dac0e680d90d9e1284008871512f9022608180891721075e0eb8afa8697015c6c141d79652154c58640f19b7e1eda03ac07501e2009c33683308113465466240758ed2009c1b386670cea01d40448017004e1dbc8f5819f00b214ac6414089804e0d9c333867500ea009c3b7800f23d62e6c515407581e2009c03a83bb0662022488d40758ed2009c1b3866701122cdc078831700ea040c601865520be075a03ac0270ede03c41b38089062e1da42cb8593097e14ac6c284a51b66104c10c80748113009c33986670ed203c41ba810306960224790893316dd0dd601386730cce1da407885970b26128449990ef001a02261c0808886cf03c401383318066300c5c0864e862f0a0438f421984fa1952078c0f1004e19b410c831198b6003a10cc76916d6009c33680d9045a086420980110b2e1c3c080864f0b8209c426684c50ea508b62c78033082600e210cc0270cda00ca0ddcd8506a103c601380f10ed206ec3b783d50ed60864855909f045a05ac73d84dd01ee446c8f58259044a070c0c3834d06ae0de40cf8d891a4e0cac62c8bb30cea0a743748207166e012459a80d30ae247842a4897f130225e44c18985015e227c4a68bc7125a20c45978311092a163c2cc8b1f13de2cc454b81c115ba157c6b284f119460b542fb85cb07050c4634c8b1f136627bc5108a9715ba4294311855f1aca286c5af422d804e1da40dd8b6b0ed608b410ccb6b004e0c44499858f1e421a8c4f48380837706ec3b4876b03c107de19581bd053a08020ddc1f7004e03c43b48b6b043224cc0e68a2b0ce606ea10cc7690cce07343668e6c81e3009c078876916d61dac7ce821912660c4418b876f1b0a3e8488d43178a56479c82f8415097e17049058eec86232dac51582898022003c1c042199722164c3b787690202086488d823d069a11ec8f5822da0be151c3c2818e8433164c080858f17223c8424f8381204a07f623d91ea83f70a3c4b541c1910a29ea078c76b004e1da43b78b6b038219cc07889331b0a07341a6911b031e089477a40f1804e070433984dd02021da43b78b6b01e2446c0c7823d08a200e41a6847b1f7d07063b4876b03ee24cc0e081e083ef1da43b580f103c32cdc0ebc219166907365b58a2b0022003c06cc03901b107065b5876b004e28ac0ddc0110111063e329864d04fe1c7a0b1c6751a9103c65b5876b004e3c84044867301b200e4077c9e90e2a003a06cd05b13bd022622b89df00ef1c5489b40758e3e33aa037c6ed15e9017670d8b2a8077193c0e185b6806f)) (q (ReplayFast.packedGroup 6 0x17742e18e6515f2464c5a28b2716162cf45728b51216a31bc2ce8d551c8501d673285dd16ae053c38885c31666199462d84190662193c3e981c701a21de4129807521fe2ae467f8af916162b44541833b02350346599877901a1048e0918aa881a317740a78b330cca00cc388864f038e399419887d3087610645ab85c306660d2c06890ff1572048c5858a83067614241bb412386422bea08dc50904962a7a03ac0151cca0f2408187d300ea1eea068c0730bba39942c08f0b02ce046c0918057024e40fc2ca913f01a1053e0a7876b16622cbc0fd8e65029e006401385dd0ede078a1c0c8ab18560e0417041e383c62c0c2a98b1e86b32abc2a98aaa83c71c642e181e30ce62ac41c28fd106b1106e284853886b32b2454b83990c9e29ec3b981a106b225aa125c39915d232543b3843b116230ec32841e3870a106c3e8824b03c62c0a20dcadd15622c7c53d8b3509e2429475241e395ba2b2467f8ab108361e7453d8b1f14be1dcc54b835914a213c41cc89e312e6300446986950d2e334c0f1441b8a122ac43ce8a7b14be2a5c1cc89f283f739940a78019004e2aa43b78ac10e3229d41ac8af10cce193c0d081c7037a2a3c8cb81fb14b10e1633a8384829f409c0a743779616468454f414f9cca17745ab85c306ee117c20d89c113f62d145a58b2715062c2c5688b3d15f2142430e8e8d0d66167468587951f56053c677897f05720adc61584031a29106e1bb871908362d2c5418ab915a20d645998ff50342071c0de8a9f14ce0e640fd441b8e32140a1c0c1a10a1230f429b43779cca177420d8627083639942ee8b570b860ddc2cc8b330ee20e021bbc5dd0e32106c6fa87f90f8e0e5c13e865508ae104c2ca80f706ed106e2ee85030e3237d420d450387921f1c6fa87f889bb12fc2cb44d3838e310a1e3c3c70f9d13168808a8287571b4467e43a995722a0c5a58b45145227ec4e08dcf189241bc1cb83a9075608543e788030dd22254417829109d21cda25fc413170912be1948d80847b08f47024489842e0f461e8869e890b12d425785ee88fb011c246445b8aee3aaa21cc2a31af510d62718c8c8863012410143e787ce143a215c3c90f9110961fd90b707fd106e5a28b4b16a21acc5728b0b168a2c9c5a5895716790f463ad869c879f3dfc2a740238e26008c25084571f02300c13b8ed50e921aa2011c023135209e476a43cd86621f3a1e3c7c507861fe21ded09f17c643f459a43918fc23bea1c2c7191dfd0e0e55f8a8d13c6295a1c0cae5164e2d2c5a88ab9128a2a0a1bbcdcf16a10d2e0fe824d06aa0d340808b39069614043a94367837a41da197c45109150ac61e084a5170a015c7d7424b879640d2112c24b1d362e3210cc3cd18063e1a0e1c7151dfd07065378aa90a3e2a920ddc4130065066e33a81bf0636400432980a99702346a03bcaab1552434c5448e1f1469008e38a86ae803300a401380190cda474c38685b6803300a400c8077078e0b6401380231356410c3c690348047006403b82d90052009c4d587191fa1006601480270fba0ef43b489950f8e40d46b7842b1daa170c2ee904112d226ac50f8a17001e003400c8023125e3e3428485530b3a331c4bf8983121230ac4968c851c3e32842f88097120624840a2857f01d901de0148027037601dc00683c921a101de014819b0bba034401381bb0ce619d403986670b8602a489b83c90da240d43e8878b0f1a1dbc86b8917166a2cbc3bd8d5b12fe227c03b8a7a837700a4013803b037600341e482248077003c38c803a83771dac014802703761f4415883c9206906ee05480290336177419780d1004e0ac438c83c90da2019c32687c70826193c0fe876f037a01cc0dd81c3038106ee0dd85948387040404881c302ce08620e0d09f166a2cbc73d8795069a426c1ab81c0865f00a401382530563004406c42538e32019c228864c833700a4013822d04a6066c0138667004e00a4116913684a7009c014800d045b0f247fc419b801e066a10cc78f01d5070e080809102ce03b20cdc029004e03641988ff9002102a601480271ade02a43338680815300a46b78027079243d41974075869636143a14029804e00a433683110152009c014866d0fd601d4019819b0bbe1dac22a833107020894465419b8336003c197419b8e1e0a846268d570c023f1a077c79319761ed2014c0750052009c3b480ef0cce0e42077c331006603bc1b3832e80531da401381c30cce19d4054876f00521dfc3c3911b23d625d45f44029804e070c33386df0052427c3398675215602a403a819b166e2cd410c91e70206446c3dd8357070a478210cc0150022086482f85de8337009c0e186750cce1dbc0cd86df0ce602a403a85d722360eec902822d23ce115c9048c1e845b23cc054802700ea446c0e186670dbe00a400a82190c96104c2ca810100b6133c30080a9004e01d488d83bb0fda175c3b781c30cce427c339867500e6195c85585c31a0239ec3c38cad16622fa41ff8b3506ae0a141588d1d130e267c03742198776482420a858d093a24520e1c02700ea0cc488d81fd183e093401980a90ede086400b91eb03860d541a6876b0b12163481886df12ea0cac103847d005e10d42eb8503099d086601380750662446c0fe8c1f00660ddc82f834d004e07f460f807501520fa4067876f2156) (q (ReplayFast.packedGroup 6 0x3c2ec807c80472abc4de8a6e801f39940a78023004e078c00742458826115a007c14f1cca0064011800f025507ee1918200801b0034144410586c604141b24183830607220f1c7131eed075e402817f03a1024e411881f1006024c05d840a836703e41a2414f804633f2089c245045d03960df9076812720ac3fe80bb1db9008e7328023004e003c38c87c50efe0f32011c00f1cca024c5938b0b15f237d45a88023078618f47fc87c90f9e2d2c59e87171d3609ec5a291190f2a3c5c3598981129a26e424a80e507ce3ffc7d140e58c7a2d2c1e187cf0e2e2d1435987951ff22cf47328af91e2e26044a689b9092a165c07b86e90e7625e445d8cd312fe24ec13a8e9b153e37bc53380891572332c7d183c10576083c03d85491bd6120c1d48ce116650226089808900ce3ff459940239bea003c0a783cb15a239946fa8af9164e2d442ce800f0126053c1e48ab91106261440b8979117625fc455835b0f2e0a041e38b0b072e2a7c15d83411f5a03dc524802306be2cca011c59707922ae413e828115a22e1425f8023178a151c07f914501c6039410c8a66829f1f243e787110ff1044e00a811282632f8c45e812586b60aba089c44f2031024e12c800f1cca14bc6fa8093167a189c36883c902262d445a2879515f22c9c51489fb0a5e2d2c09290a31e2e1acc2e285c9130220344a688f9095226e2089c7110f9d03560ca805a81a3172446140938a5e003c03ecff9045a1c6413e8023206e2cca03ac2e920e20bc201dc711173900e617882e9061e024c0674023802a19542098fa2801f39940118011001a003c01c803b004e44dc3338032807733f4011c5dd1cca00ec36887170046009c03e84751daa1f743e880c501aa044c03a8da306b2075c33981fd0d521dbc3588e47130a205c068855315862a445848f5f14b5034656380d11649044e732802700fa3b5438b81c70efe193a03ac0d50076008c7328027018a01f476a87d10fba11d438b86d104b217742e1811300ea04c4561893515222c2452d835b1eb104c60898e650b86177412c803b0da21c5c011802700fa11d476a87dd0fa2035403a814f158e16740d9843b1c7a24445f1813083673644564414f9cca009c0628717029e470454e8a652336220c15d82fb070225fa0a7c35b1cca009c062871701a21674441897f130626144848c2b125a205c7b88ca10bde105c1c184e30366406a016c02d19f1034654a8a5d05760e640688f5e80eb2abc4ec8a0f156e2a9455591af029e10ec71e891118562f345f18929068601d20a7cd911561044e06a803b0046399401380c500fa3b543e887dd08ea1b442ee85c3169a2c345698abb154229a41cc8113087638f448c88171b3639ea089c07d1cca009c76a87d10e2e364459a40d58076008c73280270e2e03540e3864f0cce2bc206ace650046009c01d807d1daa1f74560847515ee031452c86d115521f4457d835b0e2e2a3c8cb82bb13c6034674788ce818b19d40e1407d9cca009c38b85dd04fa09e41988f810d5e19cc7de402380761b442ee8e650c4e399401d8023018a0f542ee8b570e2e1b4412c85c3072227ec5148b2716162be45a58b510b3a044c16c8e99087603444bf8983121230ac4968c85083617bc2f8807d026603542748cf88263330c81541138da22ae43cb8e6515f216742ee8b0b0a1227ec12c85c3153e044c48889271bd232442f785f1017a13a40368d1102220cf2089c6d117c603468139142818b1f5c27b40239cca177401d86d10046189a03acbeb155e2adc55d91af1d6e3dc409885ef090a279408986bd12c9008e73285dd16ae00ec38b86d10b8601d40628b2716162b4457c8ab916a214242ce888312f2034426981c70046193a03ac03b1cca17745ab86d10b8601d43fc8ed504fa43bc7c086b108762c2c5688af915722d44284853706b635544b240759cca17745a5803b15a22d5c38b814f038e195403a8b32829f399457c85dd161614243688ab90e2e170c54f80d1119a053c0f18a66829f1b440a78ab883c706f40b3d0771665053e1cc8d9b1e2903464878b6716162a7c29b839908763e048be81a11b3e299a03ac6cb1fea2b6c22b403b9cca01d401d80270fba3bea01dc0750bba170c732803b167a189c068863d024b2d145a8879515f22c2c5938b571696428c3598f171e2625fc4c08c2b129a38f44dc844909e5046e1fc83ff20620e2412a8125072503463eb83c306fa0d3413d87c6807717745858e6500ea3bf41c885dd16ae170c01d90ff1c762d145a58b2716a21acc2ce87a312fe260c615892d194203440d9803281a30344572403b9cca01d477e83910bba2d5c2e18e3b168a2d2c5938b510d661e542ce87a312fe260c4848c2b125a3214650809715ca034401d82530206395404a40d18cd22cca03ace65029e1c4403a80271f9611d203ac5dd1cca01d406886268227167475b813110560db440f40d181a2117c2ee8075029e39945ab872504b2170c8c98b45164e2b4459e8af916a218743ca90290b3a2cf45858a2913f6270462f897f130630ac538892d1c7a111c22482b9056e20d43fe8131029a23f42cd8f0881a33994068877500ea17745ab82590b8638ec4e089fb168a2c9c5858ad1167a2b945a8859d18de1e544888c2b17c624a43d3813106da044a068c5dd00ea39943138075029e) (ReplayFast.packedGroup 6 0x1da484f876f0cea002c014858b00ce06e45d2864f0e3e09d418b800d005e01dc22980cf1a2601741ab802306560fdc6948b84804733fc56481232006398c01140778016009c33a81b90c9e1c7c13a876f00520762017c02700ce06e433a802f0ad22ecc5fd8049019a0c6c103402f804e19d403381b90c9e1ba40058029005e033c19e8d130a0e0c7c3db898d131622ac5f191531c8e0704555400d804e19d4033800b0372193c18b86e90ed2427c3b780290b16170c00685d7005e033c19e8d130262374c18f898d039a22ac61591531c8e01da006c0270cea002c0dc864f0e3e09d43b780290bbe00340ecc049040e0cac673405d966e427c0ec805d2171076686089ba80bb42f43d28979178e07642e3805d115a2aba0ecca91160e2aac58086ed103104c609881d88b17162c00587692155162e3b489cd163516264678e248b0f1af41b689fe8b0316f41c54095812a019a2bfcaad162915b61d691108abb09fc13887508a9b05843f784008a8b441c1ac453987ee47a474982e88a6f058429ac3590a3f0a84842450f8fce1eb2281c70b06b113de009871f1de507364bf897911562f1c3de81cc89d30dac79644dd856618e2123cf211722019a048c091048d134e115835285330a641ac44bf9dd62d4225dc4550687152c1a1854689532c2c524855d15c9120e515835888f7292457c856315c911d638a835888570a741ac441b837a0d620fac33107f20a740fa83f18e3e193a1f3c6ed1695019e0338358879b1c1c363875309761a9a1e4c1610af612ba1e3c1bf0ce20d721e1c70f06b10f067438db116b90eae5a880ef16a50ab60058b188487090c156430f861e36ba0b4c04502d1065e072819701b109b63da826d0f710ea6336867502f50e461948bec870b1ae41b88d4c87071adc6784381807a31421bec3b905e10dde5ed8b5a86cb286c1b1c06d0be10d7e15486891a3d0d6631d8cfc869715e41a5421987460bd4159821886971a1431840c78d9e3fc201ac0c7062200d21a1c545006507ce49e91bc81b32d6422a81bf0cd603947ff80d91a263ff40f941d995462c3c57e8a4d15aa2af42ab81d8867b1fb42bc85e886771e4c37786590ab20cec2e38761199d0cee78d8bfe8667103c50143238b8e30345dd8e3c8263382c005813086430e5c1a6831f9c12271c8bc413182622bb2186c24d1899091e1238f95069d0bf668b91790f6d0bee3db8ac507462a4a144c43f08862d7a139c62511ad08661b5888c83f72f8c6a640859c2a02120f1c5250ba9075e607819797022d620b3c45108521232095c045065204ac6ee9082826b0ca402281d7040d030e5a58b3d01862d1206bc00b01ad04c62848afe825706f414e820681ff002c58940e3853a081c60183f681a322ac130408995723274541400d8016003201cc13502660b8a007cd0f0eba0342006c453031d002e005800f0bb21f6c73280270112350400c812a8017002c00785d9007245643e2400b801e0bec73280390bb2002c0f1800d0cf1002e67e800f0faa0bec55c8a9f05761f8c568839916a239943ef8b4b0072176438b87cf0262300c13988a9119e3d7c533816701fe002c14480af18e60bcc17e8219149201140718a9a80172a7c55c8ad11616002c35a8a83149207ec0cb8b3282cf003c3ea82fb15721f8c5688b510fbe2d2c01c82bb07321c5c09888cf1ebe299c2ec87cf1806059a17dc3ab00710abe364899b0ea104c63cb8130801b003c2ec800d0e2e44120f1cd390796078a144c00f0bb22fec5e285670c0a3c8422c4279856640aa116c88f042d00e601c8cfc8263003c2ec81308257003c2ec812a829f1adc35c8822824b0a1c41540759e4a0fc4399403b8d76330201cc00f0bb200e41168089029e399401d807513a62be45a28b0b167a002c54f8ab90a12187454182bb10c221ac4bc88bf04f22d2c3888ba70f962b441cb812484f30aec3598bd31ab63c9c533835715a20a7418f83c307f108b61e587c8829f44d45fc403b80762d42044c7190f8900ee00785d9171200ec38c915680eb00e400785d9085500e600785d90fbe1f8c3ea8039168a2d445a58ad10f2a1acc04480f700ea2ae4793906f13022a7c4a683cb220a3fe413f8b3d1ffe26e424a8fa280eb00e4044800f0faa2d443ef8b4b168a1acc3ca87e315a2399457c85d9079208b40a78075020234ac59e897f13023a44374861d1212227c49d8cd3129a2924807871d0d320d5c5338495061a3ad4356847b150616646d38c5d013e10ec3b28527195e2ccc129c4170497195c31a4089801e17642c984dd0c0a151a03aca9f001e1f7c5a587d516a22d1401c85d9079208b45b58d2b167a01d421d814f12fe24ec6f78caf14ce19640448ae4847b0adc0c682d680fb398c5374075801e17645e2904f0a8d00e6732807d047a01d401c800b150500e600785d9220a09fc1e5803880eb003c2ec823d220a09fc13d86e9079601f43ea87e30fbe2dac1aa807522fe2d1459e8b5116962b445418a670f2a1acc371423d80fa399400787d50fc61f7c57c8b4516162a7c59e8b5116962b4428487950c3a1acc11e8ab90576244c793423d80fa2cf45a2800f0fbe2d2c37587d516a21acc30e8795153e399457c85d9029e403c4bf898114e225341598699150612546c6837e829f003c2ec8cc71ab616641ab823c80fb)))) (q (q (ReplayFast.packedGroup 6 0x3d340e443498cfa3a52133c23f209a00aa017c02f04ce03fc58e402f84ce00ba193c33f068a04ec6eb42678eda099a180c2f9156626b2133cbe304ce39446f98e30855f1c1c15786a884cf39441808e75004e2ff4193876b058a099c3368675193d099e3f6876b06c20ad41f48791148215e42ef80ad03ca012454b818704ce297a193c361056a0bcc19682d1013e38aa180ce2d064e1c945f18a07117a0e7c618810f196212e415a8e89043e2ff41808bbf104e253c35f86910ed6008a197cbe3140e22f41cf8c31021e32c425c806b0bc616a2180c3271ca20f545fe8be306c20ad46f98301065e1dac347432f8da638c2180c3011c410c9e5f18a07117a0e7c618810f196212e442b82b51d12087c5fe879706c20c9c00e807f104e208c40f8875111e210442c832f19ee0c0c051851901f2017c4d088d6865f05bc0c68a07021e0b1419c81d32366342c0b8832b80be03e2193c2d105aa0c0400f816f1cd50aae3388e94844f111437b8838843f1134514419f909a0d6206bc66501ad0256870809482c71c2c354821f212903a6805801902c5039e27c842d092503864c8892d131a30ac4848d070aa62fac68184031c0226dc69f40b78ce60cbc00b40b3869a02161e2835880ab15e42498491081e02ca00bc6850fd213fc02a801700b2132c155401780aa1db405b85790d0a1fa43c880170bfa03a40ae834b06b2103c42386d9086d005e02a876d0af21a143f48791016e0c7427f80ff0ed6458400b840f004e0d2c07080e90a96178430c40558d0a1fa427f832b0d0a1fa427f85790f2202dc41b80e90c3613343b58c130c320384073876d063a0c9c3b480ff004e128c2df805502420aac0cf884b0bc2113c04a83590692476c0428226899b016426682aa816f13fc3f486850af2011c1a58493081e15a4059c76b0eda10da037c0b701662d7a014c02901fe141a014cebf00de1bb428a80291cf60b142f491b080531bb43b58029162917a600c85e88c0b171c77085f10e5233cc4bf8f4880df1db403745e9962e1bb458a45df86c204da2eec70b0d5116de06485b68bb7114c605866920b503fe3b580fe8bab0d5c1b0834d028117260648c99182a01ca0ecc1d9198517164bf898d1aca2082011c0231bbe2bc2011cb330046145420f45ab874e358a2cdc2b7031901e61d380788aeb3c643d3456980ae13f426490388a6312b4298844a89771fbc15484ff1fc5106e1598be7026d008e59980231592377c25d40238ad22ccc589802914be268c011870d166e171454b841b1b7e29ea2b4cb130b8a2a5c4d180230e1a2cdc3748b3316ca17240a0402396661db459989a300461fa42cd4023966617544d18b330cda1ac43a882850b8a2a5c07f8b37075a16ac58f876f14f60d840118a4107d22b2432781a112d5008e59989a30ede29ec1b0876d15e20ce433685c5152e15d4581856900462c4a2d5cb330b563f322ecc3bb06b1171659985c5134619b482245d582822c4c2e4c76d003117161e189a28b7b2fd417845b796e60d622dac7230ea116ae58985ab058a178c0058b5a8b5700a458944bb8b36268c35884bb0cda162a2cdcb130b1b002c3b78019001a2d6c0a0458b8fde0f0c15ec35905421d42139c2bd04e515fe18c857e806b115401a457f81922f7a2b8c57b1ded15b62e88f3a89d30f0c82244bb8eda107e0138b1288371dbc59943bd877e0d621c8c7ef07120fec1fc815f054e016a1aecc190e02379a157c35d055e38521b1c1610fde0e42199c319083d0cbe27f87ef06570c341e18f768647173c5f7431f82c20c541ff431b913237a20fbc1f70afd003e4878bc7001d0c5e18983f8859f0e9c68642b18dea0e943db424f82822ae2103ceb302a9080e75985f0829717340a541d78cd6075c62c41f7801643e20b4c3190ade05a20fac13d028644820f0cf0103b33aec42b41cd9bc6200203ec2f500f9070e2a9832282071e642b64017802e0cca067c30309d100c62b0803081971c1c4eb40678196019a052c0a500cd029e05380668157040c033407b80f6019a00ac0150155004e00980ce83831674634419d83860d620b2c99d1eaa019a0b1c67f134a2aea098c7bb06b1049e214832e824713341fd83f9024e093c02d40d1a0b241ea066cea9131901f60688ef080ef171c4828bcd12122f1c5f889271a22343c136836280bb305c16740298eda0036013805d004e1ba41e180270336003400580290a0e1da42c582fd077a262a011c5d709760ac45fd400d801a009c33a800b00521da41f480230ae2141c73d8ed70336427c59a80770dd201f42e185470a921154158407d937632e44c591af17c63c0203bc02700bb19d420d864e8047003402e80270cea0fa4011400d804e00dc006405d804e00de20c8358805f002c283400d801a1da484f800b00522cd459b8ac9006e3f54558400d801a004c3b780270cea002c215802f00ba07dc1ac405d8656004c3b780270cea408c0ce8055066205941fb402f865619d43f6833d0092082481181f4801b0034013802f200206f4008402f8016009c006802f00ba00a43b78cff0ed2427c33a858b0dd200440b181bd049a11440248b37040e080c179832b030e0c7c17e898d1316227c4558be3146e454c8798b6300f901760cd8026805f005c33a905f02c6377432940238ed2002c0f0400d804e) (ReplayFast.packedGroup 6 0x5040bd85068053141c0cd80c5005206ca05bc68509fe02dc079405580aa0d6426588468b1b03fc2c646798cf21082355c5150d551b264c5802f0d911a7e4c8892d19462b640708a728b1b1dac28a8e7500320504013876f0d3e1632364c6ab02811b1e28a86a48d8b15a444540b7867a02da35ac6b502ad069637a81a517710036062800c8d7f1db435244f597ca139427a46b5889a21a2356c04100a62402355c0191ce91a960138e74830709dc0c1417f82fe072a351cb51168a2d2c59e861d0dd62e8a34fc0c516b51a76444854a8bbb026c050866689271a2427d849283a3074486685dc8d2b1bcc2a5468f87663a12345c41319791a1e0c584248d03144c43d81ae8a1f0e2c287467f91ce144a33cc05311c119d647a842487970f2c1ac44d78c3a1e643778dbd0f6a26344c5893b1292190426b89b887cf00a41f38b448ce7103c3dc46318d721adc21242ad855a42a217fca6705fe2a7a09cc92902710bd617a8261115618c2333c5630849099e2728424843f40c41fc407584ce087c03a43c5843e0f12329c21f1409194610f89f481c3099c070406f84ce087c037464b84ce087c4e145c584ce087c2e2464584ce087c613407d84ce087c03e407784ce01da1e0c21f04ce0f0231fc21f04ce36b2144c267043e0a2210cc267043e08621c0c267043e0e02049c267043e024a082c21f0209053e10f814e805b087c016463d84ce087c384463b84ce345231cc21f16e90c9610f83248c63099c10f863e8c57099c10f872c8c4f087c13388068c37099c10f8d2084c3087c13382608c1f099c10f86fc8c1b087c5cb407184ce01c22fec21f1069135610f84d48bd3099c70b45e184ce370a2dfc21f1b99073610f8267039916ee133821f1d0d16e6133821f18e116a610f887e80db099c036441d84ce087c20e457984ce27922b8c2670ffd15a613388028ac7099c3fe454b84ce087c5ae451384ce087c41744e5843e099c415447d84ce087c406444d84ce087c412406584ce087c0324437843e209a029c21f00a510c610f8822885f087c5bb4425843e207a207c2671a7d100e10f8db686cb099c3fd4347843e099c41043458da6139400b4341888a155450a432f8cba2ffa195c57b08f90c068cc8ab885fb1a24245426f87760d42121c26f048504e6133826d1a220d92086c33f068e043409c42fb82c215c2133cebd13f500ce33b8453006508d618c88c482c737143f286c5046a1eb42dd816306b108d61c58dc50b7231d2106c6891d2902b6661836112fe227c05640c5818a0d620d9c2fb00320bf2092c2a906523fb2087c161062615ec34180451afa1494073805b0252038c1ac41038cfa1b7207cc09f0ac6312a06bcf05052101d639a80750249020e201807f005e2d4a03fcbe3005e020c780879706c21e9c25c807f047e007c0d9821f117a0ad44fd8ad1073e215c618816f021e209c405881f129e246c07c88d71b86035c0e9832e81f308fc34a86be813315dc2b5920c810700bc0d989fb013201fc00f821f117a2f8c3cb83611e021e9c11f84b901f2020c42b816f01ae074c502869500fe007c5f18f010f2e0d843d384b9047e087c40f8403056a0b1446b8b5b1b860832041c07f003e2f8c780879706c21e9c25c823f043e026407c880b116e210c01780d307aa2ff415a83ad0096099c18482d111ae146404140f9805e06cc5a588bd17fa1e5c1b0879f056a0b1419c81070b46043c6ae8b2706820bcc3f78161072e109206bc07f17c63c0411f879706c21e9c25c821f003e39aa04cc1b3005e2d2c5f1802f01323c043cb83610f4e12e403f86b1003e061c201821f056a292458c8b2701ae37cc6b58af90206299c13382a911ae03e454f8313041201242178b3281f301fc00f8be31e021e5c1b087a7097208fc10f880b10be00bc45e82c50672346404580f9027207d41804103858a074c5ad4099805e29240818098844f197430e8226820700bc1b08bfd056a079471d4099805e29241a2879f058a0ce45338103153e0be404c41038fde0c4c195409986c21e5c15a802f00fe0d145fe8a491ac2026445e8a9f1a320eb442b816f046a299c1548187058a0ce4734885d111603e402f81f5016a0d640b888ab131a1ef408186e9167a347c0de8430868b00bc58c80d781ae2cca195c2a9077a103c25d832786b201242cf407f97fa0ad41b082d5003a06cc10f88bd17c61e5c78087a70972045c21b807f1016281442f88d70d2a0c9a03fcbfd056a0d8416a8be30f2e1e9c08b8f0119ee100c01788bd046e3a241a2813b00fe0cac05680f910ba22d45a983ad073e1132266c60d06b1128e3f7831e865700bc1958af8889b012c184432b8eee0caa21bc32b17fa0ad41b082d517c61e5c3d3802f0a3238da195c02f166506ce017851317c6087c01789c108061c9457c8105110e21643cb8df916a60d843d38f01117a2ff415a8003086e0b5428c809b0656235c0d98340886f007c5f18f010f2e0d843d384b9199a356c10f88bd056a202c413826710be21d444788d7031a10dc045816f234d0cae5f187971bf20d843d38f01117a0ad428c809b11ae03e409d832a83670ebc1d889a103650cae42b8c310656268221bc79706c20ad41a08c4904ca05c2207c3f9211a046a201c02f05590f164fd89c116bd0d2e3a787510c9e193427f824d0393)) (q (ReplayFast.packedGroup 6 0x9f22c6cb1104f9117602284ff08b9161612e8e0f01d2279c0b440c384ba03a4085865b0185160e3cd87b887d703241f5407f935a01fc4c5400d801a395a062c00d0189131600684c485ff003417f42ad801a0ab2290c00d0d450c060068300878b00341e24099801a02620fac00d03e912fe00684be875700341d544a9801a12a223dc00d08f5137e006916a818700340614089801a0222261c00d14e112160068b78883f003485a440b801a47921f0c00d22010f6e00690e887b300348d243c7801a450a1bbc00d22490db600690e286a70034725404b801a012a19bc00d066d0cfe00687f2866b00345684321801a2d12187c00d06690a4e0068a9e84bb00345a54249801a1fc2123c00d0fe908ae006877c82d3003457240ed801a2c2a065c00d16ad02ae0068582814f00345244095801a2cca02acb73077e0dda028c00d07aa12ac0058725164e2d4457c8e270b3a032c028855122d6157c572866f167a015455c84bf1f820e7c1ad888309be1c0c2e185eb0b9a25fc4bc898509ca36ec45588bb102e2244180914507c20a4c19f4055801a032c028916b0aa20f5413e800d164e2d4457c859d0956389c0058095216a1e9c4bc8bc7014e36ec02a8b790d19029e2e18359098623043dc822901563c7a04aca01098602ac053809480a3140c006800b09560f545938b5115f2032c028827d0b861674076897f12f2242444f88bb00aa12fc0b481cd801a409a0b4c00d16a22ae41ad84ab1c4e0e7c593827d0b860f540058a8316b6448476181cd01ee2924262859717ae08d41e3806702d220ca02ac055048e3d5c4ed822b01e204041a98ba104b9091e12382490a56107c098405580aa28041248597093e0dfc09842498202092405540ed801a2c9c5a88af90b3a220c1278299166501460068af90b3a12ac71386910e4a3f0412780ed185e16ac3da87b904da2a7c1cb832100ca17542a5888f12aa1c141b68051094e086c1878357204a09f2187c00d0b3a27043d38cb512fe25e44c18153121224b4524848520420c3c2908a67150616142f4436d801a30bc54f87b9072e09b42d5858d138210941b687a7196a25fc4c1815307b222044968a490bde0324810830f09ea0bc45338a830cba06841ed43219436249c5f187a706ae0c82076c00d15f216742c689c10d221c944c5899117c624b43d187a70bde0db42598652819700345938b5115f216742558e271382002c348872516ae2c2c15685090b1a3f04127827d0b8a0db42058057094e127c21280cb167a30b42ea898d131624245f180ed1ee117562d5826d09c91716284859d0f4e32d44bf897902a605344848c2b178e2fc4291853b1cb230bc136802c881700342ce89c107aa42d41b68e49072e1ee40e1898d132224244968f71090a17bc23084d1081516361b7815119690916122864c88bb15ec22e4587801a30945a240ff81fe1aa2005c00b04f90926124897a8afb1154345400b8016384c3c98e268abb46441ac454d8106262c63e400d9d3e00347284181931a171463e41138302044a283c69d042d132e2558e2686a3223c5d44183830641d41a844ab801609f224bc72b04f9115e055827c883f04b41ca40a381460b52205c42f11fd0f6e1d285ab0be2286c1ed84e50d0e07b21f4c2b90ad10436772810c8753190c323861f08950e4633f8408870709a4322434b80da17da1a2c6a71d021d4a1a1c4ef092d0cf63f08ef906b10cc627386f10e6507563a885ff0ea501f61b5807d05660752196c31504ad040e1548102864303fc1a6431d89fe19ec3a7430d8d360f4431184ab09b219d424d42af8d76099a0acc03902b1041675084e5020909f673a8b1884ef09a43404241855215320e4c0bb0bf906ce19480a501d5066e1e18ff682f70efc1fe4149832219ac7e941418e0e1d4a07fc22906b103ce12183508003001c000867881db1e8c3d38f39048212dc32940e98d7e2cf2062c4bb06c6160a05bc2b30815025e032889680ab28041234035861613f41de8390805f0aa47a240298b420e0a013c149074e235200cc3a300f9005e1468586801b1dbc00b879f0a2a163407f80e90ed639ec00c857d001a01cc01387e9005200bc363866d0f220bcc18e80550696193c32680350d62068413e827708ae175420987a50d5e25fc42588ab16720d341908cff05c22a5a02ac58d01fe00a400c80270fd215f4363866d0f220c7428a8017001a01cc0178e7b0f3e03a428386e90d9206ca01ac64f03921932017c32d02c21fa429a8cac8053145401486a4802b005487040298b1a006401387e9002e0034039857d1cf614543cf866d07860fa43c8834306620d6432782f3006a0c342ae85490c021ac40768097012232740a04027801a39ec07f86ab018900363b58515001900663b58515001a39ec3b585151482297c013889f1cea00643a58140804f1dac52f858d00521fb473a876b14be39ec5208305013e03fc2838515004e00640a083a9193a05ec35882af004500a63cf851501fe03a473d897f1bf2234445f876b1366141c5648a07196239d42d2802300321a440a09165056a38947448652802f1dac2c68515005200bc00b800d9cea0034013402f8d0a13fc1a2833d016e011c02a8dec805339ec3cf851501fe1aac079814101d200bc062898b0052107a079c58d01fe1aac19e8a60818b) (q (ReplayFast.packedGroup 6 0x1d643a882f709c60a041ab80ef08ce390c2e58485130605341f5892d09be17da04ece0f1a4e1ebc006832101d207ac04a87711c2608d433e859d048e1e642da82a5045e11941ab8467072e121481080a709be1de404e4235812a167419a87af0ef240ac20f848f08ce029c11a848488cb1194632846688cb0cd41b5902a85ef19f42da87510502306a0b7c0950ee2025407e8e6500360c8469380e903121de473e83d503a600347078e1302de0a56149823786262d241ac416f8c3a1e645db823713163b1c7ae8d65076611f4272854b11f218c46fc8373014225fc4c0889f1bd621ac4a682d50bd205bc25642378b3a1adc35c86b30f322edc5e68be31c5e37e4318814f085e178447b82371d8e3d746b283b30a9508de0d58bb7131a264449d892d1a6e2fdc331846d08d6119429485ef0bee027c2e686508313093c04a8e65064203a430e800d1a4e1e6470787711c2616743bc8e7d078e20241b089810a1a142c0778467129a17342e583af018711f41e288f913ed006e7328d2706421e6407e8e0f0216006c018c0950ef23864815841f0d721adc2ce8e4306a601744bf81ef031237ac00e401b87aa12cc127810b064203a430e800d1cca349c3cc80fd1c1e006c16c83b903d614bc75780a709be0a5428584f31a6626344c58991127625244968031046e42bc5fb865d0186018c17b8530846f2edc0d185e10c623862061c32101d234cc4c8892d131625244c6893b0c3a00345db86b101862fdc11b84d10bde16642ce86051c2508de3cc844b11ca23a446c847d095a052c11b85be89e7349c285850d05b20f547078bb70b9a172c20184b70c8a144c76388e7131a24ec4e48bf70cba102225bc25906b10bde1058265180a0d3470983570b3a119a14ac61d0f32365443588d70b8617342e5894b131a24e4763864519da099432e86a1092a13cc2c78599136907ae07682ad23e5006e259824f02160c84074861d001a3994693879901fa02547078293035212e41cb83b50766006c40790af1392143428585090b9624e44a0854b0a260f145fe89491162236442484ad041605bc5ea8e7d05fe3d3c26e80c080370a4c04a80fd09720ecc1da810b01d206a41ea8e651a4e0c843cc8e0f176e197432d84b71c3240ac2ce82f7003602841b981ee80371adc35c87990c62053c21b84e5103a225c2e58f5d00360a546ca898d0b7222040f542f7813e18743cc86b70b3a07bc17b83730a1a142c318801f09ca329c5f08f5c8993040402d44b9821603a414981a9001a0c843cc8bb9096f1de417f44b38f5e02543bc8b5a883b262c172c0832055054e0d482e482270994283409d866a054c5db8e7d083e0c0c65a857503de17342e583a5013a099a07ec4ab1c4e03f40538113066a383c70c8e651a4e123c81543698c363b1a07ec095059212ac04a80fd0a2a032c707855f02d2176c0898e27001a1de470c902b0b3a107c15980ef0526170c32640fd81fa386209cc45706a903f62558e2702260cd43b2875f1c1e0c845db85fd0d721adc2ce8139067240ac15b82b90a8a25fc4bc898312122f1c4968e030b5603f450d83a5083909e625984b9096e3b844838d068407014c4a886c08227044c09cc24f056a40aa089c2791cca349c08980d307aa1d7c7078eaf062a0ee415680cb0956389c6fb8e130b3a0bac0a88c2b1252263410181388227044c13cc2790525097e32b86650ca5044e04a87791bee384c04a8e0f04be044c1a3c59d0591097e3bb84de8227044c6fb8e7d056a093c2558e270772384c0538765012a383c190825f18d20b263bb8d2684bf0ad412787630ebe383c5db8905179a24245e38947124e25fc0a58e43068e0d5c3da834d0b8607b610581218d42046624a858e822737dc73e82b5049e12ac71383b91c2617f405387650ebe02547078321176e1ac42cc87771a4e137c0e0890512162f344848bc71026249c4bf8a1b0296390c6fc834706ae0b1c164863119c6415c1a684e5024234a412c826904be170490881130992042c31a865703d903f616283350f322edc7638ce30b562fcc31d864f01d21bfc0a6842510b616fc31f80a106d203f408c88ce8c9f1e6467186ff0c9d194e67480e88c9f16ac5f9854a8c9b15446dd80ca8b7b03242de463f866a39f43cc8bb70f6e2fcc31d86e90dfe053421283e116f918ee3cc85ab0c1e1eda302c7e517590aae3f282aa8bff0c140534151815e032470e80ec829b05440a6826687c339f41f083531da6042a2fec3210d6609722eec61d0df22f0a0cdcc030335175e15a8ad68b2b1cd4259873888bb175472743258d12117214bc7930649035e06b829689170ee424540d186ce034213ec59504f9164e2c9827c8203040413e449d893a09f22eac5d704f916ce2d9827c8b6316c413e45af8b5e09f22d6c5ad04f91286250827c893f127c13e45618f3e002c6b545458f3e002c62f45398ac2181217ac3a305e906063ca8180834b0ecc0d2448b862a14e20e4c0bd039102b615a80ac87831e6c1e043318cb20cc200ec01d0bb90cae195848a80df2edc03740d181ca034200fc01f0c7d078e34181e2825719dc0954021804218ea196c3bd0659048e5d08122824f19a409345258fc2151211fc6830a49059e3348166839f01640e7402b847e00aa0ccc4290331163e2c7827c8b23164413e45978b2e) (ReplayFast.packedGroup 6 0xaa415086e902160cbc49c893f179a2264645853d082e02bc31a817f077a0bc2096c09500361fbc35884ff0cf60c743ac82a109561c8a058c67b0fde13fc3ac82a1063a149439140358046006c3f780190d6200d409b809503ca02c427f867b0ace1d641f98618816304b40fb810b0a4a389c00680e90b02002c70983570a2a05a4039865d1932029c23d803d01620de41c3824f1cfa020c0a68305109e262c1d880dd0f7902c609680b083ef393c189867d0976040c024843900b5079604a8019039b199427441378032073427481cd006a008c00d87ef00321ac429281e5026e393c18982a903eb12ec024859f0b6907961df83e50b6904de0e6801b0fde1ac415e86b10036006401a809520560b1408585251c4e0034190879901d207341ab87ef06b20a8413f84a30eb21b7409b80a709fe143c127809f060a05a470982b505a21974041889b029a262c45d81f52065073604a803506ae145400d80190cae199433e867b021601cc0b48c99014e01ac23d803d03ee093c81582b5013e0c140f288a310aa04ce07c80db0266053608582b503ca22844a6893d064203a430e8169029a1434285833d0bba33b4713800d0185053604f83050bad02c62d7805a806b006c19086b1006a0c4404a403581da394c28485150046006400d86b1016239f401a8389012a16bc3f7861708160fcc66440b18046006c058824f206205342d7806a829b13f43f781610b5e185a058c0ed06ae006400d87ef06421ac415a8fe5120a226c04a80b1014e058418a853481630e740f2867d0215008e04a87710956006c70980b10cae19ec33280e90cfa0d6408585d51c4e008c0b4801b00320efc15084a3014e00f4190861d0b861fbc35880ed09520cbc88582270c5e24e469384e3015e16b40a6806b05de093c18580831cf902c600d86b101621ba40ea80fd85420d62058c0190d62006c3f783bd0642384c2c580e90c3a0d6415084a30eb213fc01a85f90c0205a473e806b1842093c085808312720cbc2ea80ec80d7006c00c86b1077202540589057069a0404035805b043a0d62035c3b9016201ac1a640b189560ee43f7903109fa02c41aa80fd1ef204dc0a6835881fb13f43f782eb05e20fb40a680fc82071fbc081414d854209fc3aa4137a06213f41dc87ef1bfa0bc41f782110a86185a07ec4fd0dba1d543328722816340c4035c4fd0fde0d64150827b0ea9006604a8779003100be2ec83fa8033006400d80fd012a1dc470985fd0fde12ac713802305260c843588e7d05660f3c01785af0b6640c402d82a70162195c332867d01d2042c0d4806b173102c63f787590bb231e2017c2931cfa0acc2558e270032006c07e80950ee2384c01183210d7217f43cc83391cca349c5db86b1005e02c40538137114224f44a6814d0b1603a430e841b0a1203b42ea8593039a3dfc5e48bf6829b19f415240b18956389c3cc835905f605a40b087ef05423f1c27e82110dba45c404c856b0cae03a448f80ec805f00bc1cb8019003603f404a87711c2617f43f786b106ae02c40b0830081631fbc1ac84ab05420fe4187841905ed00be358801b01fa006404a87711c2617f41e782931cfa0acc2558e2700460c8435c87991cca349c5db8399029a0d5c1b98ce3177218c44c688ab127637ac171802f014e1374058816d0ac500be3f784ab1c4e0a4c190802f021612e412f858a879f39f414982ff05f2029c2ec8362829b0acc3f787711c261adc35c84ab1c4e1e643588399026e0b440538161029a0f3c284809901da175430a43cf85663a9a0a6c62302990e662558e270f320ce45db88a1113625345e38b670f7a0b842e181cd10c20c4630e822101d107363b0850d0a16163c24a86a10a2e05cc3624019812a0a4c0e684c5095612141908e271cca349c8168e7d05660cd43cc8bb70d721adc20f82610032086444f8deb1c72028431e430188660d62123c4ff1991008e2fe801b00461ac4110800c8407179473e40fd895602540d980fd00361ac410182218cca162a101c203049e0a4c71383ad064237dc7098301115e03a2101c01b1cca349c7138df71c2606cc07e850901da175412385970b2616bc101854f0a8e15ac11084a4848f142407685d50fde0a4c123805702be16cc30a858f0ad6080c1e74247849e0eb4123902a854b097c085429f85f2029a13cc5470a9e15ac05780a705f20b8a123c24f01ee3ebc6188549117e15ac44f85df014d080e20984a4829b189400e40fd839a131473e8293049e0cd41cc83211bee384c04188cf131612ac709833505262edc71382611d8e227c03e406b872e0ff41fc8161061d006e265801b205500c66938e0f0abe032c2ed8168803706cc00d80950cca0c8407e8e65029a042c035824f0406349c3cc8e0f188a00c411ac5d9027108be2cb8fb50b2504e61ac831103fa04e2101c7251a4e1e647078bb701da0ab4065850904f208bc48289251136380c1018d07013a103c2f78c530f6a09b427a84610d263252101c725176e1ac42cc859d1c26080c3028dab066908be3cc8bc710c21a4c3da406b80d605360a681b38bfa38620c4c15b036505be0df83f0829b00dc00d409d9c1e2edc07682ad0ce5006e7328d270f5e03f404a8e0f06422edc35880e9001a006c0c4816f066a07ac3b88e13048e17f435c86b70b3a19f404e8259053e))))) (q (q (q (ReplayFast.packedGroup 6 0xab46a940078bb20d3a000c1b30032006c04a80010baa1ddc69380070fbe0312003c1e51c4e003400d8019004600d404a877100020c8470986b90baa393c05386b7001603a419a85e3176e001c44f893b003e009c5fb90d50876151c05885670f42169c0b4814f0cba21cc3bc8e7d019e166c62e4027976e01644a682d901f2009a02cc981131e186c3db40278b1e125430e8bb700b21a84447888b04c605cc21b887b00ca06bc1b78307004d007e190801900460cd401a81e501d20254358801b0ee2002c70980010d72175472780a71c4e0034003893b113e18745db801f13162f8c4a48f390c62221c0358bf701f20162035c43b0886151c2b3816880b3145c090401f864218741ae86570b1e33ec31a8187019e40aa003c6b70d7218745db894b12fe26340358f3914261edc3da806309b218c412784d50d42221c1058517042e02cc5fb817906ae24e45fe8c5d2055000604a82c90956389c07685090d62006c00c802303ca02543b88e13000e170c19086b70d72002c074833505b22edc3d7800d1b2a0774699898d131630ac5f1894918de3ce40b48631029e13fc33d887711ea007c00085fb063a1e0c3ac401f91ee03b430e87250cc62724760889d02ea06bc13184ac800303b40748d33131a30ac63781690cf613fc19a82d9176e04dc00f843b1c7a155c000401f83a634cc4c68c2b18de05a419a898b17c63ce444f85091b2a1adc35c82d9176e124402380d30002111c3bc8e7d083e0d4c15b801d0572007c16b40019a66262c5f18f390c6221144c68c2b18de14246ca85410002021c1d380be800f0794190801b0032008c01a80950ee20cd416c80590fbe389c00681330eee349c0858e2701da384c35b86b9001603a430e8bb703ba001c1978168800f002c7098e27021604dc12780ed0d6e1ae4074861d176e117c27f867b000e10ec2238449065601ac21484c301023b1c4c58be31e72053c0668569057240aa040c24f1c4e384c35c8bb7074a0e9c2728631010203360b580fc800f2edc074800b1c261ae435b80ed1c4e0774284861d17ee069c0d180cd00d6130c00083a7000e05ea066ce27176e002c70986b90d6e07745fb81a30a12173c0668d95010e05ec00041dd927a24ec4c78ecb00d505ee71383a7074a142470986b9001618745db80810c620b0c272856306d63b2c2e78c2d0932262c077851b0819020671383a71c26002c2d3836f1e720eac4c085cf129a163c0898cbe800f142435b86b9000e021c04080cd00d6139448488db0c6210842d38526819b3b2c2e780cc80031adc35c8ec7164226344c58993121224ec5f1881717ee3ce40ee81df034618c46da83dd05861e8404080010a4d04de07680e90c3a2edc1ad839f142626344c5899312762f8c40b87771a4e130c79c82c1057e18c42b1889d088e2fdc0ee81df07b904ce7138e13066a04cc07c824e8267164c042913a80b3079419086b10036008c01a80950ee2384c35b86b900b2093c2658335001a03e620e8a1280b301640768771001603a42558e27001a03e419087770b2604042c78169088a44a409986570cba18d408581950322016c24e80fc826718743208b2112720e5c4a481ed069903e627f867b063a1d6413a835880b303b43b880e90956389c0068059088a05a427f86170c2215ec824405981da384c0058335064203e432b858f0b26047c09680590ef20e5202cc059094904b624e8411080e016a07ec4570b2503e630e8bb70c8224f449d898f1d9601ac16440c587961f22058c52f1c26389c19a87792056107c18183ab08ce009c1d2862680d725fc4c68368806b006c00c8023066a00d42e18599095616c40a680c51c4d00d6265803500d602540588e1301da349c2cc8023066a006c2d7814d01f2281c81540f98032008c19a83211c2603142e785d10f5e14244bf8979121203e412784bf0d263f9481540f98a122edc358835904b2087427280b30c6209441bf8e7d014232142938555082e319c0b440c59c261ebc7e0824f010a0d6410e829b01660d5c1d586e9001a071c141406b812a01ac058c5b1003501ae00c80350046006c358814d0b32178c72780a70956389c02c8e130a5e349c19a832106b209640e680e9001a187425f8085043a0d341ab825106fe03bc2338e431cfa0e9c4bf809f0606189c484889f12760b443b284db0c82094c29340358b5a006a011c0950592006c3f78019006a008c1de80fd07f9008e01a86b1003604b404a802300320584035824f04420ef48158161014e057c0a287ef0f5a384c28a8083109e04cc30880c5021603e40588168818b07dc062413382c2029c0af81450fde13fc27e816900b603e41538317021504b600d85b100361ac404a82211c26025401a802300361fbc00c86b1025a05a409b8525026605fc3ac85b50c1605ea099ce27026605fe153814c826719f4085816900e63264053803d0a2a11ec32b80e90fde0c84815809f060a04cc12783b907fa051430380df03e6214a099c10b060a027c0b4803d1c26002c0418361109e04ca09bc32101d218742cc80ed02fe04dc33e810b03ce1ba43a2832f12722f3410183b905ca093a101c7ef09460fe4053830b0405079e3f781e7029b16bc0a6417f8fde13f430583bd07fa0a9c0a6c5b300b504de07480ed088a155428483210c3a16643f787590e9e) (ReplayFast.packedGroup 6 0x25e3d28d1d12f22f1c34787b701ae0ed404b4109800a05a40848e2704ba13b427382931cfa384c314824f018a13140b085e3001600bc17f81d307aa0bcc01883210002331c6a9818512fe26042e182dd07660ed46158cd3129a11f4032862711f2225c08a91ab050a0a4403582330b5e04641e8411588de11ac1c7853d09361d8434c4109852639f47098e270c52093c06284c5000a0584005816904ba00bc17f82f30212195c32c809501d204541908001198e354c0c289810b860e5c6698737050a0fdc035837b023e16bc090c58f025a03f208fc1910372080208ace130c520446018824e821318a41278d5101ef00c400040c185460de411191a2806305842ec803106f21d02018c161029a157424f90310146016a007c0630ba500167138e13001605a412e82931cfa0acc01780c5098a0f5417f82f31c1e13c400780ed000a04242e185cd0b9603dc018854b07661a3c4c6898b132222ac49d8083125a093c06081850bee00042a8848301d219640d68d4b05cd00c67098e0f018213140178e7d1c26389c70782ff052603141ea800b001e0bcc002810901ee09740b484f1176e074c0888659012a03a4314824f09060c846638983125a00c42fb41119aa21aec35e842f06e61584233898112f2334c5e3805881ef17342e1825d0dd20f9c3d9804d0d52082c07b81d901fe093a07bcbb70b32168c2d08593085e03dc07f86bd0e7a093a084c25d02d2383c2788e1300162edc00480c18b3a394a026c6f50d2900ae3478d650d2a1ed2004c0090be6302449389250dea1bcc5f18bc7199a33c46b282ae801315842d18a10800b09247078e1300160acc06981d307aa051408f804d06e615840a38115021204444bf898112f2242444f88ab19a62f1c45d82d51a32093c00283ab0f721ba41f3839707f61a9c24f9030800b061c12e8bc70d1e05a427885cb0bd6019444b80d7000a31ec39b8657012a1ba41f386350d4e1ddc8944005978e1a3c2e5851310e621242268187005602540c68861000a05b400480c10a520b9c20b824b00b1047e7078e1304ba2edc06983d5023e179c2e685cb00da1bd41d981850d761af4328411f8492383c709800b04ba034c1ea8123025e26344c5899111de2f8c666892d04ba05a470784f1176e034c0e9811f024217ba097c68f1aca1ed4379806c82470514709800b01a60f542f681230f4e0eac4bc86f50de62f1c6b2806c82470d5c1b083fb0bb2093a08fc25d02d2383c2788659012a03a408f80318eee00c208fc3470bdd003e12e8169176e034c0e985c7023e025400783471941003e2e381230ab2249c4928be3178e35fc0078ccd0d1e31f42a587271a9e10ba08fc5c702461564278811f0bea249c4928be3178e35fc0078ccd0d1e01942a58897085e035c35d85a112b9048e74e8cb30ac1047e2e3855909e2047c4bc892511d63334650812189d610bc218859d1036237c01f8422823f15645e38d7f001e1a3c036408b82c2022a047c1610af6023a078c6a701e2127c02d4107804e083207cc161002903363da84350bdd00be0178094818b0a4c14f8e7c817b02f405d83c4814b20c42b840a38202134c09780a5094209f2047c0451afa12bc0a4808f08a20662045c57b1e1500562b78045017e03d41ac80150252038a017c29305fe13141798e7d05660be405384ab1c4e00bc15486d50db21b5c361800b1c26056c0358321020e029c5db86b103a603142ec824f01060d84780873d03c2262c2ad897f027a083c10a821319c62fcc44f84e50a961a5c41e886f10d606342f4808b014503160ad82a90d620fdc1ff835706f61cfc6a6824f12f207845e3820b19c60d645c1800c805f12ac71382931cfa0be405382b30d620bfc26282f304ba1dc40058e13019a383c124802f02b60d64452829d064203e44bc8bc71aca321c06285c30236048c260858e81f3384c00587a507b60d5c2ec83f8805f1dc425580cd0492384c0058e7d0d62131417980f913162f8c04187a5049e0d5c01740f98ee212ac06682491c4e0bfc26282f3085603e2062c6b1072e176451387b717e6093c19086f5089a152c1b08f010e7a0784452885f111225fc0b88107113e031207cc00b08020ffc5d08255072e17643dc83930b86047c2c940cd8ee2384c255800b04ba389c1498e7d05f2029c35882ff098a0bcc0b08359053a03e44c5812107ee0e5c066412185e613143588e7d0ee2002c2558e1305260be4053816106b20bfc14e80f9131609747138121049e0eb4066412189561dc471386b11c260d5c6a6898312f225fc5d082f3098a39f4005829305f2029c0b0835905fe0a7407c898b04b20974159837b2062229426384c10642289c64382dd076a170c30985510aee15ac04c8d2701da2fc44358deb0c4a16441e280f7013620a207ccbe301061e94127835707760fda066c7b70dd21bbc1b380e8818b375c16a40bf8ade12ba059c0450d063d92058c5990231021e28482b301760b743db898d131637ac5f182730ac6333421240818a120acc6438d53131a262c2d38c2b1bd62f8c1398de9199a02ec333406b872e0eb41fb9031049d01662e685cb0f621ecc39c823b1e0a025c06b40358fde0e2c1c686db09fa2f041ac40159ea60052013c1250d120aa413f812b0269007e02284290312078a00dc65b02150066190825d1c26)) (q (ReplayFast.packedGroup 6 0x1404c83c301d102662558e2706421e6402b86e902d200a404b8035055a03b405f829280af05a40148097006a0ab42558e2701da0014017829305fe131402b83210f320264074800d017f11147948c2b127602fc29f40998f32008c70780ed1cfa0acc1558e131f56394a02bc035098a0014017805705fd00a604b8035055a12ac7138005052639f4159802f018a0bfc262809906da00a204cc7610256009c09280e9219a365435483208053001417f8095005219f404c4029806a12ac0b487610eb6025c1568e0f1c4e03b40028e7d176e0a4c37487b5131a262c6158be3201a14ec4ee80e901761c1c1908e190c4a0e1401485610ccd026600284c5005e0bfc74a87e51c2600d415487531d0205a43b08097055a383c2558e2701da39f45db82930d4e0c843128623030230ac29d8441096e02f201ac4c5000a0bfc01787ef006a0d2404a4035898a001417982ff018a09042558363006a026481883d2817f0b7c32440998bb2423204bc4ab012e0bfc262800505520a4c73e82b3005e0314179809902c6384c05f80f904820d8c1cb850321d613f4818824f010622a407b85d508b209e207cc4c505fe00bc00280970132140c02bc0570cfa025207bc4a10d4d015e154875305523a0407b80570a06275a07bce8115d61d1c35340bf855219c405f83cd0a02050204cc2ff000a00dc04c40bf8ce20f0c7f440999c4e0a4c73e800d0132093c0458e1881333864713800d01d2001426280230642025c0b480c501a60a4c1ea8099079e383a04cc0950132262c5f1834719e1026630e87991aca3d743db82db0766152c27288d910c60d1c6788981129a1a645f187991eba249c49c90d517ee11b4235843f0bee081c027849a812f0bfc2628005055239f401780c505260bcc0958689004e04941068135100a1d4c86681b5205e1f843f284fb1c4e384c03190230d520034045834d049d022e0418fe080c71a2411f877700b6056c00a40058996025403183e700020c846fb8e1304ba002c06282ff000a011414984c505e61a0c3bb8d270116354c2ce8e0f02c215ec07c8f0a81171a0c022809701160ab204bc45f1cfa0acc5db803301d201dc07c8e0e80ef187478b859d0b9a172c4bf81851f4a183449d83b307222fda031cdf71c26031417f8005008a00bc26282f300c6170c03b8599012a1ddc693859d1c1e00c40b0857b079204742c94077812a018c6fb8005005e031414982ff098a0bcc3bb8d2700ee00cc04782ac80ef1ddc11f8e1304ba1ebc005845f1cfa2edc17980e90dde18a412780770f6e0e5c0188249055a01ac0ad805b093e32f2035c3fb06f601aa03bc2b3131a262c49d8be3199a37e401d87a7084a10c416688e311be021c20487610bc206ac32440638d2237dc709825d0f5e002c002845f052639f41598bb7005e031417f84c505e601dc2978033012a03a43bb86ef1a4e1ed44c6898b12762f8c0418ccd1bf200ec2128431110e238c46f81111c1e16741d582cd0596021c3b0850b0bc206ac0be86490436018c2254087921221ac672852680ef03b403b8095000a03146fb8e1304ba39f45db802f05260bfc26282f3011e1ddc0748d270a120a5c08840779cca383c0768df71c2609740058e7d018a034c14984c507aa349c06585090b3a01dc2918e03059a32d43d38c35025d01ae2b7804508fe02fa029c55f09e21bbc32c895b12c2242449d803f125a38040508ca30bee1734029886702a900fe49d89090abe1bbc32c8e010a461d743b08da50b9a00fa002cdf709560012029cd37007e187c2b4403f9a6e190c32081ad0511001612e82ff1c4e00141f386ef01d20254335819c800b00147138e13001605a412e8e7d176e00bc062829305fe131417981090b3200fc32b8659012a03a402987771a4e169c2d2842f00d601c404b87b680d70bfc062802f0eee349c709800b02d239f45db8293098a0bcc4c589910106093c018806b0642170c2ea80ed0aaa021c18d40979c26169c005825d176e074c1ea83ad0766093c04b85c30f6a262c4c78be319a600ec31c803100021cda04bc59900d71ddc2c791290c6a06440dd80fc80a71964074865702c2384c00582f3199a1af44bf898112f230ac6698bc70f6a1edc5b285c3072e0b7412780530e6e0a1408f806b07ee015c090405389c611bc2358613013215ac29e80ec807f04242cc80c5098a00140b08e271c26002c0b4825d052639f41598bb7005e0bfc1798095007e0dc466686bd1a3a25fc4bc8c1d0472227c6158bc709c601c416a87b50f6e2d942e182dd049e184c2a88577013215ac693886b01da026c1c780310ae21894190403f818a13147138e131cfa00bc17f82f3007e262c4c7808319a6093c02980f70e65014e7098e7d1c4e00fc4c58083049e263c6698949131a0314262800b005e0a4c17f82f309ce13b404b8bb700a623e42f18e1300160a4c73e82b3005e031417f81d3098a0f5417980310b520c840008deb2356126c31c825b07a1025e0e983d506e603dc04b403f8b32031426281611c26002c73e8bb7005e0a4c17f82f30d1e1ed43db8b650b86093c08c803f09c601c4309842f0aee169c693403f8232178c5db80d303a60f5408a803e82331694164411586e603dc60e403f8c72135421787391036256c01f88ef08ee11cc28d85a880e31a3c3da80710f6d) (q (ReplayFast.packedGroup 6 0x39f412780f11c320d8415a85e3029e0a4c72780a7013e02240f786b100461664061414f8106262c45482b5075a022c0ef8d6704a904ae70c80831316233c1b082b5176e0cd409b862b073e284c03c83df036a1c0c35a40f19c320d8415a80e900c603c407683210046142430e82110bae25fc04f817102da029a078c67b0999018e3f785d512ee018c2d986d8818717542c78f3d0942153c7a8806680c71fbc2ea897702fe091a017c2a902061fbc81882f70db2057c09540079c1e389c73e8bb71c32001c31b80951cca349c2ce802f066a15144bf8985113e205c0aa81cd052501460a78d26805f38647078e651a4e16747138e7d012a001c332872507aa00dc5ad824f005e014401180ed01960ab47a485091f9e25fc4bc8983121230ac5e3892d1ee21794125822708c6002a028cc45046900be3618482800f0254732806316b6386473e8e271c1e03a4693824f0b3a001c19a841f00a215141908001001a260430e818501de25341cb85c3044205d41058495069a067c2c740079a4e383c70c859d049e042c07483d50186001c1908023001a18747a4818512fe26044bc8909127625345e38e01044209445c78d3304ca1734322802f056606ea003c24f0d86001c1bd80cd8a0603c2061cd271c1e386406584df0aa6050475780c313162f8c14c80231e91030e1498e190b3a042c0748251033a0a641908023001a12e430e8f49076607cc4bf850b0a1a24ec01740639cca386473e8e271c1e349c2ce8063066a107c028848f00020034053818501de0e5c24290210559018e6938e0f1c3216740748e7d012a0f5403180c306720a641908023001a18747a4818512fe26044bc894d178e05dc0ba82511a66099424a85c30b9a19142a585970b1e0acc46c8101040606ec02d84a70935030e1548e0f1c3216740748e7d012a19f412783c7056a0d84041851112fe26040f788a91222249c4c58187129a026c04f8bb504a2029c1948805040206847b9829302a20334190800d0c3a3b1c0dd83af0185033670786c3019a170c156854f05d62e041a240639a4e383c2a880cb0abe137c0b48329008a018c216849282df1b0c07f81330dd2357c0c6849f02dd03667638d3301b2272213dc3b91d5e415c1a68d2904860ff20dec1bd0e2a0eec1148b7e8307183c27283b30311049682b818320961952005c00b0249047e005811e810f002c0434071801601c213cc00b0d1d04be005812e8057002c0154077801601da040c00b010100260058008819b002c06640c38016030a00ccdf700310276005809c80a337dc02842758016161a139c00b0d3d09c60058272834b002c0d2426d80160c32135c00b101d097e005832284b737dc2904259801632d206bc00b01ad038600580e084ab002c325425380160d72128c00b1eb9092e005856c8387002c0e1405d80160172124c00b059d090600582b08467002c6d240919bee0242115cdf70755089e005826c823737dc08d403b801600ea0f7c00b03dd0886005873a843b002c60e421b80162ee210bc00b0901084e0058d508423002c261420d801612b2103c00b1bf1080e6fb852a83ff002c7cd41f78016302209fc00b027d07ce0058fa483db002c79c41e78016333a0f2c00b1e0907860058d4683bf002c66841dd80163aca0ecc00b199907460058eca80c3002c03041c580162d8a0ddc00b1bd506e60058c2c836b002c5f941b38016103a0d8c00b10d506be0058860834f002c46b41a3801634720cfcdf71b0906760058d648333002c5f2418d80161ed20c4c00b0f6d06066fb833e82fb37dc124417b9bee0e520bcc00b0f4505de005869a82eb002c34c417380161e920b8c00b0f5105ae26c8626804b16b43f7856502d6175430a845b0ae6057c2828459004a14b20b7c5c30b2d001e099800682db166417d416b8aca03120b1c245092d05561d1807c829f032c0a741159bee002c7098d271c1e167415680cb0292045203cc00b00f1053e6fb800b1c4e383c70982ad0b8a03b20a4cdf71c26383c2ce82ad121a03b20a3c7ef0a6d050615a82b3049e3abc149413d85520d7c1898e9b005104de00583730b4e02840f7413586e6169c0508468826704046ba819e826337dc115412b86f604aa005cdf7001504b618a831f04e20ba2095c5d907f9049650d85ef0be213d4027806c82470ef412b410d8f36372c7b98d9705760eb40864121894215f420a408f8652023a05fc003017e3dca08fc26b0d3504760008e3f064104660d08ff6822b04bc2f84111820204c2084c56708a60312083c4b10d59026627c842d013103e619a830306a6029c071c333021503660a18382818b17542a340bf82ee06c2024cd2701da14241ec8048812f165404b4099893e133a04bc6ad0e71015e33580e501b20a040b740499e56029a01ac2b707d100be5db8513078a100c4738cd70c92197422540138772071417482f1062a004a014c1ff04021a24024402784ba0f9c377848301d1001604b8035000a39940654005812e00d41568e0f0956389c17f84c5000a0aa473e802f018a0a4c1798029008a04ac3448027024a04d40838753036a1f9427184fb0016384c02b81d10019015e3da808b1322093c49690310bea051407140298052025c01a82ad0956389c07684c5000a0a4c0b480570dd202640b18707001602fc074409980ae) (ReplayFast.packedGroup 6 0xca4069859d02fa0f5401c8979178e06340c48025072e10bc03586bd06e2056c03b805d00b6078c19081871af100e609b859d0dde07640368f49084a1cbc012898d115600e432881f70b9613940d683b305c100e62e68039001100960ce805e803f04dc2ce81d30dde0f5400f895913160d0c13c80250d7a0dc44ff823900b9007e22f81370b3a1bbc5f181d900da00ec212843111be007c02f898d127634dc2f081a7010e187c00e405f84f209442a5401f808a1a0c19481d307aa017c0ce83b50c7226344c7821b1156334c0d082e30e72081405784e30322007c05940a381d209740b486591c1e13c45db8e19131a262c4c788ab17c6334c051856103b216141a18638815b0bcc091800480470dc4011404d84f20132054c1970b91028e6b38bb0809b0764036803b009a0092025c5670096031203dc23b01ae1ce2039c54b050e025a038c2870c8901b60ec803b040e10ba007c143118e247400783b680ab06647264043889a144c434881d02b2010a018c32902c200c436788a5029a0dec05140158652058400a40298ba20ec42c140158d060052012c42f0c7201c439c40078992357a000c00700020094014402d8bfe39f2014c3c307c100960038001000a405c005c10b1cfa0c1419680a6800312ac003800505e6002c73e8001014e0c14181810b066a0aa43f7809502a2040c33e81f50fde00a2000c02501da03a47138e7d1c32002c003800505b20bcc069806d06a60cd40858095064a05a422287771a4e155428481b9005a0c84000861d196225fc4bc8c2b127608445e3813f17ee0adc13b8ec6805b349c28481690aaa06e422282d90d860154488898b027e14f414c80af049e284c374870305da03dc01681b700f501b60058007000a0bcc0a340559c32020c14c824e80530ef408d400d8772087a005c025000e001470c8e7d1c1e03b400580a7060a0c0c0858335012a1ddc693859d11e208dc127400b804a386404a800b066a107c3bb80508017025401282ad01da383c0748e271cfa38640038005001605a41b6802902162d6c32e8055064200342134055849e001c00287771a4e31bc5dd816e805303a422283d501a6383c70c87771a4e14242ce8341046e070c0dc82cd0142093c1d883af00da0962005c095004a0ab470780e91c4e39f470c8007000a002c5ad824f0eee349c2ce8299064200340f582c701dd002e22f83d501a60ab47078e271c321c943bb8d270196167411b824f06c2002c381822a80230dd40088456804b001c00280291cfa03e473e8007000a0bcc0a380a7060a042c02a80250261015633e832709fe159c25d804b027a18cc17e4029812a015400382f3000a39f4053830502160c0c19a82a91c1e386411b824f0eee349c2ce80ad030e37fc01440559cfa001c002835900aa0d4c071405581923abc02a824e80c71bdc30e81bb041a08542b4404b889e0ef46f8400b8106262c4938a0b03ba002a003c4ab000d011e2278d76806f303c5ac8319015100be44f82d31cf9008e0c582d6800f001c04a8023005e093c01183c31c3239f404188a91c4e02543328037208a0a4a01bc1191ee500be0318665078600bc2d9814d0db201cc1ac402f809613fc01b804702ce00ba031c6650786018c1ac804b0b66053436c807385361d44304875280970f0c3328359009601cc0b186650db209340ea4073848a163a031c4ff0af6049c017404b8cca3114017c665033604e2011c0951cca012c19c8e191cfa389c0748d2700460cd401780ed05320c84000800d0c3a07144bf898112f208444a68bc7056e088412481d10312044c105839704620d341aa810102f500be70c8023083e0cd40748e271cfa012c00385e3012a14bc2ea80cd06420004006861d038a02c44c088cf1316253403c8189031a05d41d2816a8047399469380e91c4e39f40258007012a0a641908023001a00bc30e810b00c603b428480c302d201cc2228555065e197466e8939127e085c2e1894911320acc110853d0526082c057862d01d60de481880ab029a13f41fa40c39a4e042c03180ed0a120a64190861d0046386422f84ff0cf603c40538047004222a4488893901860a4c08f848d0876036a08fc42d085240c46af862d0202477422b40db877203c41ec853d1d9e1922061c2b302a50086284861d179a2524717874d0bca05d415b82b9096a101401040638532008c1908d270baa018c061816908f6029c32e809f007a047c427893901b633a44e480af052606841be411f813e18745e68bfd129208840ba820b092a163c2cc85b3029a148c36c84870eca32a2058cbe3129205e40588174819b1b0c09985d50b2616cc06640eb87721fbc0b083150c06147c07583fb039604a47a940f18fde058417d814d039e0d62061c5d50fde0584464856b0c2a13f40a690310bb207a2025ce271cca001c2f180951c322edc73e80e91a4e093c15a8083122224e44c5812b01e205a406180ed0a1215542228441026a012c1908023001a18745fb811f035e098c107890507823cd4217404b9a4e03b42848e191cfa020c488809501e205a42aa80e9088a31bc2e88441012a1b0c73e8d2701e205a43f78e190106262c47688a9056a03a42f187250096062437487030692042c32e8b8b07020a4c05383bd025a0d62025c04b0216054633e84cc8187349c2ea852f012a)))) (q (q (ReplayFast.packedGroup 6 0x2470c83d5003a05a432c8555088a01840f385d1000e17f419089cf00922c8449c864512920994110400781da05a412e8d270a1215540f385d100c2111432c86ef176e3864006810b00ba001c14982b303520694323854b12722f8c036400d82d2097469380ed0a1215540f385c300620034055814d00ba016c0af904680bb1b3424f855c803b39f4000825d1c4e39946938015003e03b407486ef012a002470c83d508be01742fe832100920a4c010801d0216006c12f818d031203642e8864512760a1c4ad811c809303a430e80ed0a122edc70c82b3026e38bc10881f31b2a262c4bf85a50ba2173c0c181d90849008619080011c3217f422f8d2701da142412e80e90dde178c73e8bb707aa0a4c08780a707b200840dc891112b2262c02481890c8a0794132873704b608841b9837112962424083405d88be39f4000825d1c4e39946938015003e093c076850901d21bbc04a80090bc62edc70c80530216006c01f800705260acc0d481a5026e09ac10d8621076a01744ad897f131a3ac4036825f00e50176455893b1e9e07243234007a062001c111862c807f16bc01f401d80020974074801b021639f47138e651a4e005400f824f01da1bbc0048bb71c3226344c58909113e24ec5f18cd7113a0764103803b003a10c446f803508420b443a68357014e05842454053801a053401f90310222016a01fc6cd0131007e07680e9176e386415a808306c2262c0148ea104be04144bf889f04220b4430f862101360f1200ac00104ba03a400a801b0216007c71380090672000412e86ef1c320f542ea80390bfa0c8430e84d7016224e44c58def01b100e62ec802706f235ca00ac01f1cca349c000825d01d202540048e7d1c320054053803f0bfa0c8430e809f03a614bc71386ef0bc62edc70c83d5046e0a4c2ea82b3016204dc01c81e1115224e44ac898b06e202d40c686270736136c06b863917ee22442d281ab0bc207ca01fc00d004d00e60d683b3043500ae032854b112e01b4148898119a6025a013c5d50b19005600f852f1cca389c000825d01d21bbc04a80090bc639f470c85b7002a050414981690cb2175401885fd0642187426b80b1115224e44c586fb03be189c0c6401f9cca349c713800104ba03a43778e7d1c320ddc12780830116262c149818d031216dc18985c3072e029c0b2809f007202242cc85fd003312842c7400d8d9e0302004c01f012a00040be8e0f1c4e097473e8bb71c320f547328d270b3a00241bb802701da0ab400c802f18fa003414982b3005604dc0368cb3022900be0768e190b3a0004713825d1cfa00bc22f8272801b0ee470c859d0002097473e86e90dc2090c00680a70bca241c29c400d862a00343668482804f000400483770216383c7328d27003e02547138027007d01363588482807f38642ce800104ba176c0b484f10cbe084c019c6b1090617f2013c0010dd20f9c01388a506f604042698125045209ba004ce0f1c323994693859d003e02540008e2704ba39f45db83d5006603b415680cb004a0a4c1598149013a04dc0d983b3076a04bc004825906e215e2019c01f012a19ac7078e191cca349c2ce8e271cfa065c14982b3026e00fc045824f0066029c04f81ef06ae17641a681fd06b100ce70c8e7d0002389c045824f0b3a09741ea80d3006605a4278855f009a17f47a48cb9030a260c2e685cb076624b41a5404d837a0d6201fc66b0dd233641b3904b01a1009670c8edb01ca093c374854c803f025470780011c4e097473e8e1901d21bbc01f8001003e0ddc5ad810b1c4e097407486ef02fa383c73e8e19004a029c7328d2709be167404f804d05b20acc0d4830f03de086c1ab839707f60fe469480f2809b027c7078e190b3a097400d8e270dde05f41ea8293009a09ec1ab81ee809b16743b18765038224145e68bc71756249c12881890c86052c1c140258a5e000400f837704ba03a400d810b1c4e1bbc04a8e0f1cfa2edc70c83d501a6050475782930352069410d83b50eee349c2ce8137004a08cc02985cb1d620d0c133402583521bbc012898d131624ec5f18cd7194a076401d861f003a0172012c6ef04a20094289806d11ce25fc49d83a8803f389c000825d01d21bbc04a8e0f1cfa386400f803f81da0ab419d8c7d059200be2ce80e0803f074c7078e7d1c323994693859d003e029c26f809f0072093c14a8e7d013e383c70c859d1c4e000412e80e90dde2edc1ea82b3026e00bc22f8659046600fc05185cd12b625fc026402f9c3239f4707859d0002027c15981ef06e204dc713825d01d21bbc5db805f0d7600ec65c818512fe17342e583b3121224ec017847d038238041b288e908121834324405f885e10c401288df131a242404385290a16108202ec59d0dde017435d84ef042501763778425085e10c401288df131a24ec0438d370bc100e615a836103dd007e7078e191cca349c2ce81d31c4e000412e80e90dde39f45db83d501a6050409b801f02d213c432c82330abe084c2e686bb0d7a194421785f7112624ac4928cd3178e01ea00fc3291c1e38647328d270b3a389c000825d01d21bbc0be80951cfa16dc11f82930116093c00f84a70d76016c0c2815b072e01aa00fce19176e39f4000825d1c4e383c04a80e91cca349c0a085b70526007c377808b049e08fc341845f026e) (q (ReplayFast.packedGroup 6 0xcd473e800b12fe25e44c2889f12762f1c40b818d031201e42e18397001a196400d81692042159c05380cf030e0d648328547089e45b4033400d8002000c12e86ef031a0cd41208e19083e39f429785e308ba189c05382530ec63172005ce190006107c19a8e7d000205cc2a285fd0b32175400c85d5004e0d6407e80c703262782003c0010006389c70c8bb71cfa0cd420f825d01d20254377800700130a4c24282f50432119c28c82c8800f0004713825d01d21bbc70780951c32000c20f83351cfa1ddc6938051091e1674053854508ce08ac4c083970b86334c8108db90b0a0a3c0854003800602b40034003895602540748003000e000412e8e7d1c32389c00480a7005a042c00580ed1cca349c1ec8509001e05a432c84450022093c00685fd0642273c0ff8939058e07ea008c65903721bbc15a8083042e244449c898b0c3e18846b68ea100dd003e00480a71cfa000c003802d0216002c7328d2707b2000412e8e27012a001416c845f001e093c0298020801f03a4076850903721bbc5db8e19056a020c4788911131616941258189020a16ec4bf88dd12120844672874c8017001c004802d0216001411b80e90002097471386ef000e0024016810b001605a400185e3000a0bcc73e8e19049e3994041847b11da25644c581891d420e5c1d8816504ba389c377818d0cb214bc70c86270332110c19884710d6217f420b81208017001c002804b000500260008e27012a03a40018007000a097470c8161001605a400480ed001e0ddc2458357206201742fe832122aa3532007c0e9001605a400480ed088a000412e865901a6389c3778007000a0b6473e8bb71c320f540e98e650612349c45988b90a12155403681b903ce25fc4bc85d112762f1c032864704d20622004c001000e00142db80088017000c0b080e90002097404a8007000a15ec087810b00360ddc24583572062000c27c80e90002097471386ef012a001c70c85af007e184c2fe83210b86068c0ed90ae800712ac04a8007000a000c7078e7d1c4e003c07680250015003e04a80030002001c0028197021600b4004ceaf06ed000e25580e91c1e000412e8e191c4e025437787771a4e000c07682ad005e31f2001ce0f1c321ddc693859d0002097471386ef1cfa0f54004800f049e05a40418361000613c432c823312b2262c02c8466801f383c70c87771a4e1674000825d1c4e1bbc003800505e639f45db8009049e0ddc1e382b501060d842db897f1302249c4c58467014e137c484894d02963a8412883970b763804289816511b2011c03184a10641002600380051d5e00b411b810a800f12ac04a80070002389c12e8e7d176e386400a832107ce007419c800f01da00ac0858e651a4e142400881690aaa018400482b3034a007c09b85d100610026713801102d2003c07680011cca349c284825d0aaa0184015810b0cbe00240038095002a0f9c00e8339064238642fe85e31cfa2edc1ea8293065a029c04f803d00521744009898d1316263c484889f18562f8c6698f35004601d410384248027289c32281e504d21cd423c81f080233994693802b0216003c0768007012a0004713801507ce007419c832104ba39f470c80130ba2173c00882930566069409b8030802319a41dc832d0022071c0fe84bc80230ee433484f70021004e00780ed1cca349c284802b000e02540008e27002a0f9c00e83390642097473e8bb71c32321c6a9898d1316169c2d288ab17c607646ad842508620d5c42c801305260acc00f8271037614742b480bb011a0b8c09d80fa802719a408f862d12de07f40098d710c6900ae00780ed0012001c04a80011c4e00541f3801d06720c8470c85fd04ba39f45db8edb05260acc3bb8d270a1204dc01581690aaa018400f85d1006209e41d9898d131606144558c2b03762f8c13885a503b2024a018c50905662edc70c854b10b601b407d897f130a06ec0d88625017a0292015ce190566349c09b81d301da18dc2f18bb707aa117c04780a707b2027c05c81e106e2007c2e885cf0056263442888ab016e010a015cbb71c3209e40c1802b1286198200fcd530b4a0202007c009000e02540008e27002a0f9c00e8339064238642fe85e304ba39f45db852f021217540b4801f0216197c00782b3034a1ddc6938137006200e44c5898f17c625240588cd303b200ec663826d0c4a1cd421b83508073289c1da862703323c9410e821312b20dc42d28949016210dc1368625045900c66438d5303f2262c2cc85a505162524058858f086e189424a888f0911003e08481690cbe14bc19c85e3176e38641ea829301521ddc053847b1a4e027c01e8029001e26344c5885117c6037c06e820700da3a8a007c65f144e050c007806d12fe26044778cd300aa01c439a4029990e354c0fc898d0b4e16941458851085e399c06f401f8baa19ac0c78455045e115c1ac819123ad00760008e271cfa38641bb824f0116075c1494015812a001c00a848300ba40c408888a4802b00540768095000e18dc0008e2704ba39f470c8377049e074c15a80831152262c0148ea104be0194226887d10be075c149807f1b2e02fc0868533036222fa00ac095000e00242f180011c4e39f470c852f00720ddc1278197029e0a4a003ce7d000209747138e651a4e005400f824f01da142407486ef012a) (ReplayFast.packedGroup 5 0x2e00480ed0f5e000412e8003066a39f45db8e19000e18dc14984850432098444f88ab00fa0e8446788cd17c62f1c0e2854503b2097c120800a802302543d780090002000c70c83351cfa001c006801106ee00544c58be3009a071200ac003066a386400487af012a0034008800106ee1ddc693825d02160a3c73e80ed176e092412f82410a9601b44c288171b6a0e5c003801388ea003e7cb8358801b001c076800104ba000c19a8e7d176e38643358c0f0dd200dc3bb8d2707b21424006891118562f8c4c6806d001d00263d7800104ba000c19a8e7d176e3864003863700120a4c24282b30432098444f88ab02aa233c4668be3178e07142a281d9048206d40ef800b8d76045c13340098002097470c8003066a39f404a801302160a3c00a824f0016233c6da839700110056000825d00060cd473e8e1901061622009c00700021ebc072847500ad0026001800700120cdc12b40119c32000c00083e704e9002e00183351cfa38645f187770a8a349c005859d1c1d003607281bf16b22e0421d8f6e801302142de4007895600040018e19176e39f419a841f04ba03a471380950dde0024713800104ba03a4377809500060cd473e8007001a0bcc1a983030216029c732801301da004432b865902d201142bd80e7002a25e45e38a130312093c1cb809101ea057402d8195041201a421e40159c32000c19a8d27083e000412e8e7d176e05cc03686b10bfa003c4c58083049e089407f4011802603b47328d27001a389c000825d01d21bbc00183351cfa2edc70c80070bc6005c008897f130225e44848cd3178e0904771818904be0f5c27285950e7223f421280410b4e028464940139cfa000c19a800d0606029c22e8006801b389c000825d01d21bbc70c80950006107c19a8e7d176e001c2f18e651a4e04ac127800d01da004c32b86590cb6006c0b4801512fe26044bc89851212227c6698bc7102e0904771818904be003c1cb84e50122218c47e8019094e013c2d285e5014e055c02283190af60f8c07a828502ba035410440198082006435e828d0e6d0066438842f1b52028411e40159c4e03a473e80031a4e000412e86ef1c320cd420f8bb702e6076401d806d0d6217f4398872f001e32f44c88993092a205c6da861b0892173c270401381da389c000825d01d21bbc70c8003083e0cd473e8bb7002225fc4bc889f12762f1c44e82411dc6097c289803504220b44310809b0ad1004670c8003066a03a4000825d1c4e005c07686ef083e39f45db81ed007601b4218800f131a227c49d889d006a0844310863c801f0904771825f0a950036693800104ba1bbc70c8003083e))) (q (ReplayFast.packedGroup 2 0x2c0088095001a1ddc0288d2704ba042c32f828f06ee03b473e8bb70492097c120854b00da261440b8db507c60e5c0a280010006097473e8bb71c320cd4120824904be152c036898119a625fc484847d1202178c3d78181000e003c0c685c3002617f439b84e3008218642a884b0801f0004374800f07cd) (q (ReplayFast.packedGroup 1 0x15fc2558e27001a0252000c4cb0002386400183351cfa001c3d78009012a002c0068377001e262c5f180330389003e00183351c32107c00487af0002) (ReplayFast.packedGroup 0 0x2543bc8003000e39f419a8001000a0d4c181810b014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h45 h50 h58 h59 h60 h64 h79 h103 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,Z3978,Z999,Z999⟩,Z1639,Z2470⟩,⟨⟨(R u1 Z376 1),Z3510,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4059,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1833,Z2688⟩,⟨⟨Z616,Z3696,Z616,Z616⟩,⟨Z1386,Z4124,Z1386,Z1386⟩,(R Z2059 u103 103),Z2823⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2270,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1035,(R Z4001 u50 50),Z1035,Z1035⟩,(R Z1716 u50 50),(R u57 Z2503 57)⟩,⟨⟨Z440,Z3568,Z440,Z440⟩,⟨Z1198,Z4075,Z1198,Z1198⟩,Z1895,Z2726⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1414,Z4141,Z1414,Z1414⟩,(R Z2138 u58 58),(R Z2857 u103 103)⟩,⟨⟨Z898,Z3913,Z898,Z898⟩,Z1540,Z2343,Z3178⟩⟩,⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨(R u6 Z1077 6),(R Z4025 u50 50),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,(R Z2615 u59 59)⟩,⟨⟨Z496,Z3596,Z496,Z496⟩,⟨(R u57 Z1235 57),Z4091,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R Z2779 u50 50)⟩,⟨⟨(R u7 Z704 7),Z3792,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1451,Z4157,Z1451,Z1451⟩,(R Z2196 u59 59),Z2890⟩,⟨⟨Z935,(R Z3933 u60 60),Z935,Z935⟩,Z1567,Z2381,Z3247⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3452,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),Z4042,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨Z561,Z3641,Z561,Z561⟩,⟨(R Z1344 u59 59),Z4108,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1979,Z2801⟩,⟨⟨Z784,Z3831,Z784,Z784⟩,Z1488,Z2236,(R u57 Z2926 57)⟩,⟨⟨Z962,Z3956,Z962,Z962⟩,(R Z1611 u64 64),(R (R Z2434 u79 79) u103 103),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,Z3984,Z1003,Z1003⟩,(R u1 Z1655 1),Z2475⟩,⟨⟨(R u1 Z383 1),Z3519,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1172,Z4063,Z1172,Z1172⟩,Z1841,Z2692⟩,⟨⟨(R u6 Z635 6),Z3710,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1400 u60 60),Z4128,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u57 Z2067 57),Z2834⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1519,Z2306,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3380,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1045,(R Z4009 u60 60),Z1045,Z1045⟩,Z1722,(R u122 Z2578 122)⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨Z1207,Z4079,Z1207,Z1207⟩,(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3760,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1418,Z4145,Z1418,Z1418⟩,(R Z2143 u58 58),Z2862⟩,⟨⟨Z907,Z3918,Z907,Z907⟩,Z1545,(R Z2351 u45 45),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z189,Z3425,Z189,Z189⟩,⟨(R u70 Z1093 70),(R Z4029 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R Z2620 u59 59)⟩,⟨⟨Z510,Z3610,Z510,Z510⟩,⟨Z1274,(R Z4095 u50 50),Z1274,Z1274⟩,(R u70 Z1949 70),Z2783⟩,⟨⟨Z745,Z3803,Z745,Z745⟩,⟨Z1462,Z4161,Z1462,Z1462⟩,(R (R Z2219 u105 105) u123 123),Z2896⟩,⟨⟨Z945,Z3938,Z945,Z945⟩,Z1575,Z2389,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103),Z3472,(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103)⟩,⟨(R u7 Z1127 7),Z4046,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1804,Z2676⟩,⟨⟨Z570,Z3651,Z570,Z570⟩,⟨(R (R Z1370 u89 89) u123 123),Z4112,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2019,Z2806⟩,⟨⟨(R Z790 u79 79),Z3837,(R Z790 u79 79),(R Z790 u79 79)⟩,Z1493,Z2255,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z969,Z3960,Z969,Z969⟩,Z1619,Z2440,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1015,Z3989,Z1015,Z1015⟩,(R u65 Z1673 65),Z2482⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1184,Z4067,Z1184,Z1184⟩,Z1850,Z2700⟩,⟨⟨(R u6 Z644 6),Z3718,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1405,(R Z4132 u45 45),Z1405,Z1405⟩,(R u57 Z2080 57),Z2841⟩,⟨⟨Z875,Z3885,Z875,Z875⟩,Z1530,(R Z2324 u105 105),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1741,(R u122 Z2584 122)⟩,⟨⟨Z477,Z3579,Z477,Z477⟩,⟨Z1215,(R Z4083 u50 50),Z1215,Z1215⟩,(R u6 Z1920 6),Z2753⟩,⟨⟨(R u7 Z688 7),Z3765,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1422,(R Z4149 u50 50),Z1422,Z1422⟩,Z2181,Z2872⟩,⟨⟨Z921,Z3924,Z921,Z921⟩,Z1550,Z2358,Z3227⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3434,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),Z4033,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,(R Z2643 u113 113)⟩,⟨⟨(R Z526 u79 79),Z3616,(R Z526 u79 79),(R Z526 u79 79)⟩,⟨(R Z1292 u58 58),(R Z4099 u60 60),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),Z2787⟩,⟨⟨Z755,Z3817,Z755,Z755⟩,⟨(R Z1478 u125 125),(R Z4165 u60 60),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2223,Z2907⟩,⟨⟨Z950,Z3946,Z950,Z950⟩,(R Z1585 u79 79),Z2401,Z3291⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1820,Z2680⟩,⟨⟨Z577,Z3656,Z577,Z577⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4116 u50 50),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2028,Z2812⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2259,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z976,(R Z3966 u50 50),Z976,Z976⟩,Z1626,(R Z2458 u64 64),Z3311⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1694,Z2486⟩,⟨⟨Z424,Z3553,Z424,Z424⟩,⟨Z1191,Z4071,Z1191,Z1191⟩,Z1864,Z2721⟩,⟨⟨Z656,Z3724,Z656,Z656⟩,⟨Z1409,(R (R Z4137 u45 45) u60 60),Z1409,Z1409⟩,Z2124,Z2850⟩,⟨⟨Z892,Z3906,Z892,Z892⟩,Z1535,Z2329,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3408,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1069 6),Z4020,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,Z2595⟩,⟨⟨Z484,Z3586,Z484,Z484⟩,⟨(R u57 Z1226 57),(R Z4087 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),Z2762⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4153,Z1428,Z1428⟩,Z2192,(R Z2884 u64 64)⟩,⟨⟨Z928,Z3928,Z928,Z928⟩,Z1561,Z2363,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,(R Z1795 u103 103),Z2653⟩,⟨⟨Z550,Z3623,Z550,Z550⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R u7 Z1973 7),Z2792⟩,⟨⟨Z763,Z3827,Z763,Z763⟩,Z1482,Z2228,Z2911⟩,⟨⟨Z955,Z3951,Z955,Z955⟩,Z1593,Z2411,Z3295⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4055,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1825,Z2684⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3670,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1378,(R Z4120 u60 60),Z1378,Z1378⟩,Z2048,Z2818⟩,⟨⟨(R u1 Z809 1),Z3873,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,Z2266,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z992,Z3972,Z992,Z992⟩,Z1635,Z2463,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1000,Z3979,Z1000,Z1000⟩,(R u1 Z1644 1),Z2472⟩,⟨⟨(R u1 Z377 1),Z3512,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,(R Z4060 u60 60),Z1158,Z1158⟩,Z1834,Z2689⟩,⟨⟨Z625,Z3703,Z625,Z625⟩,⟨Z1387,(R Z4125 u50 50),Z1387,Z1387⟩,(R Z2060 u103 103),Z2824⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2273,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,(R Z4002 u50 50),Z1039,Z1039⟩,(R Z1718 u50 50),(R u57 Z2505 57)⟩,⟨⟨Z443,Z3569,Z443,Z443⟩,⟨Z1200,Z4076,Z1200,Z1200⟩,(R (R Z1900 u69 69) u103 103),Z2729⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1415,Z4142,Z1415,Z1415⟩,(R Z2140 u58 58),(R Z2858 u103 103)⟩,⟨⟨Z902,Z3914,Z902,Z902⟩,Z1541,Z2345,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3417,Z164,Z164⟩,⟨(R u70 Z1086 70),Z4026,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,(R Z2616 u59 59)⟩,⟨⟨Z500,Z3602,Z500,Z500⟩,⟨Z1237,Z4092,Z1237,Z1237⟩,(R u70 Z1944 70),Z2780⟩,⟨⟨(R u7 Z706 7),Z3793,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1452,Z4158,Z1452,Z1452⟩,Z2203,Z2891⟩,⟨⟨Z937,(R Z3934 u60 60),Z937,Z937⟩,Z1569,Z2382,Z3257⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1122 7),Z4043,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1801,(R (R Z2673 u50 50) u60 60)⟩,⟨⟨Z562,Z3642,Z562,Z562⟩,⟨(R Z1345 u59 59),Z4109,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2011,Z2803⟩,⟨⟨(R Z786 u79 79),Z3832,(R Z786 u79 79),(R Z786 u79 79)⟩,Z1490,Z2238,(R u57 Z2927 57)⟩,⟨⟨Z964,Z3957,Z964,Z964⟩,(R Z1613 u64 64),Z2435,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1004,Z3985,Z1004,Z1004⟩,(R u1 Z1656 1),Z2476⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1176,Z4064,Z1176,Z1176⟩,Z1846,Z2693⟩,⟨⟨(R u6 Z638 6),Z3712,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1402,(R Z4129 u60 60),Z1402,Z1402⟩,(R u57 Z2072 57),Z2836⟩,⟨⟨Z856,Z3882,Z856,Z856⟩,Z1522,Z2311,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1048,(R Z4010 u60 60),Z1048,Z1048⟩,Z1725,(R u122 Z2581 122)⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨Z1210,Z4080,Z1210,Z1210⟩,(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3761,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1419,Z4146,Z1419,Z1419⟩,(R u122 Z2160 122),Z2863⟩,⟨⟨Z913,Z3919,Z913,Z913⟩,Z1546,(R Z2353 u45 45),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z190,Z3427,Z190,Z190⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,Z2630⟩,⟨⟨Z516,Z3613,Z516,Z516⟩,⟨Z1280,Z4096,Z1280,Z1280⟩,(R u70 Z1950 70),Z2784⟩,⟨⟨Z746,Z3805,Z746,Z746⟩,⟨Z1468,(R Z4162 u60 60),Z1468,Z1468⟩,(R (R Z2220 u105 105) u123 123),Z2902⟩,⟨⟨Z947,Z3943,Z947,Z947⟩,Z1578,Z2390,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3477,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4047,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1805,Z2677⟩,⟨⟨Z574,Z3652,Z574,Z574⟩,⟨(R (R Z1371 u89 89) u123 123),Z4113,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2022,Z2807⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,Z1494,Z2256,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z972,Z3963,Z972,Z972⟩,Z1620,Z2442,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z3991,Z1019,Z1019⟩,(R u65 Z1679 65),Z2483⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1186,(R Z4068 u45 45),Z1186,Z1186⟩,Z1851,Z2701⟩,⟨⟨(R u6 Z647 6),Z3719,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1406,(R (R Z4133 u45 45) u50 50),Z1406,Z1406⟩,(R Z2086 u45 45),Z2843⟩,⟨⟨Z878,Z3886,Z878,Z878⟩,Z1532,(R (R Z2325 u105 105) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,Z2586⟩,⟨⟨Z478,Z3582,Z478,Z478⟩,⟨(R u57 Z1220 57),Z4084,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1921 6),Z2755⟩,⟨⟨(R u7 Z691 7),Z3767,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1423,(R (R Z4150 u50 50) u60 60),Z1423,Z1423⟩,Z2183,(R Z2880 u64 64)⟩,⟨⟨Z924,(R Z3925 u50 50),Z924,Z924⟩,Z1552,Z2359,Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3436,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z3617,Z527,Z527⟩,⟨(R Z1293 u58 58),Z4100,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2788⟩,⟨⟨Z758,Z3823,Z758,Z758⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4166 u60 60),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2224,Z2908⟩,⟨⟨Z951,Z3948,Z951,Z951⟩,(R Z1586 u79 79),(R Z2404 u45 45),Z3292⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4051,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1822,Z2681⟩,⟨⟨Z578,Z3658,Z578,Z578⟩,⟨Z1375,Z4117,Z1375,Z1375⟩,Z2033,Z2814⟩,⟨⟨(R u1 Z804 1),Z3861,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2260,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z977,Z3968,Z977,Z977⟩,Z1627,(R Z2459 u64 64),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1028 u5 5),Z3996,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1695,Z2487⟩,⟨⟨Z431,Z3563,Z431,Z431⟩,⟨Z1193,Z4072,Z1193,Z1193⟩,(R (R Z1874 u5 5) u45 45),Z2722⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1410,(R Z4138 u45 45),Z1410,Z1410⟩,Z2128,(R Z2853 u103 103)⟩,⟨⟨Z895,Z3908,Z895,Z895⟩,Z1536,Z2340,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z141,Z3410,Z141,Z141⟩,⟨(R u6 Z1073 6),Z4021,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2597⟩,⟨⟨Z490,Z3589,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4088,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2767⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1430,Z4154,Z1430,Z1430⟩,(R Z2193 u59 59),(R Z2885 u64 64)⟩,⟨⟨Z929,Z3930,Z929,Z929⟩,Z1562,Z2365,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1113 7),Z4038,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1797 u103 103),Z2654⟩,⟨⟨Z551,Z3632,Z551,Z551⟩,⟨Z1327,Z4105,Z1327,Z1327⟩,(R u7 Z1976 7),Z2793⟩,⟨⟨Z777,Z3828,Z777,Z777⟩,Z1485,Z2230,(R u57 Z2923 57)⟩,⟨⟨Z956,Z3952,Z956,Z956⟩,Z1595,Z2414,Z3296⟩⟩,⟨⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u71 Z1152 71),(R Z4056 u50 50),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2685⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3686,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1380,Z4121,Z1380,Z1380⟩,Z2049,Z2819⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,Z2267,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z994,(R Z3973 u60 60),Z994,Z994⟩,Z1636,Z2467,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z3980,Z1001,Z1001⟩,(R u1 Z1647 1),Z2473⟩,⟨⟨(R u1 Z379 1),Z3515,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,Z1837,Z2690⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3707,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,⟨Z1389,Z4126,Z1389,Z1389⟩,(R Z2061 u103 103),Z2829⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3879,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,Z2275,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3376,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1720,(R u57 Z2506 57)⟩,⟨⟨Z448,Z3570,Z448,Z448⟩,⟨Z1202,Z4077,Z1202,Z1202⟩,(R (R Z1901 u69 69) u103 103),Z2736⟩,⟨⟨(R u70 Z673 70),Z3758,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1416,Z4143,Z1416,Z1416⟩,(R Z2141 u58 58),Z2859⟩,⟨⟨Z903,Z3916,Z903,Z903⟩,Z1543,Z2346,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3422,Z187,Z187⟩,⟨(R u70 Z1089 70),Z4027,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,(R Z2618 u59 59)⟩,⟨⟨Z503,Z3606,Z503,Z503⟩,⟨Z1269,(R Z4093 u45 45),Z1269,Z1269⟩,(R u70 Z1946 70),Z2781⟩,⟨⟨Z739,Z3795,Z739,Z739⟩,⟨Z1453,(R Z4159 u60 60),Z1453,Z1453⟩,Z2214,Z2892⟩,⟨⟨Z939,Z3935,Z939,Z939⟩,Z1571,Z2387,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),Z4044,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1802,Z2674⟩,⟨⟨Z563,Z3644,Z563,Z563⟩,⟨(R Z1346 u59 59),(R Z4110 u60 60),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2016,Z2804⟩,⟨⟨(R Z787 u79 79),Z3833,(R Z787 u79 79),(R Z787 u79 79)⟩,Z1491,Z2250,(R u57 Z2928 57)⟩,⟨⟨Z965,Z3958,Z965,Z965⟩,Z1615,Z2437,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z3986,Z1009,Z1009⟩,Z1661,Z2479⟩,⟨⟨Z391,Z3522,Z391,Z391⟩,⟨Z1178,Z4065,Z1178,Z1178⟩,Z1848,Z2696⟩,⟨⟨(R u6 Z641 6),Z3713,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1403,Z4130,Z1403,Z1403⟩,(R u57 Z2074 57),Z2837⟩,⟨⟨(R Z868 u50 50),Z3883,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1523,Z2317,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,(R u122 Z2582 122)⟩,⟨⟨Z473,Z3577,Z473,Z473⟩,⟨Z1212,(R Z4081 u45 45),Z1212,Z1212⟩,(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,(R Z4147 u50 50),Z1420,Z1420⟩,(R Z2165 u105 105),Z2865⟩,⟨⟨Z916,Z3920,Z916,Z916⟩,Z1547,Z2356,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3432,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z521 u79 79),Z3614,(R Z521 u79 79),(R Z521 u79 79)⟩,⟨Z1281,Z4097,Z1281,Z1281⟩,(R u70 Z1951 70),Z2785⟩,⟨⟨Z749,Z3806,Z749,Z749⟩,⟨(R (R Z1476 u89 89) u125 125),Z4163,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2221 u123 123),Z2904⟩,⟨⟨Z948,Z3944,Z948,Z948⟩,(R Z1581 u79 79),Z2392,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3479,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4048,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1807,Z2678⟩,⟨⟨Z575,Z3653,Z575,Z575⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4114 u45 45),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2023,Z2808⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,Z2257,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z973,Z3964,Z973,Z973⟩,Z1624,Z2448,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,(R (R Z1687 u105 105) u113 113),Z2484⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3547,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1187,Z4069,Z1187,Z1187⟩,Z1852,Z2707⟩,⟨⟨(R u6 Z648 6),Z3721,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1407,(R Z4135 u45 45),Z1407,Z1407⟩,Z2117,Z2845⟩,⟨⟨Z884,Z3903,Z884,Z884⟩,Z1533,(R (R Z2327 u105 105) u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,(R Z2590 u113 113)⟩,⟨⟨Z480,Z3583,Z480,Z480⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),Z2756⟩,⟨⟨(R u7 Z694 7),Z3769,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1425,(R Z4151 u50 50),Z1425,Z1425⟩,Z2188,(R Z2881 u64 64)⟩,⟨⟨Z925,(R Z3926 u50 50),Z925,Z925⟩,Z1553,Z2360,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1103 70),Z4035,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z528,Z3619,Z528,Z528⟩,⟨(R Z1294 u58 58),Z4101,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2790⟩,⟨⟨Z760,Z3824,Z760,Z760⟩,⟨(R (R Z1480 u89 89) u125 125),Z4167,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2225,Z2909⟩,⟨⟨Z952,Z3949,Z952,Z952⟩,Z1587,(R Z2406 u45 45),Z3293⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4052,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1823,Z2682⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,⟨Z1376,Z4118,Z1376,Z1376⟩,Z2034,Z2815⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,Z2261,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z978,Z3970,Z978,Z978⟩,Z1629,(R Z2460 u64 64),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1032,Z3999,Z1032,Z1032⟩,Z1698,(R u57 Z2499 57)⟩,⟨⟨Z433,Z3564,Z433,Z433⟩,⟨Z1194,Z4073,Z1194,Z1194⟩,Z1883,Z2723⟩,⟨⟨(R u70 Z664 70),Z3752,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1411,(R Z4139 u45 45),Z1411,Z1411⟩,Z2130,(R Z2855 u103 103)⟩,⟨⟨Z896,Z3910,Z896,Z896⟩,Z1537,Z2341,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2606⟩,⟨⟨Z493,Z3591,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4089,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2768⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1433,(R Z4155 u60 60),Z1433,Z1433⟩,(R Z2194 u59 59),Z2886⟩,⟨⟨Z931,Z3931,Z931,Z931⟩,Z1564,Z2369,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3445,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1116 7),Z4040,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1798 u103 103),Z2657⟩,⟨⟨Z552,Z3633,Z552,Z552⟩,⟨Z1328,(R Z4106 u50 50),Z1328,Z1328⟩,(R u7 Z1977 7),Z2794⟩,⟨⟨Z778,Z3829,Z778,Z778⟩,Z1486,Z2232,(R u57 Z2924 57)⟩,⟨⟨Z958,Z3953,Z958,Z958⟩,(R Z1609 u64 64),Z2420,Z3297⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2686⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3689,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1381,Z4122,Z1381,Z1381⟩,Z2051,Z2820⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,Z1511,Z2268,(R u122 Z2998 122)⟩,⟨⟨Z996,(R Z3974 u60 60),Z996,Z996⟩,Z1637,Z2468,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z3981,Z1002,Z1002⟩,(R u1 Z1650 1),Z2474⟩,⟨⟨(R u1 Z382 1),Z3517,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1170,Z4062,Z1170,Z1170⟩,Z1839,Z2691⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,⟨Z1392,Z4127,Z1392,Z1392⟩,(R Z2062 u103 103),Z2833⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1518,Z2304,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3378,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1043,Z4007,Z1043,Z1043⟩,Z1721,(R Z2511 u50 50)⟩,⟨⟨Z450,Z3572,Z450,Z450⟩,⟨Z1204,Z4078,Z1204,Z1204⟩,Z1905,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3759,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1417,(R Z4144 u60 60),Z1417,Z1417⟩,(R Z2142 u58 58),Z2860⟩,⟨⟨Z905,Z3917,Z905,Z905⟩,Z1544,Z2348,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3424,Z188,Z188⟩,⟨(R u70 Z1091 70),Z4028,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,(R Z2619 u59 59)⟩,⟨⟨Z504,Z3608,Z504,Z504⟩,⟨Z1270,Z4094,Z1270,Z1270⟩,(R u70 Z1947 70),Z2782⟩,⟨⟨Z743,Z3801,Z743,Z743⟩,⟨Z1454,Z4160,Z1454,Z1454⟩,(R (R Z2217 u105 105) u123 123),Z2893⟩,⟨⟨Z942,Z3936,Z942,Z942⟩,Z1573,Z2388,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3471,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),(R Z4045 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2675⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,⟨(R Z1348 u59 59),Z4111,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2017,Z2805⟩,⟨⟨(R Z789 u79 79),Z3835,(R Z789 u79 79),(R Z789 u79 79)⟩,Z1492,Z2254,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z966,Z3959,Z966,Z966⟩,Z1617,Z2439,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z3987,Z1013,Z1013⟩,(R u65 Z1670 65),Z2480⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1181,Z4066,Z1181,Z1181⟩,Z1849,Z2698⟩,⟨⟨(R u6 Z642 6),Z3716,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1404,Z4131,Z1404,Z1404⟩,(R u57 Z2078 57),Z2839⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,Z1529,(R (R Z2323 u105 105) u125 125),Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1053 u69 69),Z4015,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,Z2583⟩,⟨⟨Z474,Z3578,Z474,Z474⟩,⟨Z1213,Z4082,Z1213,Z1213⟩,(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,⟨Z1421,(R Z4148 u50 50),Z1421,Z1421⟩,Z2170,Z2871⟩,⟨⟨Z919,Z3923,Z919,Z919⟩,Z1549,Z2357,Z3211⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3433,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z522 u79 79),Z3615,(R Z522 u79 79),(R Z522 u79 79)⟩,⟨(R Z1291 u58 58),Z4098,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2786⟩,⟨⟨Z752,Z3816,Z752,Z752⟩,⟨(R (R Z1477 u89 89) u125 125),Z4164,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2222 u105 105) u123 123),Z2906⟩,⟨⟨Z949,Z3945,Z949,Z949⟩,(R Z1584 u79 79),Z2399,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1816,Z2679⟩,⟨⟨Z576,Z3654,Z576,Z576⟩,⟨(R Z1373 u123 123),Z4115,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2025,Z2811⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,Z2258,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z974,(R Z3965 u50 50),Z974,Z974⟩,Z1625,(R Z2456 u64 64),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2485⟩,⟨⟨Z421,Z3550,Z421,Z421⟩,⟨Z1189,(R Z4070 u50 50),Z1189,Z1189⟩,Z1858,Z2713⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1408,(R Z4136 u45 45),Z1408,Z1408⟩,Z2121,Z2847⟩,⟨⟨Z886,Z3904,Z886,Z886⟩,Z1534,(R (R Z2328 u105 105) u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3403,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1067 6),Z4019,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2594⟩,⟨⟨Z481,Z3585,Z481,Z481⟩,⟨(R u57 Z1225 57),Z4086,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2761⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1427,(R Z4152 u50 50),Z1427,Z1427⟩,(R Z2191 u59 59),(R Z2883 u64 64)⟩,⟨⟨Z926,Z3927,Z926,Z926⟩,Z1555,Z2362,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,(R Z1794 u103 103),Z2647⟩,⟨⟨Z530,Z3620,Z530,Z530⟩,⟨(R Z1295 u58 58),Z4102,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2791⟩,⟨⟨Z761,Z3826,Z761,Z761⟩,Z1481,Z2227,Z2910⟩,⟨⟨Z953,Z3950,Z953,Z953⟩,Z1592,Z2409,Z3294⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4053,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1824,Z2683⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,⟨Z1377,Z4119,Z1377,Z1377⟩,Z2035,Z2817⟩,⟨⟨(R u1 Z808 1),Z3868,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2262,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z991,Z3971,Z991,Z991⟩,Z1634,(R Z2461 u64 64),Z3314⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1034,Z4000,Z1034,Z1034⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨Z437,Z3566,Z437,Z437⟩,⟨Z1196,(R Z4074 u60 60),Z1196,Z1196⟩,Z1886,Z2724⟩,⟨⟨(R u70 Z667 70),Z3754,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1412,(R Z4140 u50 50),Z1412,Z1412⟩,Z2135,(R Z2856 u103 103)⟩,⟨⟨Z897,Z3912,Z897,Z897⟩,Z1538,Z2342,Z3158⟩⟩,⟨⟨⟨Z162,Z3413,Z162,Z162⟩,⟨(R u6 Z1076 6),Z4024,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2607⟩,⟨⟨Z495,Z3593,Z495,Z495⟩,⟨(R u57 Z1234 57),Z4090,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R Z2776 u50 50)⟩,⟨⟨(R u7 Z703 7),Z3791,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1450,Z4156,Z1450,Z1450⟩,(R Z2195 u59 59),Z2887⟩,⟨⟨Z933,Z3932,Z933,Z933⟩,Z1565,Z2380,Z3246⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),(R Z4041 u50 50),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,Z2666⟩,⟨⟨Z553,Z3635,Z553,Z553⟩,⟨Z1330,Z4107,Z1330,Z1330⟩,(R u7 Z1978 7),Z2800⟩,⟨⟨Z781,Z3830,Z781,Z781⟩,Z1487,Z2234,(R u57 Z2925 57)⟩,⟨⟨Z960,Z3954,Z960,Z960⟩,(R Z1610 u64 64),(R (R Z2433 u79 79) u103 103),Z3298⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3509,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4058,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,Z2687⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,⟨Z1383,(R Z4123 u45 45),Z1383,Z1383⟩,Z2054,Z2821⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2269,(R u122 Z3089 122)⟩,⟨⟨Z998,Z3976,Z998,Z998⟩,Z1638,Z2469,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
