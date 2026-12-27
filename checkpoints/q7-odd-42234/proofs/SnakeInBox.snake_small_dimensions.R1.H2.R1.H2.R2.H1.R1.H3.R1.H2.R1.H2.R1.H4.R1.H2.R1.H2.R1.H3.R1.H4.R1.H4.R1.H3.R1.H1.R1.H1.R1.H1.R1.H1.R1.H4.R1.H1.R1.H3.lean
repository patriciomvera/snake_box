import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2473867 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127639725) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 3539285) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860085) (lf 128657222615126) (lf 68723570860085) (lf 68723570860085)) (lf 1744981)) (node (node (lf 1433745) (lf 9445818464107209818288) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 3408255) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 14698586269)) (node (node (lf 2080563219) (lf 3326211) (lf 2080563219) (lf 2080563219)) (node (lf 11745452199) (lf 15704342535) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3162411) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820838) (lf 15436415016) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15906480331) (lf 132506789388457))) (node (node (node (lf 73733) (lf 62129856929839) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665325) (lf 138553498501216) (lf 103916399665325) (lf 103916399665325)) (lf 1540278906820018198)) (node (node (lf 1450129) (lf 8121024568) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 12885426181) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 10330428896601853558792) (lf 3326221) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91880723694654925561987088) (lf 12885426193) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729796874309) (lf 59930430971973)) (node (node (lf 6375612447) (lf 3522869) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 136351522422836) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 61030211084331))) (node (node (node (lf 1122313) (lf 1080995317645164718) (lf 1122313) (lf 1122313)) (node (lf 25841275035683) (lf 3441003) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808193998979228) (lf 123709622493385)) (node (node (lf 1220629) (lf 141304224653501) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 15704563818) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497287824) (lf 15704342545) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560226109437932765320) (lf 129757741613220)) (node (node (lf 14966841503) (lf 3506497) (lf 14966841503) (lf 14966841503)) (node (lf 106115288604825) (lf 117660629778496) (lf 106115288604825) (lf 106115288604825)) (lf 62127843434569) (lf 130857723322570))) (node (node (node (lf 1286289) (lf 132507192074449) (lf 1286289) (lf 1286289)) (node (lf 31339370061863) (lf 3473779) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405471) (lf 50033349713947)) (node (node (lf 99516339626131) (lf 141303956250849) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 12885426183) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 193520556818464)) (node (node (lf 120407060603027) (lf 3326241) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 123155503644696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 106113677893785) (lf 3244363) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559979) (lf 131954818023496) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353741) (lf 62129722662989)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104396091597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3473751) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977629) (lf 123159932829786) (lf 35738221977629) (lf 35738221977629)) (lf 1531270608053633044)) (node (node (lf 1695879) (lf 811059) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3539327) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 16980386005)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 16643981319) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 12684861595) (lf 3522861) (lf 12684861595) (lf 12684861595)) (node (lf 1396149972701069334) (lf 138549740404776) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1679557) (lf 136905372803273))) (node (node (node (lf 1122437) (lf 7449960495) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3309923) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021021) (lf 136354743648356) (lf 139100906021021) (lf 139100906021021)) (lf 14967038103)) (node (node (lf 1812111379) (lf 16712016089) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 14228168788) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 53332690034719)) (node (node (lf 84122774184073) (lf 3260687) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 14227767313) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614661) (lf 13134568226422340206628)) (node (node (lf 4228112407) (lf 3473719) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 116560715481146) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 61030076801099))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10846892702916925472774) (lf 3309935) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4362592315) (lf 119311307448473)) (node (node (lf 46731190509587) (lf 7449862207) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 16644087928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505150531) (lf 123710025162959)) (node (node (lf 1269787) (lf 3490073) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 16643981329) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 16040911015)) (node (node (lf 53330676293663) (lf 3195205) (lf 53330676293663) (lf 53330676293663)) (node (lf 864792845361676440) (lf 15436611648) (lf 864792845361676440) (lf 864792845361676440)) (lf 62128917192781) (lf 130857655943338))) (node (node (node (lf 1679517) (lf 132507057856721) (lf 1679517) (lf 1679517)) (node (lf 57728186064937) (lf 3449251) (lf 57728186064937) (lf 57728186064937)) (lf 105015844126878) (lf 1558295504352788506)) (node (node (lf 117108525703317) (lf 1157563659344281824) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 14227767303) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 15101321433)) (node (node (lf 120409073901723) (lf 3195173) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 131951596797976) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173263995074) (lf 132506789404901)) (node (node (lf 7084274890716363292816) (lf 3375437) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 104466222637226) (lf 119860995244116) (lf 104466222637226) (lf 104466222637226)) (lf 8855446076609906966672) (lf 68726792429645)))) (node (node (node (node (lf 1204359) (lf 9298240007368016167116) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3391835) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810925) (lf 131956025983066) (lf 68723570810925) (lf 68723570810925)) (lf 14564368533)) (node (node (lf 927837191354318982) (lf 2040023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 10200743941) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 16980287693)) (node (node (lf 118208171532435) (lf 3178761) (lf 118208171532435) (lf 118208171532435)) (node (lf 26941189365801) (lf 10200743953) (lf 26941189365801) (lf 26941189365801)) (lf 8486466154191170060422) (lf 13060772240729089523746)) (node (node (lf 1319069) (lf 3211569) (lf 1319069) (lf 1319069)) (node (lf 3825639449) (lf 116560312827956) (lf 3825639449) (lf 3825639449)) (lf 5436465227) (lf 9150666052579048063176))) (node (node (node (lf 73735) (lf 132507192090799) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3424613) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472877) (lf 16644882552) (lf 139101174472877) (lf 139101174472877)) (lf 119311441764553)) (node (node (lf 3422740499) (lf 136904835801273) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 14630821978) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 6510338127)) (node (node (lf 101715094462601) (lf 3522835) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607919) (lf 14630469649) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 10805829783) (lf 3391803) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023577) (lf 125356808634426) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 13355938164705535475754))) (node (node (node (lf 7379454313395251101828) (lf 13577312605488510795824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 3441009) (lf 783718705347707014) (lf 783718705347707014)) (lf 4362592303) (lf 136904298930329)) (node (node (lf 46732801155093) (lf 210014103650366) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 10200743943) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 1008928926708973774)) (node (node (lf 50031738707987) (lf 3244315) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 92369177608216) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 87045020344130017658339344) (lf 3227975) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (lf 101553901350691461298487312) (lf 62129722712141))) (node (node (node (lf 385041) (lf 132507057660081) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 3391869) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 14698504347)) (node (node (lf 7822122132367603810436) (lf 1157561459784024256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 14630469639) (lf 4228243495) (lf 4228243495)) (lf 8412670172895966150788) (lf 123710025179345)) (node (node (lf 981886983952629915) (lf 3162407) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524820) (lf 102265856147496) (lf 103366442524820) (lf 103366442524820)) (lf 7315497035) (lf 136905372803303)) (node (node (lf 1335331) (lf 3244369) (lf 1335331) (lf 1335331)) (node (lf 104466155389082) (lf 128657088397396) (lf 104466155389082) (lf 104466155389082)) (lf 5704933443) (lf 132507057873125)))) (node (node (node (node (lf 1597587) (lf 9298226494919463764140) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 15436873824) (lf 106115557187765) (lf 106115557187765)) (lf 52232641470487)) (node (node (lf 401425) (lf 991336) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 12080021509) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695665) (lf 1135030266031145116)) (node (node (lf 963857191810515078) (lf 3195149) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416605737) (lf 12080021521) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 57731139264549)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 125356405981236) (lf 8120705081) (lf 8120705081)) (lf 5302214727) (lf 9150666052579047833768))) (node (node (node (lf 1122439) (lf 131407411994799) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3178857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084401006900703232156) (lf 138554169589866) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123709622509721)) (node (node (lf 10134659219) (lf 208915598770236) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 15301910628) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 6376087631)) (node (node (lf 119309428007061) (lf 3277077) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607913) (lf 15301640209) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 129757943210180)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 136351925076026) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 131407546245323))) (node (node (node (lf 368669) (lf 141303419363565) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3539313) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 9150593986187843240088)) (node (node (lf 83418980840616371454885892) (lf 141304224751809) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 12080021511) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 1004422578034032798)) (node (node (lf 10404369013426501148690) (lf 3522845) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33538930286629) (lf 109961363914776) (lf 33538930286629) (lf 33538930286629)) (lf 129206375243971) (lf 66527500738633)) (node (node (lf 123705863954589) (lf 3457353) (lf 123705863954589) (lf 123705863954589)) (node (lf 11584834534455804051498) (lf 123158724870216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132505178595529) (lf 59930565189677))) (node (node (node (lf 647199) (lf 141303419117745) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 3506557) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568176) (lf 16980386011)) (node (node (lf 1677910035) (lf 3219847) (lf 1677910035) (lf 1677910035)) (node (lf 11879702699) (lf 15301640199) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 15101272273)) (node (node (lf 1946378261) (lf 3375401) (lf 1946378261) (lf 1946378261)) (node (lf 4228325427) (lf 117659019165736) (lf 4228325427) (lf 4228325427)) (lf 12249124497688531386436) (lf 136904835915945)) (node (node (lf 2886000675) (lf 3391829) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026781) (lf 119861129461846) (lf 35738222026781) (lf 35738222026781)) (lf 5839151123) (lf 139104127639781))))) (node (node (node (node (node (lf 548871) (lf 139104396091621) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 3359063) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (lf 46734814781461)) (node (node (lf 1695889) (lf 9445818464106941382832) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 3441023) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421873) (lf 16980336845)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 15704580202) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 141302345375905)) (node (node (lf 10478020867438799962132) (lf 3195179) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1396149973103820822) (lf 128654135607336) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14027432133) (lf 136904835899593))) (node (node (node (lf 172037) (lf 7584211023) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3473761) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665309) (lf 15436906596) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446259734)) (node (node (lf 1712273) (lf 17249018089) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 12885991488) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 53332690034775)) (node (node (lf 10330428900450345598984) (lf 3162383) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494582086001678942224) (lf 12886089792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12101424440460528091144) (lf 57731139018789)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 138550545711156) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 59930565173323))) (node (node (node (lf 40134926082057) (lf 1076488969238724782) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 3457387) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 136904298930389)) (node (node (lf 29138736029715) (lf 17249050813) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 16107044869) (lf 4094009381) (lf 4094009381)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 434227) (lf 15704662122) (lf 434227) (lf 434227)) (lf 8560262138234951729288) (lf 16040927463)) (node (node (lf 8191210140627843104918) (lf 3522881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184553) (lf 119859653066816) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192783) (lf 130857723322538))) (node (node (node (lf 1417361) (lf 132507192074417) (lf 1417361) (lf 1417361)) (node (lf 31339370061861) (lf 3506547) (lf 31339370061861) (lf 31339370061861)) (lf 105565935583406) (lf 1558297154224275530)) (node (node (lf 117108525670547) (lf 141303956250817) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 12886007872) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 120409073885339) (lf 3457315) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 125354526933016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 123705863938201) (lf 3260747) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559963) (lf 136352864600136) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353737) (lf 62129722662957)))) (node (node (node (node (lf 1204357) (lf 139104396091565) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 3490135) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311925) (lf 125358956118106) (lf 68723839311925) (lf 68723839311925)) (lf 1531270608053633044)) (node (node (lf 1433759) (lf 679987) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 1089543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 15101239453)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 16644104312) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 1286299) (lf 3457327) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 136905372803241))) (node (node (node (lf 1220741) (lf 13503521126143666798638) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3342691) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138605) (lf 138553766936676) (lf 106115557138605) (lf 106115557138605)) (lf 14430036119)) (node (node (lf 3422724115) (lf 16712016057) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 14362001413) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 14228267092) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147973) (lf 13134550210374361710628)) (node (node (lf 6375596055) (lf 3506487) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 117660227125306) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 61030076801067))) (node (node (node (lf 110512261243017) (lf 62129856913489) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 3342703) (lf 96218610196643) (lf 96218610196643)) (lf 4362592303) (lf 136903762026649)) (node (node (lf 46732801122323) (lf 25636487262) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 16912523388) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 3522841) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 16644186232) (lf 483379) (lf 483379)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 3342661) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116998273120764072) (lf 128655746220096) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 62128917192777) (lf 1941613))) (node (node (node (lf 1679533) (lf 132507057856689) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 3187075) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 12765570287405265141786)) (node (node (lf 117110136316053) (lf 1157563659344281792) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 14228185172) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 15101321425)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973625493) (lf 136349643374616) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 136904835916005)) (node (node (lf 8264866511433774596240) (lf 3457359) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466222637210) (lf 123159530176596) (lf 104466222637210) (lf 104466222637210)) (lf 8855446076609772716176) (lf 68726792429613)))) (node (node (node (node (lf 1335431) (lf 9298240007368016167084) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3440987) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810909) (lf 136354072559706) (lf 68723570810909) (lf 68723570810909)) (lf 14295802005)) (node (node (lf 1187857) (lf 1892567) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 10201636888) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 16980287645)) (node (node (lf 711652314142883974) (lf 3211529) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622121) (lf 10201735192) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489772093574) (lf 1876069)) (node (node (lf 12684861589) (lf 3244337) (lf 12684861589) (lf 12684861589)) (node (lf 8120639541) (lf 117659824472116) (lf 8120639541) (lf 8120639541)) (lf 5436465223) (lf 9150666052579048063144))) (node (node (node (lf 188423) (lf 132507192058063) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3457381) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472861) (lf 16913318012) (lf 139101174472861) (lf 139101174472861)) (lf 119311441764505)) (node (node (lf 3422773267) (lf 1153058409375531192) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 15033171973) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 6510338079)) (node (node (lf 101715631349909) (lf 3178773) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 14630920282) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 12819112095) (lf 3440955) (lf 12819112095) (lf 12819112095)) (node (lf 66524279021593) (lf 15436562490) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 13355938164705535279146))) (node (node (node (lf 237585) (lf 13577312605488242360368) (lf 237585) (lf 237585)) (node (lf 1035920284480454790) (lf 3457393) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4362592287) (lf 136903761928345)) (node (node (lf 46732801187861) (lf 210014103650366) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 10201653272) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 1008928926708973726)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 66528037642341)) (node (node (lf 87046200935750735069642768) (lf 3342663) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638710399019) (lf 116561655005256) (lf 34638710399019) (lf 34638710399019)) (lf 114912858317001) (lf 62129722712109))) (node (node (node (lf 647185) (lf 141303419314385) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 3416479) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 122060489179290)) (node (node (lf 7822230220957683957892) (lf 3162371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 14630838362) (lf 7449468967) (lf 7449468967)) (lf 8412670172896167501956) (lf 123710025179297)) (node (node (lf 981886983818403986) (lf 3211559) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167217803412) (lf 105564391079976) (lf 101167217803412) (lf 101167217803412)) (lf 5436448837) (lf 132506789404873)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (lf 5704933395) (lf 139104396091627)))) (node (node (node (node (lf 1597603) (lf 9298240007367613317292) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3342687) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 128657893703776) (lf 106115557187757) (lf 106115557187757)) (lf 47834326425623)) (node (node (lf 663569) (lf 8121024568) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 12080685108) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197630113) (lf 1135030266031079580)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 12080783412) (lf 62125695672361) (lf 62125695672361)) (lf 57729259987013) (lf 59930162520133)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 3825541145) (lf 15436513332) (lf 3825541145) (lf 3825541145)) (lf 6375989323) (lf 1925227))) (node (node (node (lf 1237127) (lf 1080995317913796814) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3211625) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697964) (lf 136355548954736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136903762043081)) (node (node (lf 10403094675) (lf 25502392380) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 1884165) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 6376087583)) (node (node (lf 101715631349897) (lf 3293461) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 15302008932) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013001) (lf 129757943210148)) (node (node (lf 14966579355) (lf 3375425) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 131407546245291))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 3359091) (lf 26940786663461) (lf 26940786663461)) (lf 516143) (lf 9150593986187843141784)) (node (node (lf 86321931657363) (lf 141304224686305) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 12080701492) (lf 15906218149) (lf 15906218149)) (lf 117111478853827) (lf 1843297)) (node (node (lf 102815008792731) (lf 3178785) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286613) (lf 116558433779736) (lf 33538930286613) (lf 33538930286613)) (lf 129207314784459) (lf 66527500738601)) (node (node (lf 106113677910169) (lf 3490121) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455804051482) (lf 125357748158536) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132506252353743) (lf 68726792478797))) (node (node (node (lf 647215) (lf 9445818464107210014928) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 3539325) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568160) (lf 15101288605)) (node (node (lf 47830433718291) (lf 3227907) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 15301927012) (lf 11879702695) (lf 11879702695)) (lf 47834057990211) (lf 17248821465)) (node (node (lf 4093878299) (lf 3408169) (lf 4093878299) (lf 4093878299)) (node (lf 3825623063) (lf 119858042454056) (lf 3825623063) (lf 3825623063)) (lf 14027432139) (lf 128108608430249)) (node (node (lf 3422871587) (lf 3424597) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 123159664394326) (lf 68723839311931) (lf 68723839311931)) (lf 6107586627) (lf 130307900350669))))) (node (node (node (node (node (lf 286739) (lf 132507057823949) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3408215) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (lf 186922681647172)) (node (node (lf 1302663) (lf 9445818463007429755056) (lf 1302663) (lf 1302663)) (node (lf 128104984289417) (lf 3473791) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744829) (lf 16980336797)) (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 16040452267) (lf 16107044871) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 10805813403) (lf 3260715) (lf 10805813403) (lf 10805813403)) (node (lf 1396146674166186006) (lf 131952670539816) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1712333) (lf 136904835899561))) (node (node (node (lf 303109) (lf 7584210991) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3490145) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021045) (lf 128658162139236) (lf 139100906021045) (lf 139100906021045)) (lf 12617996332616565440534)) (node (node (lf 1204243) (lf 17249018073) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 13422862408) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 53332690034767)) (node (node (lf 10330428900450345582600) (lf 3211535) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 91882494649641645356941328) (lf 13422362641) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12101532526851584983048) (lf 59930162274341)) (node (node (lf 4228112411) (lf 3408183) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023605) (lf 105565599039546) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644900102929465414) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 1974385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 3342701) (lf 3154452519) (lf 3154452519)) (lf 4362592315) (lf 123709622493337)) (node (node (lf 46730922074131) (lf 16980484285) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 16107217008) (lf 7315234853) (lf 7315234853)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3375385) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 16107044881) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769480) (lf 15638257831)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 123158187999296) (lf 136902151184537) (lf 136902151184537)) (lf 53331750395977) (lf 1071986469458493610))) (node (node (node (lf 1679505) (lf 141303419363505) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 3539315) (lf 57727649128485) (lf 57727649128485)) (lf 105565935583390) (lf 1558297154224275482)) (node (node (lf 117110136283283) (lf 141303956119745) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 13422362631) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 1585320401457250336)) (node (node (lf 102815008776339) (lf 3522851) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 15436283928) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 123708011454621) (lf 3293515) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 138551887888456) (lf 103916399583387) (lf 103916399583387)) (lf 8265082710607389065360) (lf 68727060930637)))) (node (node (node (node (lf 1335429) (lf 139104127590605) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3539287) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 15436824666) (lf 68723839311917) (lf 68723839311917)) (lf 186922681532436)) (node (node (lf 1695903) (lf 203416228479026) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 1089553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 16980385997)) (node (node (lf 118207768879251) (lf 3547567) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 16912449543) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 10805813397) (lf 3522863) (lf 10805813397) (lf 10805813397)) (node (lf 4362543157) (lf 105565196386356) (lf 4362543157) (lf 4362543157)) (lf 1941709) (lf 132506789159081))) (node (node (node (lf 1351813) (lf 132507192090855) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3375461) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138589) (lf 15705358442) (lf 106115557138589) (lf 106115557138589)) (lf 999917878962077846)) (node (node (lf 5570207763) (lf 16711884985) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 14362386518) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 6510338135)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783081) (lf 14362001425) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614601) (lf 13134568224772871192612)) (node (node (lf 6375858207) (lf 3522871) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 119859250413626) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 58830516477995))) (node (node (node (lf 6198790635083801870468) (lf 13577312605488510992464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 3375473) (lf 127004935774371) (lf 127004935774371)) (lf 4362592287) (lf 136904298930377)) (node (node (lf 29139004497941) (lf 25636487230) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 32437673615379) (lf 3162395) (lf 32437673615379) (lf 32437673615379)) (node (lf 417827) (lf 16912449553) (lf 417827) (lf 417827)) (lf 58829979639883) (lf 15503777959)) (node (node (lf 53330676293661) (lf 3162439) (lf 53330676293661) (lf 53330676293661)) (node (lf 1116994424494424216) (lf 131954281152576) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 101553310987325458780586000) (lf 62129722712165))) (node (node (node (lf 918828892453732484) (lf 141303419347153) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 3219847) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260921) (lf 14967070923)) (node (node (lf 117110136348821) (lf 1157563659344150720) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 14362001415) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 17248821471)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 138548666662936) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 128108608659657)) (node (node (lf 8265006124671624773776) (lf 3178833) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839167571) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1597575) (lf 8855504637150434525356) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3490139) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 138553095848026) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 118761551593620)) (node (node (lf 139273) (lf 16644882646) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 11274616837) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 1135030266031145164)) (node (node (lf 963853893275631750) (lf 3227913) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 62125695688745) (lf 11274616849) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489704943750) (lf 59930430972003)) (node (node (lf 1286293) (lf 3309873) (lf 1286293) (lf 1286293)) (node (lf 4362543145) (lf 119858847760436) (lf 4362543145) (lf 4362543145)) (lf 6376005711) (lf 8855486620552901755048))) (node (node (node (lf 319495) (lf 132507192058031) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3506533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 131957099724906) (lf 139100905971885) (lf 139100905971885)) (lf 123709622509769)) (node (node (lf 5570256915) (lf 2072701) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 15033475168) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644359235) (lf 6376087639)) (node (node (lf 101715094446217) (lf 3195157) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 15033171985) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3522875) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703145) (lf 128655343566906) (lf 106115288703145) (lf 106115288703145)) (lf 14966972615) (lf 13355929156955920744490))) (node (node (node (lf 368657) (lf 13577312604388730732592) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 3482023) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 516155) (lf 9150593986187843240136)) (node (node (lf 83417800140907063963435012) (lf 141304224751857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 11274616839) (lf 12685025453) (lf 12685025453)) (lf 97926090784102505085681668) (lf 1008928926708908190)) (node (node (lf 10404368998033204142098) (lf 3326235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 102264782405656) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 62129454227529)) (node (node (lf 87046201075363972919820304) (lf 3408201) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638710399003) (lf 117661166649416) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595533) (lf 68726792478821))) (node (node (node (lf 253959) (lf 141303419314353) (lf 253959) (lf 253959)) (node (lf 101716168335525) (lf 3441021) (lf 101716168335525) (lf 101716168335525)) (lf 35738222010401) (lf 15101288661)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 15033171975) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 123710025113761)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 109962437656616) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 132506789404841)) (node (node (lf 2885984291) (lf 3227987) (lf 2885984291) (lf 2885984291)) (node (lf 35738222026805) (lf 136353669906516) (lf 35738222026805) (lf 35738222026805)) (lf 6107619411) (lf 132507057873101)))) (node (node (node (node (lf 873787397950718084) (lf 1957999) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3375457) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 131956428636256) (lf 106115557187741) (lf 106115557187741)) (lf 1540282755446358086)) (node (node (lf 1187977) (lf 991288) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 12482723845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 1135026967093543068)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 12482723857) (lf 62126769446957) (lf 62126769446957)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 8120639529) (lf 128654940913716) (lf 8120639529) (lf 8120639529)) (lf 7449731147) (lf 61030211084387))) (node (node (node (lf 1368199) (lf 1080995317913796782) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3359083) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697948) (lf 138554572243056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311441666201)) (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 1884293) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 6376054863)) (node (node (lf 6789122479188201341064) (lf 3326229) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 1884177) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3408193) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280873) (lf 109964048269376) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 130307900137643))) (node (node (node (lf 630829) (lf 132507192107185) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 3391859) (lf 31338833174565) (lf 31338833174565)) (lf 516127) (lf 1794139)) (node (node (lf 99516071190675) (lf 141304224686273) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 12482723847) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 120407194837147) (lf 3211553) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638464533) (lf 117657945423896) (lf 31339638464533) (lf 31339638464533)) (lf 120410416439491) (lf 57731139051561)) (node (node (lf 123705863954585) (lf 3162443) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584825526706189451290) (lf 15436677192) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085556937) (lf 68726792478765))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107210014896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 3359103) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 14698586317)) (node (node (lf 47830836387863) (lf 3260675) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 1884167) (lf 12819243183) (lf 12819243183)) (lf 12027628456416746422278) (lf 17248821457)) (node (node (lf 2214830101) (lf 3424553) (lf 2214830101) (lf 2214830101)) (node (lf 4228325399) (lf 123156577386536) (lf 4228325399) (lf 4228325399)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 6644097059) (lf 3473749) (lf 6644097059) (lf 6644097059)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (lf 6107586579) (lf 130307900350637))))) (node (node (node (node (node (lf 548883) (lf 132507057823917) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3424599) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977645) (lf 138552827412566) (lf 35738221977645) (lf 35738221977645)) (lf 186922681647124)) (node (node (lf 1433735) (lf 811091) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3506559) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 15101239501)) (node (node (lf 5838725143) (lf 3449251) (lf 5838725143) (lf 5838725143)) (node (lf 12819226791) (lf 16107233392) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (node (lf 1396149973103722518) (lf 136350717116456) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906513101) (lf 128108474212521))) (node (node (node (lf 565253) (lf 7449960527) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3514795) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 131956697071716) (lf 139100906021037) (lf 139100906021037)) (lf 14564384919)) (node (node (lf 1543675923) (lf 17249018041) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 14227767301) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 6510338139)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 13422960712) (lf 97318524526761) (lf 97318524526761)) (lf 12101532530700077006856) (lf 13134568226422340206660)) (node (node (lf 6375596059) (lf 3424567) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 109963645616186) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 59930564976683))) (node (node (node (lf 79791760533807327459983364) (lf 62129856946281) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 3285391) (lf 3154436131) (lf 3154436131)) (lf 35738356244511) (lf 136903762026697)) (node (node (lf 29139004465171) (lf 140754468831420) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315365933) (lf 16643981317) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 3424537) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 16107315312) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443753096) (lf 16040911047)) (node (node (lf 53328528793625) (lf 3178821) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614182553) (lf 125357211287616) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 129758144315562))) (node (node (node (lf 1417373) (lf 141303419347177) (lf 1417373) (lf 1417373)) (node (lf 57728185999397) (lf 3252619) (lf 57728185999397) (lf 57728185999397)) (lf 105565935485086) (lf 1558297154224209946)) (node (node (lf 99516339658901) (lf 141303419248833) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 13422878792) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 193520556703776)) (node (node (lf 120407194820755) (lf 3178789) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 128653061865496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 13282196222757233557544)) (node (node (lf 123708011454617) (lf 3342667) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911211163) (lf 117661971955796) (lf 105015911211163) (lf 105015911211163)) (lf 8855378520966094717072) (lf 68727060930605)))) (node (node (node (node (lf 1597573) (lf 139104127590573) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3359067) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311901) (lf 128657491050586) (lf 68723839311901) (lf 68723839311901)) (lf 14564368581)) (node (node (lf 1695919) (lf 2040039) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 1187973) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 16980385949)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 16912539772) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 12684894365) (lf 3178801) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 109963242962996) (lf 3825639465) (lf 3825639465)) (lf 1695823) (lf 136904835670185))) (node (node (node (lf 1613957) (lf 132507192090831) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3391845) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472885) (lf 16108011632) (lf 139101174472885) (lf 139101174472885)) (lf 123709622509781)) (node (node (lf 1812127763) (lf 141303956185273) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 14630469637) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 53332690001951)) (node (node (lf 119307817394327) (lf 3358995) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 14362484822) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 13134568226422339960868)) (node (node (lf 10805829787) (lf 3359035) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023593) (lf 123157785346106) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 13355938164705535475786))) (node (node (node (lf 7379382255801213173892) (lf 13577312605488510992432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3408241) (lf 127005338443943) (lf 127005338443943)) (lf 532543) (lf 123709622395033)) (node (node (lf 46731190542357) (lf 25636356158) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 1187975) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3195163) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 16912621692) (lf 417811) (lf 417811)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 3211591) (lf 53330676293657) (lf 53330676293657)) (node (lf 1116998273120665752) (lf 136352327729216) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 101553901283135817486237712) (lf 68727060930667))) (node (node (node (lf 253969) (lf 141303419347121) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3375485) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260897) (lf 14967070875)) (node (node (lf 6641530511650192507012) (lf 1157563658807279808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 14362402902) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 15101321377)) (node (node (lf 981871590655615122) (lf 3326245) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524836) (lf 98967321215016) (lf 103366442524836) (lf 103366442524836)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 8265006124671490523280) (lf 3211601) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103366643761306) (lf 15436775508) (lf 103366643761306) (lf 103366643761306)) (lf 6107603027) (lf 110016824881924623227781164)))) (node (node (node (node (lf 1335443) (lf 9298240007368015970476) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3277151) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714816837451367415836) (lf 125359358771296) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1761367)) (node (node (lf 270353) (lf 2039929) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 11275378728) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 1008926177527169180)) (node (node (lf 963857191877664902) (lf 3178765) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62126769446959) (lf 11275477032) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 57731139264581)) (node (node (lf 1548445) (lf 3375413) (lf 1548445) (lf 1548445)) (node (lf 4362543129) (lf 123157382692916) (lf 4362543129) (lf 4362543129)) (lf 7449747535) (lf 9150634525732254580904))) (node (node (node (lf 581639) (lf 131407411994831) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3539301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971869) (lf 136355146301546) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930391)) (node (node (lf 82814444134824463330082835) (lf 25502392428) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 15301640197) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 119307280490633) (lf 3227925) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607917) (lf 15033573472) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703129) (lf 131953878499386) (lf 106115288703129) (lf 106115288703129)) (lf 16040714439) (lf 13355938164155175485482))) (node (node (node (lf 630801) (lf 132507192107241) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 3506545) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4228341807) (lf 8265118743802991411352)) (node (node (lf 83418980732527781374738436) (lf 141304224751841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 11275395112) (lf 15906250925) (lf 15906250925)) (lf 97926681079912863791333380) (lf 1008928926440472734)) (node (node (lf 10404369013426501156891) (lf 3391773) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834773) (lf 105563317338136) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 62129454227497)) (node (node (lf 106113677910173) (lf 3424585) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576115739) (lf 119860189937736) (lf 34638576115739) (lf 34638576115739)) (lf 123709085573321) (lf 59930565189709))) (node (node (node (lf 385055) (lf 132506789224625) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 3473789) (lf 92919941079177) (lf 92919941079177)) (lf 35738221944865) (lf 15101288653)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 15033491552) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 47833655337027) (lf 141302345490593)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 116559507521576) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 6644080675) (lf 3375445) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026797) (lf 138552693194836) (lf 35738222026797) (lf 35738222026797)) (lf 5839151171) (lf 132507057873069)))) (node (node (node (node (lf 1089541) (lf 7584211051) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3408225) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 136354475212896) (lf 139101174472891) (lf 139101174472891)) (lf 1540282755446358038)) (node (node (lf 1319057) (lf 8121024568) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 12483338298) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 1135030265628426396)) (node (node (lf 31338296188951) (lf 3293453) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 12483436602) (lf 62126769446953) (lf 62126769446953)) (lf 57729796874311) (lf 55531981545509)) (node (node (lf 4228128799) (lf 3506485) (lf 4228128799) (lf 4228128799)) (node (lf 8120639513) (lf 131953475846196) (lf 8120639513) (lf 8120639513)) (lf 6375989319) (lf 61030211084363))) (node (node (node (lf 1630343) (lf 1080995317913600174) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3391851) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 138555109113976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136903762043033)) (node (node (lf 84672462880915) (lf 17249050861) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 15704342533) (lf 4094042157) (lf 4094042157)) (lf 111063963566275) (lf 6376054815)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 1884305) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7969930299079227113608) (lf 127558718357668)) (node (node (lf 14966579351) (lf 3440961) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 116561118134336) (lf 136901614280857) (lf 136901614280857)) (lf 53331750412361) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 141303419363561) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241189) (lf 3424627) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 52232909905947)) (node (node (lf 117108257235091) (lf 141304224555201) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 12483354682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747289283) (lf 193520556818512)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 119856968712216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 123708011454623) (lf 3195211) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834533905444192282) (lf 128656283091016) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132505178579145) (lf 68727060930661))) (node (node (node (lf 1302673) (lf 8892402629997261095088) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 3383707) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 16980336853)) (node (node (lf 5838675991) (lf 3293443) (lf 5838675991) (lf 5838675991)) (node (lf 16040468655) (lf 1884295) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 15101206689)) (node (node (lf 4093911069) (lf 3457321) (lf 4093911069) (lf 4093911069)) (node (lf 4228276247) (lf 125355600674856) (lf 4228276247) (lf 4228276247)) (lf 1679563) (lf 132506789388489)) (node (node (lf 3422904355) (lf 3490133) (lf 3422904355) (lf 3422904355)) (node (lf 33539064504349) (lf 15436791894) (lf 33539064504349) (lf 33539064504349)) (lf 102157552558725185994768402) (lf 139104127639757))))))
set_option maxRecDepth 524288 in
private def p2473867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280c48789f70c0a130408b814707160eec44f8b170ea21d942a38b269c3703dc59780c1192317b46484e198eca227a70bc545164d37ce6f989f69c1f383c1b04e15863e213a709c81d10fd38462f686049c1f353c4cb4e0d903e232a705c8f50c3934d638387cd103e34d43944e099a621ca2703c7591131381650d8e039ba22d2a700c6ad0dbd37fe2f6860693bb172c40f884c922f017c2a889dd122d37f603280610c221a5a6fdc3b1113937e62b386729bef11246714df5814202743a8875b05222c5a4e1c891165d243648689c29be7243c5018df181fe187a6f7c6ad119537b607f8deb86960e0a62ccc59146137a62e5884c9bcf172c42a4de58ea222626f1c75b1131378607583749bbf133c3934ddd8bee23ca6edc0ff1bb311141c14dd7964637561d7889e9ba71c1c3eb84d30e4d37464478b3e9347268c53f89449b9f1f5445c4dcd869622326e5c4f50a82195a65fc381197e269a6e4c38b1139322638387cd0ea61c9a28ec6210a3a048247bca6d11ed23e647c84cb1911371e0e68c7f98fe01f26e2c893165d370e1a183829b830724226847c9b7f0ef41484dbd8716227a6ddc0cd06c133c60688cf09b7322645a54db7913e2d2a6dac3a5068a0fd41af4db3922e017a6d8c219196136be2f68dad81a2181a47ac4f509821502479c8f511e536ae20588ba9b531c9c5198604949301f4415892b143229226d3c29505321994331814b02a2153c2a58c7293bb29ac4ee443d897615f4278443b887a019c21d4da591ba368c3488cd89b47231c3498d109b431c1c618882d186d367e45d8a6f121e29f46324d278bc2349a66cc43319b136762c385830e71366e3468ced118e1a3c66c4d998afe15926cbc58d00da1a3c40c4d958b1213b26c9cc170c6e2ff26c8cd9117b218dc5ea4d918c7619345fd4d8f8b1213c26c0cd811b1e2dd43ab8bda9b1f1d8c3aa8b7e9b1b027c0518b2f166e18dc3824d819b02309a6c5cd831b13203c6424d878e7e2ae26c2cd83101632126c1c8c7086232126c0cbe10eba2e126bfcbdd0eba2e026bec6a7182532163428c849af70f040f381449af3193c3824d77885e0dc2651c835194535d60c88d109ae70e9444e4d7186120a3a6b7c8851adb0bfc43d4d6b84960a324ecca5513b135a63e587389acf115468f4d6585b201b26b1c44f1199358645b8d5f999229ba6a6cd4d158d35764878a7d1ab71ab46acc44f119d355e660861c9aab29a45034d5384620a326a8cc8f0c39353e53f8a029a9b223c55d4d4b85b20dca6a4c2311a8f1e0439d4d459016350e21a88c69a830eac44e4d3f84621e043f8873a8b2f16542cb4d3d8c260dd2670c3b519c134ee01380230c1934e620c836e9a6f0ed419c849c99d733ac5638a1b873e2272496ca1b120701f4481892c99d703fc6754d359a62232a483c9070c1927e64fc8a73143d34ce402806c92fb29a44be4d31999228b2697cd25117534b666a8cb09a5713a439c4d2990122212693c805110934464048d109a4b31644cd4d2398b227ea690ccf5154d347e35688ce9a3b232c68dccc9143934661838090920f27ec37389071441321e6438a7c9a2f26644de4d158c162a9a2cbc5971195266653989989a2733244664a2f94e628ba688c80b00d925265138948997f32fc4664d0f87e60faa686c9a31a1729fc4dd494d94d62532684c7711575341e0e084669a0b233c2d188cc9a0701f40aa8925129f29b44a74d018aaa12fa67fc61d0b42232a67ec823119533ee4878a7d119d33e619c84a499ef10941f54cf5804e008c6784cf389d601b2678c5ed0c1125fe1fd88ba921324244bf4cef8d9a15843394ced901e01b2675c891155533a64a78a6d127d339e5398a7099cb33244cb4cbd804e008c65e4ce38d4e233a670c339094d337e2178cdd876a0dba66dc5630ce5268648689a099b310c40364cd7921627fa66ac609146728cc52a89fc99a70d8c668c9ff199f289c4cf4ccd94e627e2665cc971339332653f8a7c998f08c41b7497594ce25d24d7c90f135d3316274854699871fe44634cc1940e32fe5348a8293a3299c4e84cbd8bde182265dc42f094d32e621788c6996f254c4c2ca47130932d61a2840106bd32ce2c4806c996313443954caf885601b2656c5ef111932ae1a18a7d1506243c48389971376269c1b0847b023a0e0a654c73f0e76162c403806c994f1cfc39d858b09d932862db8ca0994b1c1c3e687b0994720cc0484a3d94fe28f2650c30b0121327e2c082d100d9317662e8008993b03043034c9b82b60faa64cc19707d5325e4848a32992b03fc1c14c9389a21812648c61f0c0e323e6438a02991b16343e04c8b8732226a482c90513320d82644c8f70011321e48789f698e3002410d8c70990b1a0c0364c838f861f2416e858100d93206183820a98ff249463ec05f18f723e448c4c7991ea032c479c8f3001131de2b187c698eb0e9444d4c73801231c602f88f314d6245a637ca7f134531b64ee8a6b13d931ae16883e898d320043ff806c98cf10641f54c6588aa2332631c7df18c3102c45c4c5f89fe157425f4c5d80fa23dc536892498b7249403e4c59920e29d262bc4bb0f8131561cc8bcc98a71d4c44d4c5181d61852627cbc9189b0e6444e4c4b89d23126118873e988f0e2c1b78c4587260e645c64c43986231066118753185d) (q (ReplayFast.packedGroup 6 0x1ba4051862f013e0184032869b0e0a18d45998cc51c8a38d45a54e459676238453e8b47165e1d547224e35998a1d44051862f16662d3c31a8b3b013a1d646298b27168e2cfc2a284f50a122cbc35a85f51b6e375e45b8a7514d2281c30e4db7814602843e587d510fe20b45a14cc58dd2028c317809f00c2019434d8705166618d46628b2f1b6e29f62fa8b4f1676018c03288e1168e206c3ef86b5116e29bc53f8a0f14fa198c4658e0d0a9238d2662c89b1c7d18d67258634959b2074466490f8f06331231ac6e9014618bc04f806100ca18d434d87050d3a243c59188e711ca2d1c5a588990ea21d7c6628b26921f2cbc59986b50bea18d45a78d59150229cc5088665029211ac48746358c6a37445a58acd1ce22d1c729878111ba1d446eb8b169ce32b346e88b4b1ce2237c7154e719ce22c9c317806100ca1a5c662876d167d39c66e88e4716952b366e88b4b0c6a18bc37480a3013e018403287050d2e3a045a38acd198a39c2748c81f1c5a3832662c0a3013a3312740c0a301423a02566c751159a2282746ca5514a5395646b8704991f228c46346358102020c31a8c8f169638764478840991f18d40408083191e1fe441f4c8f8c6a2d1c40e862f1666028c04e8b3f1c3a2cac2f78e55098237947238b270a8a13d42848b2f0d6a323a72acde50e7138763448b370d4e232c53e8a7f143a3904593876d1a5526ae2b287c68c6b395431a465b8efe34aa31ac803103a18bc59980a30142027c04e806100ca18d43b48739110a235446e88db16962c8c59b86970d4e184c4658a7d14fe287437081cf1c3918d60408083108518be374806100ca196c36d86fb13562cbc6c6862f0c6a18e45a5869d164e2c4c1cf8e8b16763a447464ccf84621dbc39f49ff93fe333c1b04e918102020c748889310813a461cf80a30142200c73788849d1f11244664e8d96962c9c74687510ebe394c5a34e8d96262d2c1cf889e9d171d6444f4e318f9a3a1a6abcd57119537f607f83971be2113c7128382935737f45a5806500c2196c321869d0ca22c4c5958b330bea1bec040807f0d6a386c58d8e891646119c07f83971be2113c5028a0b14e6289c50889ab0cca0e0c0a4834b1c613a26050809f077232ea743c7070e513a163b78738924f249c03e4e338ed21ce26fec65b00c2019444e8dfd0d3a19141cf8b129bfb1bec566c3931c662c6a32dcb33013e02740308065166e1a5c34d8dfd159a196c09e838b0c962d2c3198b2f0c922c9c7428b470ebe2282742c5f50d463a14465881d1cde394a742ca8314fa29a453f8a07143a18744508a258a3e1b7a32dce031626183c59b86a70cb618c45938d4116363a1c5128a27150e3a12743c0a1013e39043708b47039e2c8c46e842f094e33841c58e19162d3a1635388cb103a3a147238b469d0b3794729465b966e1a9c44b8b13165e196c2fa8e8714d228845418e849d0f028c04e8a070c3a13d46f285409d0b1a9c37081cf16461b7c68f84431196028404f8d41163610bc1cf84a3114223744258b46959b01fc56780f7159a189c08b4acd8d4e2b34049811b0c6619243258b2f164e2d2c2fa861f140a280c5058a7314fe289c5088a1d150e199472086e10dbe347c4658b4702ee066c2cb881d05ea394c03e875112522284523847112be0742741cd1b0dc13a0640188809cff289c5124e7d8f9e22da73dc01902d637e273cc1cf1be239ac3704e778f961cea73ac401117539ce6268b4a9cd7353c50e46e99cd61ba4041807f0dae19d436c4e719c8e2c9a737c751113539ae7358e3e9c5b2134526ca7d14fe2932487c08100fe2c8c2338d5914fa243c53788bb07e60fec7164e45967e39145934e6d814602743a8875b0a8e13a459d4e6b8dd239a644e8e67813e02741c58393073e2c6c58986331ccb03ac0a34e63919e39866af88ba9cbf22dc72ecd5f1195396e37088bb1cb3339c50f4e5786860d7a727c1490cc93926072837488df11bc3704e2f879603ac1e746e99c5e1ba47278b471c92395c3a888991c7d395e7298e55905a2cfa729c0a30142220c45f887e9ca3028c05088d50ee2220a724ce3f11321d447288b3b0eb23922728c0a30142020c040880310fe224c4214e4f8dd238fc726ce471c932c9c7248509167d392e4498b3e9c93028c04e8899113a1d441cf85450c7a2c4a723c75f11313916051809d0a121ddc31d85449c87073c3704e418b961b7a71fc891169538f62278d59070238ee54189a794d2269a71cc21906be332c6584e37950e335c3024e35903a1f045a14e338142027c1c5839919762c8a718ccf7163d38be374806500c21a7c361869c8dd3020c03f86e90dad38b61f58b1e9c5731345914e2982fa1b82713c393113938965058e23944e26aa648ca0514e62972647c61d191e1812374c6e9192237447128b4b1c462c8a712cb2b165e37445a58c910d42389450d8b129c4b17b4051809f013a051409f83c10716030458b8dff13ee243c501861d113e13d43a887651c2d388e04f809d1bf62c4c6e481449c430fcc45d490b86c6267c48589ff1bfd35466a88dfe9c3f17b470dc0d11be637fa648c0f716562cbc350809f013a386c58d8dd11696324406080d11c3b2c4c6e481469c37027c04e807f159e386c70e8b4b022e0efc0a34e1d81ee2cbc2f680a3013e027403f8acf0c3e) (ReplayFast.packedGroup 6 0x3bdc5fa8dc91e8a0ce45958aa904f22fdc242c8dd1ead09e67a2833904f22bac595845f08c202442218bef1126328c3ba8be7090a21f444187cb0bb63d545f5448597de09e477b8bf515d62cac22f846101222aa4242889d11320e4c1cf8ebd17222d6c5f68d3906e203745218223045a039c00e8bd300da140c26c8d009eb7012c0a24f598ac21f1a7abc41f1aea129a7aacd611a3d29c65398a71116d3d4e52688cc9ea31fcc4634f4f83c2129a7a6c5b90b56220a7a5c87d0b5a22127a4c561106e1f0279ec5610b753b861c88c9494871d643aa8bf511c62fca296ca55148509e65f7888f04f210642968b9084f33bdc5fa8f451b922fd45958aeb17de09e46518339093a076c5ad839f12493b4e025814684f33b4c13c8bd317de223c5fa87591dc109e613c841917222fbc447852d97ea0e4c49242798a5a3b4c3a88aeb16562aa479e8339065a0ccc5f98bef07d60fa44478bf50ea62fb413c82b1049a08943a7873f0a0e139c048815b00d93cf679e852d9dee2fd4296833917e63b4c3a98ee197da3af44924ec999923832296ced31dee2fd42968bd30eb22fb444e8ebd87160e4c764452d9dee2fd429684971d7a249276bc35f133729a44cd452d9dee2fd45f78f4511ce3b4c3a88aeb16562aa476b83e907d61274770852d030a093c126887f1e6e3cba7a2cf4507163bdc4924f459dee2fd47698bf30ea63d2278ec22f0e7528fe5398a3e84f33afc1568333065a3c741f58f450e9e1fec13c806d030a128279ec49f078637245fa4efd847e3bf2492c89d17e92466796882700fa249453689191e7a22da7a4cbed1d8e389c5c84f3d8fba1f6c02f4ee1851e012c770452d8672176424e8f3d049e1d3c296828e9e8f0a7c1864f4587d21cec15682730e9e3c7628385031e393d0e3fd87c10afa1ce27a0cbef111e2fd279fc18b07d53cf604881af07d53cee0dd83ea9e7317d45f34d759aea231a79bc7f50fee01b279acc69118d3cce15383e89247248c03e4f318aae1f02797c2d105613cb620988ba85e70bd417983809e571174794c6b3119d3b5e1e083b51dad3c9e066841306c13c7678e80909e4b081c1f44f1d9e3a0faa48fc05f1432247a791c6b51e4317d430e4f1f910e1c9a78ec16500393c6e3e788b89e331c044424f1790fa161c4414a538b9638b46f74a2394a629545114f1599ce2812789ce0d1abe39f2788c1e509453c3e48988f791ee002263dc32100be31ec4c84f0d85ce0b941c04f0b87e60fa2784c88b1be13c1e4f789c994da2722782c41f118d3c0e3c78f018ca622ca503ca69140e187a77ec81d11923bf277fc0bb030e03ca77ec62309ea1d3a77dc20704753be6025813c9def223c5f74ef584120fa2779ca4d109d3bc6025865302893bbe07f8b5a9ddb33046f84eeb9abe22e2769cbef111e3b4a774c2cd07d13b9e4498bee9dcb08341484ee3855a0fa2770c3eb1db6127276fc41909413b764488be69db706bc0c281ea9db3077c0b481c29daf2e446a08b5a9dab06141f54ed391322fd2768c55f097d3b3e2fa8be89d9b239c2f188829d971fd43e04ec997223b1e1188d389d8b213c45c8ec399ce293a760c4e70e713afe1f883e90312320a75ec38b07262e4420c849c9a671f2c3e14813900e34ca408c81100d6204a4e6ca6b13993aee394872f0e12135275cc7571c293ade1a5845507b5342e03480671029119633f86e10d462e52231c4650116118a501c397039e37c423d8d0b14053ad653a8a2111763ace0bf86e09d631174757c6bf119d3ab67168c649d572df460e8baf063e112423c4ea98a1a16a42db887e9d4f1a4c348806c9d4b1a34347806c8d571aac37285930c393a8e034806b08713a861b9836f032603c274fcbb507f62f2a653cca71d3b00bc39f4e9b8b0e179274cc34b088a0e026d4c5ef1b51297652e888c9d2f089439d4d19807a346274acba9174e2eb4649c5ef192532b62688cad0e4e325c5304dcd8e0e30b2648cdcd192237c2491ca6b1245394e665835e9c1712ec2b349fb911a324430e462f9ba22d2c59d80650c5e028c04e86790cfe2cdc59585ed1b721d443a98759168e2c9c729881d0d5a232c5418a6913f6281c70586049b7337446dc4e93868a0d7a740c60514661caa738c44f11a139a608e8dfe9ccf1f5445b490f8c8e243a72ac7df09a2394645b8d230c09393653489fa9c471ab47204a3194d228c2032cb2f00ca38fa4a3ca69128d276e71189da9977113c65d4e2b863e11f265dc3431b560e3472549d794d2275a032cb2f1976227471586e90146027c03080651cce0e7c34f8b130c721c12725ca751c6b269c1c14e2b9c9a2d1c71a88e71c5538d603080651cd21a7a65dcb2f1c9a2d1c44e80a1013e0e2c1cc839316462c6c46e8cba935b27144d64e1784620a1a6e2c81d0f8529f61e0849c8c6b073c373462f8dd2028c04f806100ca18bc31a86970d3a1c1472a88df1c562d2a31ac635167637445a58e4b167e37146e88b4b1bca37445a58a7d0d122cdc59986a30bea18d459d862f01460274729881d11962a0c5348a070c3a226427a87591c2d331640e8e51167d29f631a862f16661ba4051809f00c2019434d8705198a2d2c53e89c2998b18d459d862f00c2019434d86e90146027c3828cc51c6a392e5a38e458ea6226271ac8e711c22c8c1cc8b4a998b))) (q (q (ReplayFast.packedGroup 6 0x1874384870b0cca02a42d08c5c9f2717bc36f86e10b2e24744af81d102ee05f433286071c9a284a7bec8cf1f26288450f899b138a3df47494f93919e115c22c83450dbe1b842cb81c518b612844ef83f319b23a4c2b58997136a256433187090e0e154a672c44914e633944674f8f9f1e2dc46f18bb09f23253c62d4f8f9f0e22747c68b7d17122dfc5bb8b6f16f22dec1a285f51f1e2a0c72689630c0a1c5c44c4f8f952e2c5c465881d11321d443a98b851f1e288472689630e2e18127c7c6df0dc216f40e2887b094210cc6884f8d8752378c5cc4f8b93be154a7c4c5f50c3d3e1e44e8f859f0a0ebc1d28b6e9f0b2dcc1d48b8c9f0722747c0c39d07262dba7bfc3a911393df61ea866494e70fd45394f7b9ef2302435a8bfa9ef31a9c3568bf89eef0d2c1c04f758b5616d42a24f73888a0fec23c41cb855a3afa0e3cac7183e2c245a48c3b16d61b8436f81cb038e3dc62e485c318fd3dbe298853710fd3db6076842d06e13dae07f86229ed30e7c1ce8b509ecf2c2c5dc4f65855a3cdc3e14f639e6e1f027b0c08f0b621f2453482ae9ebf1d6c4504f5d837e045a77dc5b50a29328e5858ca29d3b37346cdc7d50e4d328e6ac8ba497a71c1c3934ae795ce30d43ea8c26961f00b474e4b0b88aa233a583cbb3069611541ec4b038b72210457fc08b0dad1b4e016802b06e51b46369808d0da12bee04480850dad2bde42f88670f812bce0df811895df1d5c3b08c2880a302740284aeb872a0e5c5a84ae78f9e1f7c6124ae3832a185256fc33d05ae2b6e16587c2951f005c547461b8c360e1256bc7c114d2206a569c74114cf081c5334acf8ec2226a565c21919692a3e0728a7f86e60dc416c823694e70d141d0821906bd29b6222839508f129ae2b184be94d31f0416887c894cf0b3411a4a238dc6288c42a4a658686328a531c8df1b350076562801c94bf2ab452f4a5d9552297252dcaa314b529565658a54948f2ad45234a2b959228aa514cac11451289e5528a2694332a6c50c4a1595262852508cabd1421283e55c8a0e94172a5c50549f5953e27d24f5cab113d526e654789b8807300a401c4a61805a3bea048c2f917a501460148050809b00a4026404f8052013a023c095008d011604a80448093025402440478062011a022c031008901260188048802b0054048401380260242008c01101210076583801c94bf2bbc00e4a5d95d6007252dcae300392956587801c948f2bdc00e4a2b96160072514cb030039289e573801c94332b6c00e4a1595a60072508caff0039283e57d801c94172b5c00e49f595be00724f5caf3003926e6567801c810f021c00e4085810a007201fc03f003900f601e801c807300e400e40898112007201dc03b0039017e4dc805e801326e40044961937225824b7c9b912dd24f64dc893c92ab26e44aa407d943201f247fca1911fd279650c89e49277286449d491d948e2472480ca47120123f652388fc93c7291c4f145ff94ce17fa47dca6711f525ae533896a9283299c4a0493794ce24da48aca671229277e53689de930729b44c1496994da25a249aca6d12692606535898092e329ac4b8496394d2258a4f4ca7314b9060e5398182938b29cc50849b194e626c24acca7f12b1248653f8920936b29fc507492f938a24ba164c9c5059124ae4e2892a9253271449440b7938a02da4c6c9c51369252e4e2894a9317289c50a4989944e282a2d2ca550b490bde52a82f684072954101488d94ca22324b2ca631119258e52f888c92b3296c446495794c22232388ca2b0e2124c651487108bff27d42ff45a593d616922bcc9e90af10bde4c582f6925f263417b42c993120b22101c963040524ae4b282028307255c0c1492992b2060a05bc931016d248649780b680fb24ac03e491d925201f202fc92100bd246e48d805e9203247402f40099202002247fc8ff001123f647e800891f723ec0044f578b1a01b27aac5ed1be132ae1c88caa9c731d7471c4f45913a307a6bac09f1ae93aa601f8ea89b0b23746c24f03878e3c0a778c3c71de10426019810886470264191432581320c920e8c09703a1075604b81d483a7025c0e940d78046035a06cc02301b10c8604c8320843b009410e421f804a087a124c035049113f601b84fc89af009c26b44d5804e13522e6c09b0b99011e0108046808b008402245d1813617422e7c09b0b9d0126010804881ab008c06a4efb859a3bea77fc8d91e093b6e1dc8d3897a702845e94ec7876a3b1a744c8d91d113a6e0518e9a9b2b00bc6ca4d8f805e363a28ac03f0a29143601f850c8a2300fc2884513807e144a287c03f0a1d014601c80508bd7028c2f545e5814617922f4c0a30bd1179e05185e681df00ac07740f1805603c2079c02b01e50cf6050833c8677028419d434181420d020f4c09f03d1013601c804c83df027c0f7404f8072013a0f5c09f03d5328601f8ca0822700ec08941178076045a08ac03b0229095601e825484a300f4128411980760462276c02f09d903d601580f4867f028419f423d805a08f20f6c09f03d9094e01e825284af00f412b44f1805e13c2277c02f09dd13ce01784f2847700b411d4237805a08da11cc02d047108d601682349d7b027c76d4e0b80563bfa680c57d1c1510f6017843c994722241a6821d0e512f4e165833e9487073c1d1847a84f3) (ReplayFast.packedGroup 6 0x3dec7f48fe5155e3df47bf8a89121a3f9c4d88999068a18045638b091fda11241d083f514860d841ed83d91d2611e40a5815103ea085418980d712662604479870d05393fb64438bcf1fba1c343878bcf16922c245a58ac9158e2a1c73f8a831aaa269c1a2861f08aa369461d838f020e04141c088fb048a249c2e186de9fcb0f447f24fe99fd23fae7c18b869fd30d147f389e90bea3df27f3c3d115023f967bf8f669f3316a42f243d787ae2e647cc8a97985211964478c2287af0f441eb8465152e3f8e5d18fdf987e3ef67bf8b88952f3f047de8f7b152e3f7c7c64fe188b2115c63f4fdf868a17d47d84fdb868a17d44f48a81119e11244b2898b131225644cb8a1d1fb627ea54bcf7b0e0e3f7c58b8a97170e2e0c7e48f869fbf33947ef8f7f179d3f7e3838f7f1fbb2b245a58fc9186d3f6e1ea861e9fb32df4557cf7f183d11963008f7b08ca2ab46038b7915562cbc5768bf917262fec6728219068a2f047e48c010e0e2c2c5418a871336269c4b18e7f0bfa17ec22a838f07020e0c749836304860ffc479893301ae047437044658c0211945578af115622dec5998b95182a339410c834517863f24607870716162a0c4cd89a712c617dc2fc8455071e0e041c18e9306c6090c07f83ff1f97035c47e89389f27223c5e444658bea3f2c2fa8f931746119422a8d1f1faf2a0c7eac34b12c5119658c8ad916362a6454d85f50e121c2c3838b9d1f922e342248d1f15022a1c4e28e7f08ca3a9c33186df0cca073415b856d1fa705446394f939f660d142fa88970432115468f8a831f26258a7cbca81119d3e4e383870b0e1217d45418a81146235544e2861d0cca198c01b8d4d02a23e5c7c94fd1926e246a1eac1a91f9a00dc22b88cb0b4224744af86650dc2052c1ea4fcf911e30ca1eac3d503a20e9c7494fcd8136025c3724fcb98422ad459b8b7d172e33941a28bc51f92306c3838fb09f931a4c3488a9d98d2336446343d787ae110c54e4fc7980a3dfc5bc4fc59cfe18747e1c9c70dbd3f066028b791efe2e4a7decb6f1bc62e827c6cb7b1efb3dfc6094e9598623dfc5c04b1d89ae00244e549c7896a164c30285190ae6271a54ecf7b153a2c744678a83150239346aa8f8d1f7a3f042fa861d0c3e3df45bb8e9517e93df64e28cbd0c0e198c7be86049f83301474a8b789f7b30a474a8b7e9f1f0d144f44f8d96f6304c74acf8d11392a767bd8ba9153a2b745d88b8b175a2eac4678f8f0bde2a0c66689c51aaa3a547088dff0cca198c28b84cb01a6032c7e04b1d9dee3dec7d185ed163a302c5578af116622dec5ca88cf04322a041c78f9c963b17b458e8c1717320d144678a8315022a1c7268d5512c6271473f86050c3a12d433186df0ade14647dc4b1d8bda2c7454c88cf15062a047268d55138a18146ff861d0c3e198c7bec4d10996029c7de4b1d919e0d142f68a83150239346aa8963138a32f430e86630b323e921ebcf7d1ef60f5c5d78ba9153a2b7458e8bb117162eb45d585ef1f1e33344e28e950c0a37fc33286630a2e132c06980cb1f8226246a78a87143a233c46586e1033e167417a8f9102a53f0630e861f1f76068c4f48153068e3efe47d89509f1f2ea45d78bad0bde2c7456e8a05143e2a0430e861f0dbe1b8446788cb0b26067417a8903123a274c4a98f9f0cca284c7268f8e9f3f0674057817702a53e3e5d48bad0bde3a543028517099613f21ebcf7b1f1e2e445cc8a9915b22c645ca8b930bde3e7c66689c50c0a199433184d10996053c0a88fbd0c3a262454388cf1196115c1eb859d18b627a438588f69f7b3eec4f483511f4d3eee3858fa69f1f3e3c77b4f938b323e9c2a9875d099e15c43974f8f868a3dec7c78af91672305c5fe8c0b0bea3e7c66689c513d218146ff86650cc612c4068814f0ade3e4c30e8fb71f7316644e3c4d7138e273427e4f939312353c5438a1d119e115c2248f929f6f187428c86df143a3ed66648b0a9f4325044934f8f9f423e3c7d9c88f17013ec65858faf93d22a027c7cf7b112e3e8c7c78fa9911e30627c7c5ef1f52281450f861d0c3e1b7c3708d4d033a0e3c04d8593006e08642f78faf0e121c2c7d289f7140226d44d086650cc63a4c0a581510ada3e3a7d2c70b0e1200dc3028dff09a2032c7d24faf813608642f7834512c625944468a1319ae268433286631bfe29cc749814b0ada03441fe8fad83a23eae480895e9f5317bc1a28ccd133227144f48cbd0c0a37fc53986650cc61c24385870709a2134c06980d10196053c7d3861d1a9e287436f86e10b2207442a989e312bd3e9e01b85991f4b13f400489d29f47223c5ff4fa19ef62dec5fc838f0bda08645988af1155e3e747cfca8116153e761a28ccd133227a41b18e930e121c2c06980cb07fa23cc6d98f9b89a618127cccf7f16fd3e5e47d89e09efb3dec7be8bf5158e307c5c38b091852304c5dc8c05174217bc1a28ce51ece2a0c5408a871c9a258c4e28e7f1f2e37fa485c0d112153df67bd8dc91ef93e3e1fe8c729efb3e3c5fa8ac715922d2c60f8b8716122d246148c13177230fc6028ba10bde0d146728bcf1efa2a0c5408a871c9a258c4e28e7f0c0e3e5e384870b0cca1b84054817901a223cc0a78f9592b607427becce5068a17bc10c88cf1196116422b8f7d074e3e4c5108a1f1c9a35544b189c50c0e)) (q (ReplayFast.packedGroup 6 0x10c46e8907b190918ee541899b20a62a044d88a31042a083c01283450cba18ec22b844916462c84570892718b641a446383f306c2032c825906311f518ee541899b20a628c410c865d0c762504591906892832a2448683f508f611e404b831f1f222be44018b048c772a0c4cd9053150226c44d383450cba231c1f9836107b6032c068815512a22504084838280eb3ecc1a288cb15062a045448a311336243449e900d1b0e01bc03a845920aa18ec74983f3118e37443e5906920de3e3483ed0711b1641ee4488aaca0e322445fe506fa0f21ca44438f9c8c771164465907b20e208641a288cb15062a1c73f8a851d1a269c6e88f8d20de1f2c2328d8b100600a4017863aa0e31164838507b9512243482a8a8314622c8c8349071950226c454189a7068a231c1f983db03460e0a6c3c4551f66232c5418a89121a419c4cd8d8707e63a4c10c907b086210cc6e88c85043208340178ab920e21d0283dc3451f1a41b64488bc09b0f3ecc4658a8315122434833899b20a60d1449e8a31118e3744342906920e20d8c068906d0ea241e483d802d005e361a83dc7511a22362c6c08b63078a3c0283cc75720ea361483bc88f157941d64478c2ea0db03443e58a871cfe2a0c518906d0e5e134c839cfcd1f5a1b82838ca831336414c1a2893d134e0864836906f84be3dda836c7cb150e39fc5428e8d20da00a40178ab91f1a200c31dcaad158a39044268aa50b7a1e0c31d8546a0db1f2c6888d8b15f22ce4613906b909e213418a8f70a0d31f2c3428aa3190a31a4688880f17962f345e3870704321d5c39450679336269c22483f520cb11e4749825b1eed418e2f890618e1a258a82fc89116f1417674689fca0b703445218d1706c1416615287c2a0af17b430f505587ea072423d5053868a0ffc81dc0d306c13e46544890d150226c4541899b068a11241fa83db07b20d8423c80a902aa0b8c7c8417787aa40ec0bb8fdea0a306d4251504f802a004401e504d86c205e41ed504b929e260c14e83dd209302a40aa50478fe23b9a822c7fd0e81410e02185269dcf1da439d41778cfe2ddc0bb86ad1dce2f9a820c89d179d40fe10c872ea0770f547e7867f20762dda81ec2ef1a0540ee0bb8edd8d5a3b720bbcaa916560d1432e903b17da362c5df844907ea0e840bb88ce9fdb02a47f6503b95522cac10c8ce5177e36145f987571a6a2fc454ec6830d0a2a7281cc81f18c940de4c68a88a06b1dac60c503384323e72806c345201940c61b1902f910e180c395502d8962135a669c0d119a636b2188c4b7150227145448da70e1e152c2a687a311ee23cc6d98c5b07fa085418882c8a05712dc67287070e1623dc004895d13ce0744371856d0b22154a814c5f10be623ca813c75d196140965e3876b1791408e8118c1e8bfb17f447d502387523d7a810c891170d3a463e685cb1d21407e59e8afd18fd40763b28bdaa037146436f4e958e763a545e24fc18e1a17ec4f44e95841a36d21eacfc107aa3a5480cc8931735405e7c0889a8b8b171436f4e9591263a5280ac73f0e720b6c11a50139b3a1792808cb871fe630ea807c31f08f140361fe8fc5842a0d7a7e0c89107a93666753880f118e0b6416787410f861f1c27185b31b3124f6011802506c50f5e3b5877d1fe2172c61743d59ef60f5c38983d5127a2fdc6108ba3180e0d145858f8d8bda2a0c5438e4d1aaa3f144b1493d927a3f0449e8f8d20172dbc5d08fc3873a22727c6cf7b127a3e347ec83450e262c2c2fa8a83150e39346aa89631cfe1874805889d07523f0c5bb500b9f862fd2804ce7f0dbd401e44c8ba0a00b22646095003913230da800cbdf1c8e30d27ffc89918613ede4d98a131b4e0f6249ec93d1f452abe68e8e40927b1c4c7bd8aaf1ffe3edc5ce8b91172e2e542f68b0b15062a045438e4d1aaa271473f86070c0a187430f86630cca1b7c37080a70956152c0a58519023a135c06a893d13953ede7f18fb71f513ffe3fc88c70e7216247fec1970d2d3ede7bd8fb713122a1c5854fb78bea1c4c30e888f068a2fbc7db8b0a955f1dac5578c0c9ff733044654aaf8ed62abc60c4fb795062a1c72689631cfe3f0a557c5f50ed61df45f78ff1185e39045108e4d1aaa3edc30243d587ae2abc1ea8fce9ff3347c5218ff7921a2a221eac3d51feb223c5cd43d587aa3ea27f9c31f074211e27f8c76b0f062f727f7c3c511650f567bd8fa307aa3f8a0bbca8315022a244cd89b1121a0d841ed8a4308f605dc054819b1fdb055406b8fe9926e25427f3c45507053f8e4478c0c87ab3ecc2fa83450c020f5422483a107ea347c5418a811512266c6aa89631362243474983610c3a187c1ed8a43004a083c0538037096a052c7e543d59fce223c1ea8abd167e2f247f18da5185d3f8e59f85f51c1a207c5418a81150a2a1c6aa89c51d1a39fc30e84f51fda3fa45ee864709d23f8a7f4cabb15fa1c3c38685f50ec63fa27f6cabb15fa1c3c38685f50ea21e0c5ee8fe98b9613e44268f7d0f4605443354fe7911e3f9a7f1c8b30a860f1402643d58bea0d144fd89e912b225945028a1f1502265c4c5861f119e0f54106888f1fc63f9e55e8b3f17923f246164fe39c1a30bc4018fc78efa1cea557cfe3155e2dbc5d08f871f8e2e7c7f2c76111313f1e54d8b1b1b493df600489d31c8213f2557cfc71fd6) (ReplayFast.packedGroup 6 0xa743d589630bfe000c85b90bb91222cb2826c3450802413285cc65d068a100473a8a7514de266c4d78cc91d2640341b083db07b2347c46688cf041e02a417786b302aa25444a98937130a035c14e87ab12c617fc00190b71a822d22826cf2d14ea29bc4cd89af20993b7676e90a29e4f3cb46928f26a16f1ac43598345080239d453a8a6f133626bc664836107b60f6446680c320793f467e880d6a16b316445c50b3814e17e430f50b198fa131c62d50af866e2212675c023004233ac09050ad933e252409050ab913a2c22854ce93201a429e1078c72a14b17e4057861ea13f067c370508b80ea11548458fd9213e22445fd86bf2147426c467509f9fb22df484f838f1cee426c4664e77868a100441282ef183a30641ec8771136626344cd8a7b1d262b2c45c820d1cee305a84fcb7d0cba2bd459a838f213d42861a28a7514de266c4b189af07b60f6410087ab053a016410a815501960d9284fd095213b341484dca812133339c73a5097929a36ca84ac401123a254c73a834514ea29bc4cd89af21220f6a845c345080239d453789af19920f6c1ec88cd119e0bbc7c38e7514de332446786b10d6623342008345135e0f6417783db14f239fc53a899b1c9a197469d908f21162c5456a891d18b6254c0aa80d306ca181c0fa9078a1170e3c845509381a60d92845ce4d211e233c35988cd05de347c4cd8e9320a64034107908a9f0f1ac43598feb0cba3e1a848c34520a60d8406581549f0f39d453a899b1c9a0d142008d3b1f0e0ea45848b4918b6253c847815501a60d94303820f20f1423e2f980cb0c0d3e1e73a8a751c9a34ec53c8e7f14de33244cd8345080222747499053201a0d845848b49041e032c7c34cff8d7a33fa846c5a10c39422e4488aed165a3e1a7cece7514f239fc5378cc914ea266c726845708b20d142008e9320a6403449e8361041e032c44e8b0916923e1e1ea84c78d623e721eac923098e316a03ac3d500ea3e1c844cff51741421e5ce881f173d36266c488c6a10b1ab4841c89117253e1e5d18b6f1bc62c6c54d8b991b163e1a263cdb3098e23da840c70b0e1223da811c6ad20ad01d61ea80751842408c33f8beaa0473ea45be9023178a0e847a25023966e2ad41a28d8b182e08648118d851b062a7460e87cb18361d5c3838729145a25642f6889117f5408e59b8ab51b16408c60b5041983a207c60d407580ea410283fcdad20f317c42f988f6a0b70824157504197120e3c44e81779f9e30fa03ac17700ea0f52662c3f520b518ee4ff8dfe8c072564516872880eb01d4301863b1f022e1a31dc38f0c0701d4662863b113a180a04ac095013209c2301c4552082180c68f906f980a224c618506789a21d7430288871961180e7d08b4916122d2c5648ac7068a2a0c5408a31133640cc3018362a083086444e8fa081272a340498d8b16713ed625889e89f432b245a58d8b1851180e44386030e5a1f2c6c14cc580ea331482044c78be2131c3024cc58cba01d431d8fb50d661ac43568449198a23341a283f520b622741a28b091692419c4cb8c6f135e0e0c7d080af07b5419e1a2905306c2032c5848b491f42419c4d24fa187060bcc7d08108a0cf26c41ed903d07b1409626087409f6b197466288cf089241027cec5970dbd33168208a83133640348298345127a2a244868a81136211241fa905508f20f6c1ec8e9306c20c4c13281f5019622640aa8b09168725444a988fb130a2506831829c8c7722745c340759f660e3c7d980750c7633145a186ad1282270c83d86851b0a31a483e881f1d4722446004b439d462d0c6e88fb31d462c2c3e58685068a2a0c5408a871462266c73f893d20f21ca444387071f9a3e745458c6916013a8e46383f31d263ed44cb4cc59f6601d431d8dd1198a1a8435688c91d46419c4df8685204a0fd483f90771a213a8e1e8881d068a231c1f98ea30d0a3a4c21c899713320b5416789af137a0f6c0a4906f103a41fc5e6881f0f862f2a83fc479063e41f2837c87d11021e242f285a70ce533166e88fb30c7633147d990671506361a834c4d10e5d40965518d1118d24092833ca3113363a4c1fa9068998b0f4446383f31d26265c6648ca28c77083410c863b1686231c2188dd1190a00bc55c873d0ed62af231dccc50432361c6e886b30c7641fc6c4907f0d0a3444837463b843208341e888c70d0a10e4833863b178d419e46382d507e623243568219103a42044cc89bd08f241c418f906720f9420646382d507e608541078219103a0d1432e905306c2032c838906720fa0c7c40f882508f226f44d883db07b232de0aa8cb7053941f64488c02a0cf1df443e4d8787a2328a662c219068a361c5a189410d5a419a5a1d07f20fa2cec66287f9168e207c5a1507f95721fe44018ac1103e2b1283ec6851b163614837cc69184e207c61250679f1a25026c3ca89121a2a0c10c9067178e361c3fc8803204b2f2c40f8bcc9b0f08645e3820d0c77409439d40759f6601d435986ad0c76361c6324f918e0e30026c3ca831462266c74983f307ea231c6e8906920fa2a0c4cd8e9307e6231c3e583f51ba228c48348685068a4034829893d150a3a3454090790e521c1c6c38a8b151a41ba6c3c7cb1b0a31a461a8b01168241aa31dcc651f66086403a86ad0d621acc31d907b1ba2362c8384941918e)))) (q (q (ReplayFast.packedGroup 6 0x369c3318293186a15243fc87c6968719747ef8a8315022a244d8890d16863f647c94ff3896a13f25a1c99b068a2fcc5828ac3179a11241fa83a120aa11e41b08e9307b60f6480683130152083c5a190909fbf19741a28fdf1b0e1acc356906d08920fd41d0831f119a11e4412881f137e26f44cd89b1201a0d8474983db07b202a40bc820f196d3f7e5e684491a3e41f27edc88f1c5322445ff4925823a24947148fce9f2b26d450e4f87874e36ec8068c7c9c53180408e800311b223547148f8715062a04544899b121a3e547d58fd988923ef61fa8ff29f5723647c94f9593620d146088b0515862f3422483f5074211ec23c83611d260f6c1ec900d039a0c4c054820f01ae24cc4c088f31f820a727c3c11d1f0e11248654f878006047446c83d117861a9c6514f83982237dc5e64f7d8892233a714c003023a23647148a89121a43d47c94e958b5217a2714c3a711aa236422a8345119e233468286a70d662bc45988bc318220fd487a90dd104a26fc48e899b12a636ec1b080c302a9249608e867f1f9d0476001811d116a23b47138b87071e24926bec7f10e7124ee49b80d6924b307c5c38401068a24ec4928bf51afa39d453789af19920f6c1ec88cd1c52233a49dcb4916122b1c60f8b8708d610041a2893b18261a9c85e8e7508b2115c53a8a6f14f2266c4da8cc91cfe32d41b0900d041e43147ca4e2985de3e1a49dc455209a180422a90b8823b000c7ec8a83133604746108b7d183e0ea444d87510eb61d8460b8c1d1006237474a411d9f062e1c1c7811c87ab299c3e3426d94ce1cea08ecfd9023a3e0c5c38bf5150609b45a48b09158e1ac4359899b20a640344d38e4d068a11541c08243048a423c1ea426d98622fd41368b868d5706741c1426d96922c245638a81068a224c60285ed20663e3208ec11d21ae3ef408e86a71efe19fc5bd411d9fb23f7c49d8c3f18622e1c541899b0006047446e8bcf07ea0e846728e93185208340e3c76910061cea08ec11d170e000c4788c3b21de304c23581c6848330dc3838c28838f2d24563838f150635542fa861f150e39fc4cd900d1c521b8436f819d03a217247d5411d9512243400190f5179e23746188c3b170e304c08e889318762a0c4cd83a7201a2c245638a871cfe35544be8a81068a30142fa861f13d2187407d84b5038e01ec18a8f7d041e090413641c782362a1c73f81c6823b0e9c6098b09158e2a1c73f8a831aaa266c54083450ea21d8c5778be309d2224c39c873f180a1fe410685f5186e3f6c1b1861f0c3a3f0438780c3023a1aac7be50f5889243c61fa8a4292773ef47ec8fdf1a8218040018f7f16f624ec878889892772a244868a8113622a0c4cd8345170a23745b98f8508920fd46da83db07b211e41b082bd02960544171832301ae24ec4ca50f391262de2878c7510ebe1d4c5ba8b7f09d222fc39c4fdf8cfe3f7a877c893180938a65438e7f1506266c1a283ff1c520d82876c455192943ae2e387d1109943a614983d8a1cf052c33250e583a2438e48e895ea1c30ea456750df8a921f0286ec34507ea290c1ed90db936226f286bc6ad20dd3f6686b8fd8a07b0d141b083db07b2032c0d3903ca1b3260c14e50d796163fac3568f7f20dd43363fc87409b770d141ff8dba998b0d14662407585261f0a001c0031fea01d2841c45506960e6c64a4fe786963f9a814c449210901d6001807520522e448418a8119ce43345d050838006420a86ac3b31139434e467845708b222ec45b86df098e100c2ba8c7ea1072e5c8418b0aa19b2dbc45b87cb11321d443ad8765173234ac5c750838d5a40645c9502996de40a41cd90d3174240a45cb8b1915322dbc1ca908315062a045438e4d1aaa339c73f88bb116e100c202889117261ab42f690cca1072e5c869845521062e82869cf812051433e2bd85e4a0532e5c44e8ba108aa40a45378cc92107347c841508587f6073c23d5029972e2dbc44e8ba108aa2c6456c8a99117622dc2018405219e42144678a83150e39344d38e7f0dc21b7c2ba8db306960e0c7bb811d048640a430350d19636004400a80131431421644e8ba1210a2e5a867c8bb080a100c4bf88b708aa2c6454c889117261ab42f68d1f15062a1c7268d551cfe4336708861f0dc215dc4808f4592be06740e84003800601d4866838f000601d47a290cd96fa2dec863c45521793d160018075218e3d1481ac9a114f639d27a2c4551e8a10047498acb041a305c86688b70f9640d439d50cd94de3324865c8cf219322447bd50c7800601d422a90bd113a304c85e8e7514de332468f889117f13e567e684c70dc2248c0be8f94a18b3c9c06186a7098e1b7c62d8c7d11ee15b42fd8662a18706440a350c1913a304a85ec6a721453e766af88ce9afb39d45378cc9113a35f446749259f3a2492845c1a3015e0552810c7510e7d39de2df84f90a45000e32e807500062df422a838f1a072cd457a83450802227460f8e7514ea29bc4cd89af19920d841ed88cd119e34140bc80a91cee069c6814003a11601d422a8003217a408485150bf8026282a810c6ad16f23e0481050bda1461ab45bc889d2041000e1c780028bff004c51540038cba0d14200904d217239d453a8a6f133626bc6648e93201a0d841ed83d91a3e2334467820f01520bbc359815512a2254c49b898501ae) (q (ReplayFast.packedGroup 6 0x7e00f825f08ca2a2e10c8e3084bf223c616401f9f0623945858a83003e3744164401f954a2ae410c8a8d1516007c4cd8a311c3242ec658838f04bd3f7666886088b4b2c2c33c888f1c522a0c5408a85111e269c7d08f83112e0d14616881f08aa0e3c1c18f771a9a2f7459e8afd181a0414083824504863f042d28c5c9f4323946e886e89f072394326888f04d22c3c61182190eae2af41648f671b9a2a0c51887290f9a30b27b3ce0d18592c3e472864d04d21e0c587868f14c5040e0818fea85931a3c1644dd599122b166988e0c842b030430441038206085486283451ba9273e7c1900e842b040c8518ac52122402c10a90e1139e41ba69acc9712ad285e62d8763201a414c7c38a1720ba43aa137c031006a2be410c826e99db026c04c885288af115c599c825119920364068cec812b025410c8b38958319e4599466b8dd2303c5608d8a842b402c8708be30ec6085461482191a6a402c870838f17c6085461482190ec62d245848ac71fba2fd45858a831462266c85d825f196108563b18b4b159242e461b8e0d151208545a58ac9217230dc40f8e0d150a3a348758d8b18260d145408fc1138a26c45418b4916122b1c7b3868917ea17bc4b1870f0cd53d9e5a58ac91b16304c85c8c370a9a1a245fa87ad8bde198a335c7ad1fc236cc47981510cd60f7a3d6c34507fe052c1ee866b8f5a19aa2d2c5c109f215342d246e9a1721fe4016802f0e8109a637482689c331a245544ac598762f841d48e1884bf1c2438590d88207040c80890908207428c1a2900b0206097c8708ac9169630fc3478ac518522bbc10c867918261a245fa85ef059230dc38387cd0c05361e527884c958b1a3c5a58ac914c5273e35a867918250b2679a84311d4909a604f80a30e09099e5568b2f1b162fe2132c03700661882049c0931661097e61d8c3d04be300c4498c2e84bf0ea45628b470d6a30446c58f5f184d040e8518f7f21220f448708f67150241bc80590e1068a1a245fa85ed16922c245a58ac9158e145c36d8a2f133227144f48b0b15062a145448d551d1a424c38990b91f4230dc609881f20c61c3c10a86630f46152c2a687ad04be213c42683150b9a040c4f780d31b0d097e746825f04d2099c42889cf0b9a017c4f9425f8bda414c86c8fe10206099412f82f6842b0ff410a831b052a1f4c164509396922c245638c2915de0864384870b21760e3c86c49cf868a0ffc849410398fa36cc4e78c5b11e613f40818624a1b30d14806905306c631e663c8db2a177134c3f0903ea173330c2198a62a16f1c1c3e68726a1470d1480590bb214643146eacdd5216e2b3c5848b49179e112485c4a17923a316c50b86c10bde31f486bc4cd0c0942de8628c3b1c322f826ead0c51baa42dc865c449201e42f67fb88ce9bab30ec5e68be10eca375285dd00b214623ac808cf7f2176431485e8999137a4042862c3a907422f3a85ecf7f217642f44668a89121a40465679010a17b3dfc40e881f159e2f3c61b8c3114e609b461450bb889243845e750b9a0220fd47c1c9bf137a26ec4cd89b11992403474983db1f060f62807c3f5201d42de5678bce9eff3dfc61d50a391be4242850c85307e60c3c24e5011979e0fd48085091987e438461e5085875a40a2836c4051175402e0018ff52015417e201904d8fce22e2734cd551c9a39a482b503389823842805c003201540b63b28898a0570eb40e7847c84db1fe43b6826d0f853fb625d8fdf8afa13ba755ce590dc5340e2f7860495eb1c3447d431189ee33a208ed0e303a5000e1888003023a2bd46108b7d08aa0e3c8518d030cba432257acb7d166a2bd41a283d111b223545e28c1d08920fd41d08eab137e26f44dd899b136233248068e9307b60f644678f839a0a233410781a705de261662d881f21b10c464c28311023a115484d8d1f20bd3b7667389a4930b0c4408e898508aa42f4200834521461acc35886ad1dba39d453a8a6f134e33244668fdf21763e0a7efc033006a0e227c1c34514de26bc1ec82ef07b629d44cd8f8300fa247462d898712a642842f9907902aa083c8494f278e761d043c184ec9a4b34941b04d879c9a272483c8963205a182a4c2c31108020d14300898519ca1a9c35984551b0e0e3c8268e7514ea29bc4cd89af06c23fb41ed4d879cea0d141d38f270d4e29ec486908516422b8485b4ce98bee18724c2c11d0622000c6c386ad0d661a9c2008345130a11541c78e75209a29d4537899b134e26bc1b0838307b602a40848ce921153e0e011802506c9261635986a711c610041a283a71e4e3e0c22a8e7514ea29bc4cd89af06c232d480683db07b2030c107815512a6261466488cd104a207c14e4f838d5a41f27b8ce751cb21b7a6c3c31119cb426c5854cc581363dc2188c11d06223eca492c3a319890c4608e8003124a0c447e74b438bda1872188c34511b223545a18ce5062211241fa83a1063e11e44df89bd1376266c4d88cc906c23a4c80683db119e23346828179041e069c3538825103e2bc4598904b18b50c461a28bbf17862a845908ae10d4e17bc6c38a8315022a1c7268963138a39fc6d690e70cc61994720854902a2053c5de831120562f2c5e387f90f0609b43e34d878d4e361a672c34517e630445828ac3168a2f347c186a70bde11241fa8a8119ca26c44e28c2707b2) (ReplayFast.packedGroup 6 0x44b450c8e7514de332468f8a5f225e2244564512d8056003c006800b005a44b41b98dc9145512061b9848106e944d625685509b2317bc6c8509f8d5e427a899c1070c3d105648089b708292a2e3ab8a8a9b2303446c8512d805600b4896512fa25e2272898c02b005a10bc1ba512f87160e4c3698a9aa25b0ee41b9512b88320fa282ac2ff0679111e2239054a253116479451278bde181a892cf0d10a5448e23e817f08f144862b98e10a23f447423d817d1bfd44760c08dfea2370c5c179884e954b1af45525119849e0cb418651178d46390288ac2ab0f85444e2278380a223339c45b871b999a27a438d8604a21f07040dd83eca21b03dc0e2813ca2171c2438588f29fbb13446588363110e3f72729ce53207d4426384870b18e526164c28120a15b42b41b147798ef2007a883c31f14d91de63bc8a109c1f17b40688e0f1be144160a38143036207b2881c7f30f81440668d8e409d2b150c74a8546a1ff073c6d790fd93f21b8287dc4d104323a0287cc00f001a002c3b88a10a1ef134c2658c72a1d7256453750e3838a1b827abc37106de231c07382db1ead3a1e10d8e86a1bb1ff43fd806ca1b30efc865c0eb06e143160348067103142e63c48546a14f10d421b806c9967231c21a843719653596463873b032e3592851c9ad1119427622183eaa13717bc6d650958bda03444ff8608a127178c2a250918972145283ec81d10f941ee0c583eea0e30b441f7506f8706241648289a4a0cb0fac1f882cf088141861f582cf07e1417617581f90535412e1f583ef06063cba808c2310e75403e20583a104323e1a725c44f0686392c630500d95023fae6738fa09fc31d5c383881f0e4e3ece75c8d35945e293a545c7071a6a2a2a7d0c7df116d3e1e518899b0e523e0e444835e9eff34d43934ea3966e004c0088a469c631c2c1a3896298e3084c6384e1988221fac45c4d938e160d1c4f44d91880233461b08cd10c0d36361db8d38822706dc0894d81835a316a6abc38305e20e12689c5f709ee1882679c615032e33ca657cf6d195d2d363c3804b0a852cc6009801500752cb60f38146961b13ac7194af58d72232a578c6b517f92b0e2f7866495630cdc440401f803e197c5c2845515622b067d98b86957b07d415c829c95632b5458a8401068a426c46784571a0a39d453a8a6f133626bc1ec83db034e249c4b58f8118a60d7c0fa82b9043d2a9641184f91aad25063a98b7e8cd707dc10f465f803e402c3358ce50cbe11544a04a8d9a2629ba4a0c38f1281285e6aa8620928325044478b3c928310041a2909d1cea29d4537899b134e26bc6648cb5201a0f641ed8457119a083c0d3881f053a261c03e80330705197e6728455168a2b0c582865f071e10041a28e7514ea29bc4cd89af199232d41b0900d07b20f6c4668d05041e032c0d382ef124e01f447d8987128124b64d98a831259197e1c78bf3168a2b0c5828401068a39d453a8a6f133626bc6648cb506c240341ec83db119a341410780a9034e0bbc493807d11f619d44c38c11053a197c83049cf824626164a58a0c8cd7007c805866b071e11547bf90e116922c242008345139e1ae435d8e7514ea29bc4cd89af199232d480683d908ae23341078984939f3dfc8708b491612304c73a8a6f139e19d45fa49cf88020d144d78cc907b6115c68281a7212926763ef884c925b0f643d088cc8cd7339400f446594de26d43314103931a29ea00fc103003e3eca1e9ccd712c9024e2f68b76803f040c1a2900b003e024c1e98b0d169a30f45e8844907ea0e844e743d387a619e47ed83450d7e1af435a8bc315e22cc422483f50742403c4df89bd1376266c4d88cc91d260d8480683db08ae2334107817918b6207c82543d38cf2304435a907c8127024c7e7426f8a5612e427742679562316a049c8e50d420d1436d90750cd6194432186370c9a024c6c082671b1a364c5ae8be7155a08641d380d105920d8c600899d192e2a2a133c0930cd61934321865111ca1afc35e86b515820e3c5528267133a267c64b8cd715162d8c6d78bec84cf0d1449e8267150628c44be8a8b04de02545b18bed151a2f6a133c345127a207c22b88cd04ce08645458e93145a0f4c51e8ca484cf2be459c8b6317da2f6c62d8f87151a294487540938cd618dc321865111ca225c1a286db1f4224b41d384551a9a024c6c88be7165a2bb41338c010d721aec40f8c651506266c4d38a17048a3dda049c6b5158211940498a82925b2c4c5ae8a930d6a362c5af466b871e23943358897157a2bd45418a31125a41c46ddc75715152bd647288970cd62af4632881f125b23941348ea320f60b22360c92d0d812af613483450d7e1af435a84551a9a2af454189a707063ddc0198619020a09141218963154a1c1c3868b3918b92af635a8c65103e2a92558d08112b12a965528679181d2a961648679156119ae472888f0d1e09a455e8a628127269c38986bf0d7a1ad4049866b08aa0e0c7bb80330c3204141228243124e2bd44b14465a07219aa00fc103003e1192546c0430bda03441d383451c9a251c4cd89630c1204841b18dbb201a133425880fb214d169625e85af0a1911962328f930742432a232cbcd08920fd41d088cf15062a244cd89a7121a419200fc103201641d47e78f830b4a36045858a831462007a12fc70f11f5))) (q (q (ReplayFast.packedGroup 6 0x22128cdc027004a1cba8ccc05f148a1fb28cbc71d1f05465607280ed02dd464e069918d13f237fa4f1c55313c6254a50acb13002600540088a14a3230d0c1c68380a31f1724700518d839a1b828c5cbff070645de07f8b64a2a314dc6ca4ce9863a31fa659c4ab19d1002e0058cb2995f002c65750a78016429a598c00b16612036005880ca1bb002c86e4f3580163cd27e4c00b1f9135960058d6499e7002c6794d898016362254ec00b1539360e0058d82a09f002c8274d99801636627b2c00b1ec9072e00581ca810f002c0434afb80162bea7b1c00b1ec5021600580848077002c01d40898016022201ec00b007900fe005803e9aeb002c6ba448580161212753c00b1d4d204e00588129d4b002c7524ebf80163afa79bc00b1e6d3a860058ea09b47002c6d14d978016365a688c00b1a2136960058da49b17002c6c54a638016298a66cc00b19b136160058d84990b002c6424c9f8016327a654c00b195101b6005806c9907002c6414c69801631a283fc0d1039e45bc092907f122601227abc6b51195385e324813e959f15f42b24a2985aa0cfa4fac18902d927ae3b08753141608c450749b980163d5c46c8a2b11be291c70b801d010a021c044915113ea11a44dc8acf230a462c514883f103e31945438e7f22ee27ac3538e41144e002c515803d007e28443a787510ef6282c1ce88a08c23065434b86130c2214fa8c5c00b1456007404487c70afe45dc2b25185859a0aba567c42f159e0dba4dccacf085e0dbc0058acf1eae23645158e17085e021c4dc82db06e246145078231101a0cf40c6849ca2a32b3c7ab88d91456237c5238e17003a10bc69c837122a22a0c726800b018202144dc819522ee27ac0b783ef059a3a9c8938a5ca2ef002c4dc8c85046645da8a8c00b010a26e40ca918b0886347c8a8518b801633dc1f4816f059a3212567cf5711b228ac70b801d07160ed45678a0aa3070b341ba4f578016385c217808723063d5c1da833d05ae231a7abd183085e002c4dc836f06e20b4c0ca8ea71eae03c28c1c00b085e460c4dc918b1e6a385c463880d0b1a205416d836ea307002c21789b92316385c00e838b077228ac463880d2305462e70b801d085e064425383b9076a28ac7f28a0aa2fb46145074e17885e237470b880b118d385e0058e17076a26e446e842f118e3444401917ca31306440f55187831605ba70bc8dd085e385c19c8337118e200c11b836e9c2f002c46e842f1aea129a6c0c3b51c2d16562ca8d80a30b391400e518398a6283a8c0c19522ff0dc41ba83bd046d45f611b819506e945ee2f68dfca2f306541b851779c8a283a164c00b059107e60fc8248a2eb1afc22988d098e3134c2658c70a2e720b43a7459f8c42167c30f42c991be0b2210bc217042231ca8b8c5ed0c1208648b784cb06c60d9c4448349223a1ca447d82c7123545be109834706c545b62f6916b81a23f72821c64d159140d63c588b2996b40d465a45d190724452292c0432086174429251698d6a3832807c757201d3f763ae84d119aa3f728b3c4a1093a21d447451638bea458a7eec2191fba222465851658a0a15028b1c6b50c3d45862ed887aa2bf1ad4467513b8bea1a8c30f50778bda18826fdc5b90f8106860cf81a1119d2ae623c88b91547339c4de4a9385e22a4a54dc1fb03e60d7a549c2e508f1264e1a785f313d11b4e4ba89928ba3164c2e8402f8dce16542e7402d898631ca015c9a500533334708400f884a0dd2006c4cb0c09002e005913b15360e2c369400b801e00340059077145644ec54d802b001e0034005802d06e600a454983bb1416226c3ad802f157100a60148dfb154545765418d5aa2b70c7c2e588529f8b101c7e25159880e0d7c15e8478816f032c05b51578c6618528aac9bd22a7339c6d5515194be224c508514f92ea09228a6c30b08cd452e205844f06860e345418a892293266c4d3890d06be0e0412d9144a28f1ad47ce8daaa27741dc89d5145881611e2226c343071a11340838382a077102481d51438d7a13e430e513b801e0034005913aa283207c466513f8362046289ec4cb11f544ee7138a2aa2731a8c6f8513781a244c61b0912f9336267e53a8daa92930c141f8451d81a217b484a8361132e267c6a789490a3927fe06889ff1b5d37ce2f78daf0d6a37ca896ca051aaa339c4e28a8311760fcc50c50f98242268c1c24ac991c61e244594029805241dc5644fdd84321d747ee504d9a4a22e2014c029005600b47138a9b08320dd2810c827124500be017802d20412b2e46e88c6835711741c181ab119d2ad63f488b6955b02a40a94aa98822413254fc3931d15227e3c0873c8e4725944468cd7134218241b18723113d286635388cf0cca110c0a483ea936f24044db4029805241dc007800d001628ac52a800d0016003c8988e2714311de64478a1080532a7c55a8029225a2a6a014c00f001a002c0148779113a28aa3bcc029080211541a5800f001a002c3bc86370c8619445568aa9142a03fc068906e8ef323941a98455001e003400587790786282c32f800f001a002c1e183c5142a43e4007800d0016282c0148353069600bc4488aad01fe40541c18ab9134a26645654779916643e41a9800f001a002c3bc4029805600a41c5839107262a4c5648b2d8ca22cb255aca9f08aa003c006800b156a) (ReplayFast.packedGroup 6 0x364259bc38d1c952cbe1c88e0e9657025c8724b279576407a591c70723712c5e1d08fc4961b20145864b138eae42ea52dc4b31f4d243e25b8fba8b2b16e47b0409b81361652134c30120b5044e1039184814702f408940a1898214f204ec0610026004400a8a10810701840098011002a296a040c0611a3101fe009904e80c7252c50040619c06020c040807f23a201845a591e51cda47941c58db9164e018c59d80a1013a08c43c3829080c3018c59d8db9164e09a459b878311222cbc4878b231d122d3c03089f71a9e1ab4051490f9b7e2c5c1ca91e48147018c59d8db9164e243c5958891165e17b43c180a3013a187427a85450ca637c4589522988aa3dda90fc3f301820dc2030c0610f9636e4593806316761ce490f84e91655487e0318b3b00c21f2c8e5d1cb1c21482e00b822b1d4147fe2f691eaa393102c72bc38d1cad371e0e48dc69ba3346c7004db99ba236e2819c42f159538fe35386de9b7347fc5a54b4794ce0fa259fc7430f852c6e3568e0c93871ac467e406193862cac0308b1b165e37445a58e3f168e36e40318b3b1c9a384444c84c10ec22cfc6678b169c7f09a459b8dd11696270c5958b1b165e018c59d80a3013a22dc6eb91c914ea13d432a8e4d0efe40cc2a04b1b963638fa4eec76313b92c6e03089c31656018c59d80a3013a22dc53a8e4d113a482c060860d098247fc44c8b270ea2151c39f863d06da2c6a905c38b00c62cec1b982311cdb0e7458b4061a3ca22dc53c8e7f14ea3934736838b0106020403f90d113862cac1348b3707222c4c03086530c7e2c9c5978e110d5a406c6eb4e6d8106020403f90d107262d2a6dcca75116d36061fd91069387018c59d8d81169636e47368b1301021e1490f80a1013a270c147920b04ad270e041808100fe36fc86883c31646270c205844f195635626dfc06316761e14050809d1b7d37262218d0e9b03018c59d8db91b92089490f8d81113937266e48db9014202746f28290a44f03ac912c3bb06e536fe1188dbea447100445c52218462337290fcdb900c62cec3b780a1013a020403f8083111e2d2c6e482910462474671390d09cdb192c1e391d09b732c5c6dc8dd116961d945938e6d0c92435458949c384d22cdc35689c2a43b113c8c8461b8c3637c290dc8e31fdd2a8e1fd8cc71546441a665c38f043240fc6658e92a423081c11b49b7841a10941b74417936e105a78fc2ad0f8536de6668a2f1b6d3c3e00b80f29bd711146f54e73877619240758ed29beb01140658f0e9b6f3c7c3024b1f86860e12317c9c50cc5027e26891d880cb1c2c0f9872880c7020c040807f00ca43446e88b4b1a822c4c44c80651ba22d2c7398b230e26018c3a8875b162e0f049088df480cb18bc5a78dd1169639145a380651502339c44c88b70ea236dc59f40659ba22d2c7398b230142027c58f8419243609a459b84431a3e019258fc269166e2c7c6b38064a437372424e5219876e432a317c7130c5d3b861a18ee0a42f398446652159cb222da6ebc6ad0bda375a23fd0b921221512160c2c1058e11fa909c5750dcd4846905823aa41f1f543838dcf0e520fcc106836ea41b1f8c6d94f53903e3d4c75c520b814202741488205051d4826148828f040a08ea903c6a71ab148166aa915ca407095c1434e0586860d82134ce0504d219443278b4b23fe2c9a900c8cf035306a430f51ff81420274040807f0106226444e87510eb21d941c58b3b162e0a4411891fd87264342134ce73164609a44728b4b239201928fdc9f71c9a332453a88cb1132211e42388b6a3f3103c45d4e739ba239ca8e8c89123a1018604f809d00c2051c0a280b901e533a618b8ce8a3ef198c45b85490f961f028fad11109ad47ce4538370a3e30e5c068840b068624148f351ef904a47b622d88cc81fb03f435f861ea11b168c8464cff9a9e332467f4e059c0a2c4a8f5ca83150239346738d690c09331e1fd88b896372c4c1c583ab07662c6c6638b16a3d3103423c51e7889e32528f2cdd1113a2d2a024c0490249478e4ad81d2a3c305ac1f751df8faa1ca26c0c0a1013a020412b839d07320e4c58b8b231b022c6a8eec9ef0b9d47663ef91d89ca31f3c72851db954611ea69ac5cb09a2213469a8726a3b31c9c64b8a77116d475e4f489a5192947565028df0a3a717d47d7915ea3a3027c04e807f238d473e22d882511a147366648cfc925f116c4128315048a24ba8e5c4c10e7135a62608d69116d472630b889d013e027403f838b073e2c4c8e3c145028e02e408c51c58a8a42442a351c38a2a12f43e051c18ff613843e085b7097d46fe19c887ca37b10cc63451bb884a0fa28dcc7cd0f5d186e445861a9fbf315c7ef51b7832a36548dac01901e1436e222834b14da436c1ec51b3855a1f1a640c37306de064c64051b186de46be210842300d946b61b9836f0e761cfc0c9858b19030b7403645a18d5a232c30e85a109f91ee63dc82db19023afa599c2ab07d20c2c3e142e785ce2cca202c8b711761f942028db2a3570fac1f88197059e01b28d4c3bd077e01328d3cac3234b262c54351a38b1a065c03645fd8bf617f28d0c9c50cc62b0c467859d034a02a40bc82f5123a249c62d895311f642040a9835113d1467e3478ea51a22377e21388c68b7f1fa46ef417f8b8a1b7c37085bf02fe31fa8cec8dd0672)) (q (ReplayFast.packedGroup 6 0x22648a08c36a64b1ab460b532386de0dd41dd80f0a6431d14105531f987a30fc61c8dd518554c7667d89f698a7305c6298c1e991330145fe8c031912300298dc9a511322dac7708c04a6332e845cf8b99188a314a98bc531262b160c2765313810e02140448e470bfd4c46036855b1ec54c3e3e187f51e6e49968d79264836f06f40db83f0a61b0c1c23340bd836e02f408c525991ce4962985c231076a0dda531c68f14c54c2619c8775051d186e50289a50c353f7e7b18f371fbd4c1e70886050bde2fe2982c4d90a8215ec25f530380da4b1c43a5301844648d26bcc5e31af14bd632092f4a5ff4bec07585891d4e429c97ec22d06ed3f4e0a58fd2a5f703ac8ab52f9860e094297bc43d0a814bd63b6926c9f6736ec3e68fb2a5e7100491192f182060f6a077c61515c603ba977c32d050d4bb6068904ca5d7102c23d52e985fa2202973c5490cc54b96441887b05ae0cea971c96b12354b862b19274a5bf48e41f452dd863e3b1296dc011007d297e00a80110026297a96cc19501e10cfe147828d05a60cfa96bc2d3067916a62d4850ca5ab08cc6408740a5a71414316525b865e21fa15cc1f305d60ae492d52d18782079c0a04d1d9a3a1b8a967c5ed13f54b3617d833c9e7f163446c8f3f09460644635806c9e7f163416b8f3f00d94b2e1e1849f09420ccc0c8806ca04320a481052c98eea467243ac0e706e1219e43a886705bd4b1e216842b00d94b16074806ca587102c549847906be456412d925b8492496c10f52c194d209a295fc4791a2e0d7a95ec4271e654aee1cf839916ad4ac66d192b12573231c34890a6a56f10bc1b788c705b6163440a52b591b23f22815c31f20554ace111836ea563202485352af87de06e40b752ad883a106c03652ab8852109c03652a98a9631fa717c36f1c5e0dd28cfc8db233d4a9e1ca834d0486444a952c16f00da06e421382a307d146f6611875b1701018603091bc8f7301843dc51a380c2468a8d4c061235146ae03091aa9903018464051b180c246c28cfc061233d46b603091ac85930184164400b80c2002a853c061214d2036030880ca1bb018486e4f3580c23cd27e4c0611f911ba603086e89acb01846b24cf380c233ca6c4c0611b112a760308a9c9b0701846c14d9980c236627b2c0611ec9072e03081ca9ec701847b1401380c2004a008c061002100560308014890b01842424ea780c23a9a409c06110253a960308ea49d7f018475f4f3780c23cda6d1c0611b45365e0308d969a2301846884da580c236926c5c0611b15298e0308a6299b3018466c4d8580c23612642c0611909327e0308c9e99530184654404d80c20132027c061009d32860308ca080db01840364c8380c2320a634c06118d14a8e1638414a30f0fbc1f481b9230d4a863b988330a0e1d3a94fc06100fe004400a8013007e1d3a94ec0610d0219f4036529b831e432a657c0eb195d477e38391dea5330b6411d529780c2429c463929585b60dd22ffc061002a17fa949c8f718fa0d1c58b529180c23a9c40b528f80c208c4808873f0b163202946c44f1799179e38285850bcd46be03091ae995f01848658373195e4a2e16c8197087d4a2616e82db06ed4a1e07383b706e14a1603087770a8214f4329804ca507018463487c2a17f018400a90bea5033b0c426527f83163f8279dc1c11e7549f600c801709e201ac11d527b80c21a1c345806ca4f31ab46fe52779886226293ac7c70f820c141574935926a24fa939c303055d49c603086830d0a429c79a526f80c2236454e526d80c213a439c873f15c6163416d806ca06b0f0c4719034a4d716bc25e8564a4d3006c2af82b09fc306dc7f052678f9e2e72932c16307dd498e15387c2a4c31e34725525f9a36347a92ec8e7237d496e4b88966a23736cc48d892312d6299488d496d91fe25b292cc1e70e09495e0258658955b19a433181a7155949563c68884a4a70cdc253525180c221f419b8ea482230444042524f837a02fa23fc47f00c20a0c026524d878e3b4a867c5a7219d492e5408c64a49311541a58388a48f17b472a524582160212921c8b72483357c6ac523f90fa48f6165833aa477018437a81e51e6e2202059c0b302a548e614987b0a46f3a3c6af8cc6a46b0934146523388aa48c64f4922f9502234a916ce5d1ccd48ae2da8080a3cf01842b1855b02c605ac03687b9010d479666391d19abe3df28e0ccc9136a233c465866305ea16745244d9b8e0e366a8dcc0610f12178c3268ac9078a0f0c02690b90a8a12e46c751858f12193429e50eb86962e2a872c57f0acd42ee35186de9bb30e346ec505b8bda413e87588b6a0532ec410c8b70a03f019c34f500f976e1f7c5d84fe1817a05b27e2c39720512cc6030801116613eee2c2869e9f4f169c2bd85e89f4b10f4339818b0b121a7a7b0c1cf21fa36b2482c905192929560308013002a004452a4e9d8a2a3a262a185450b0613c2743c2fd051d39b602582909c97012c1474e0f861201fe030807e9c07403c5c049c7910e271a6dfc5ed1f49197e12c865e9b731f347f0400386a6000a6c8c39723cd2cbe1a18b2e9a6b1e6c74e483d8fb23a1a41dc061030e01b234cc83b011e20f234ac69500d21a6268cc7551a6931c63ef8ec4969f1d5404f4217804a085a5a5c02518e1007e1a9801e8aab15548e04b3b868a) (ReplayFast.packedGroup 6 0x19ec33c801500da0c0c17e82df125a4b1c23153d583824f529f3c8d91b154f8e36286ed0dd64ba400a53df91322f8c61d8c1f27b7440446753d3a6da14e47de87350b121d443b4876f11264ec40e0846326ca11a496386d706060bf416f93cb8cf601b29e2cfbd03824f2c33a93db26da4f2c33a8fbd0382224c9ea53a5a78a4e9445b53cb9f7a070429c87350b121d446ca8f270eda1e1c3bf93cb190a19e49d890a7001623c4246846906060b7a9e5c75127624d4e44a86c320b21a7a7ded3df1f7924b69d79353274e38447268a7517364f144968bb4a78b39d49dfcb9f1cfa2e7282cc19520b13ef629c87351f7a19d430993bf0ed6118c2409362a77f1d449df8ffea6cb02349b253bf8cea184c39a87510ede118c2409376a73b2eac07f8b549f7b14e439a858908861d446ca91511e4e14ac299876d0f0e1dfc9ce86790d0a4f8c7de8d8b19b2122c9dbc36f27613ef6478800b26ea2a24486934d17722e1c61d8bcf1f7a2e829cec58908c64e740ca869f09124ed4963836e891312242458704a73b4edc23153539752007c5c85059832e0dd2450c5b9002914e629c939d114134060e084689143228429c8d0127a6184c26d9353253a4f14046808b277e4f2c82c4f59854a3d6400953538f124d4a9dfc1bd277d4f86008917da2fa28aa9e8c40107f62e329dfc1b9017e02129dccbb112fe2f1a450c53911424e760e0866d277e11a2450c5390b1209bc45085370c5a06f49e248a18b1213cc7f686810c1e4f8229cc5390cea22840e093d51122228435085390cfe110c260939ca63f4de47ce931ea5d30c2c9745327a58e0dc2450c8a1279a11a2680c5891fda4f4427748a1811e34049e888a09bab238c55848a18a7219d40478d010116162413786810c1e4f8c33f84c109de22843c78777115619cc0b68a8f26c1228604584430ea2118c9f393370ee61dec6ea8673201605b49dc92c7243208344504c89a64e314c3568c88a7cf1d449ee93e58ee63ffa9f1d3e10c5a34040de9364a7c318b47f08672a7bf006425d93cea7bb22649a553cd811a06e46808672a69730a461f91d9187514e62c484c1087a363c00c93cd0a7219e433981c126964f6e44893d5a6ca1b5a9a5c1c1269611a29c7c33727194d2e33c8c850ea21a840e0808f0dae224c99b82fd0606110c2318cd905be08349a588cea6d728d466b889917ea384460245398b1213cc29c85371b1e4e2422184c10ea24f4c0e0936b002a4e3c36286cd0f121ddc99cd3d526714dae3a8936b0f124f663bb93d798664f569bc9344a6d71d4499982fd0616023c0e086a108864dac36b86ed11024de47cecf9d116d4dae35084430ea21b0c449869f032a06449a28c3126d62b9c1c5878d028e3da29e9c43d1b1e4f4600c93cfa79a19ca9a2d337116e4d1453a53cd831606e40b653cb8e8621029e4d1af06e94f1e5c28bcd22962e7a9e2d37108d14f0e44c85fea7830e7c5b153bf86161f029dec011113228aa9ddca9b25854e065dc8c37187e30ec9c08ba0a7734b1c724492d97660d14200892d24454ede24093b499d74d6c2f68ceaa76b2e6c00f8bb2a5e70d1497953b3a7621dbc9b653b1a02e4dbe5dc936f170d15f62be84bb09d94ebe5dd8b890cbe2e8a9d6c8991ca14eae9638374a7532ee45d0834507b54e9e5d5801f172533ae3e78c00952333ac54853a5976a1f3c5db53a3a6b22eac6f88b54a7430d141fa83da95f7223c04e45ab8d4213043a886d715f616e42d584df00da223c4518ab1268d366e35084c11b354e7e68084bb011140a68148b8aa73b1d446cd4dd5976a2ec45d58bb9175e2edc3568dd49b37233c5418a311132366a9cdc70717694e661dd8370a72f14cc2c185e4a72b004400e5393988a0e345e753918ee64db29b5d36b1136366a99ccc2b18721c1c99c538f8d42233c5408ce7113230a461b8e67187d4e3646e8880a6cf02ec9b3538b931a2232728cbf5187e30142f68e50a71314cc2c184f2a70f01a4035843ea6ff1cd49bf5385978e102c5cc5383988a22729c0c7cf24454de6573937918554dfe183937d8552082a9bdc6a1266e308c4678a8314621c9c573937998721f3461e4db998462e046178c2d1b722f229bbd00b202e2ee29bad33f119d4dce5dc8d4116a94dc618583030f854dbe32f8ba0a6db1d447ff536b99f628b29b4d00b17754d9e0c3816ca6cb023c23453638f0a4d868058bb2a6bf050c0a2818d01e543c660c8bb317922e6c8788b64a6bb17b46028e2717254d6e5f985ed18054d665d585ed17514d5e5188c2326ab4cdc3958d35173a08645c14d9b986e30a46cd8c3ea6a71dcc44a48a191424d4661b8c29187e301460f91df1a62347a450cf6911414d3e80b8c30a69b3e14450534b950628c4395932ca693023c046837501e236342335347a68e30ca959c3bd25654d1e99b8ae7185e3d9c541934594621c9c6115343877a0dba9a0cc070d5a3082992d32517f94cfe60c86ad17fd4cf660186ad18394cee5e48c1917fe2e046168b6516363fdc8155177a2ee187a99ccc3d180e30e46158c210f9a1c9c6988b1aa66f3734611533586661e62728ce5118754cce44c8c3e9ca330dc7288bf4a657300c60e86ad26554cc660286ad183d4cbe19982dea65b22646145321844e4c82995cc35184e1c1c46793299a621c9a993ca2d1992))))) (q (q (q (ReplayFast.packedGroup 6 0x4c86990822727894d462278ba4a69340dc1ec5345854a1f1a99acbc11bde2f123cbcfed0f2e20b43e0531ba6ce0dd2875c34321d516ae6008c1b0b56347a7c2c89b07160ddc7c24d31977230a461b8c3f0faa2c2c6988bd2a63311545dd513fa72218a2731c147151e44fc0a146298b1213ba2d5cbb508922f2a29cc67f1b1d120633a8d8e87cf34d480143e3a77222ec7338e9e814713043a884430b1212040518629097612e4450931b0a721cd426e84e30efa1dac3c286990b56019c1f1801508ce3bfc20d869f0d8a19cc2dd83e70b7a0b7c1878e63200f30bc40f8c2c9cc723345428e8d10a630ba1f1c44327aa0fcc1f184270ce61a847318c328b57110c642806d02c6065433d867327921a844678a83150239346738c1918664efc6d585ab08be00543668bef1c4738445ff45ab950e39fc9e38e41177914e624086291142028c2608e230cfe14e49bc8751111e401a29cc481014618a4711929d0c2619d4450931b00361e2c29c8467083616ac11c8c5387720dc22d5ce23253a1204051862911424c6c25d84b90cea14e423388910cfe1a0400d80190b56314a29cc8a30a71388e2408629114212ec0518589098213cc3c487770ea2388c64793d6a02f1b142dd4c8f884e323a711c443190a01b40b1937b0ce518a605184810b1232243148e230e6a1dac7938fbd2539388e31485890146322424084f109de4a743bb8fbc8c5316240518c890902110c80b87350ed61e143c18f270cea184c94e931b279218a4233841b263222443388b9b07de0a8c9ba8a1115062a1c05f89a71cfe03dc60c834307060e3c5bc8b751c462e1298cc4430ed622ac451929d08ce106c33a87830bd64cd498c86a10cde0fbc16584a7038a33ec50e8c1907ae1b8a98cc6990b7639ec0098a108c5312040518589202e1cd479386130cea18a498c53359122144280bc58901463224260875109e213bc33f93d8a00f4d146194c898efa1e2427740a38902110c3a880a30976322439a84dd200e321433c84271b12405c478848d05be0f9c9a8501781461204450931b19121cd48038c85084e4f546c28466a00f028c64484e309ba1cd424088a1263612ec2c484c10ea2401c9bf867b00da4cd47288895003219ec03687510ede4f3c9ea80152692405a9eac30305fa0b7a9e7d1af202d4cd6361867307ce0f8c16f82fd11264cd423353cd8f9e2f329bfc4430d3e058c9a8c6730d424f7a803cc890e6a120405188a1263612e425d8589200e19ec03693e318a719cc1f383e305be21dc629500799121da42c484810146138c3c087350ea21a7c0ca90069913120405188a109821d4464493510cfe4caa450c4bb0f8e4dc462b83e70ce607044505351a712322405184b909761204260875126364d449e68699216e4dfc22f80150d9a16ea9bfcc85084e19e49bf53cd8ea24ef644990b7a6d64cb444c8c37216e30ea9bfc8f1118d4d4664484c10ea24caa9a5c0150e8616ea995c8991b3730a461b87072695322605184bb0902322494e8f490ea2366c7ff531f87262e626cdcc890cfe120405184bb0cea4a7498d84430ea24c7c20d83371126366c33983e705be083444c9350a63f23b429c84669eb32f1c6b98b989e930a9c3e34c898b124e442794c5390ce0b7c97488630a1f16ec00a40a38ea2028c287876f1ffd2cfe6de8c308c5312042c4808f26fe021c0b580bf0c5239ea287c58901461d44277877b1ffd028e287867f0cea4a7430984810b121d440518b3f08be1184629873509d24f243cc889319123d247ac93bc9913405c61b8be31876301460f8c3f103e1f3c5294c5389022cfc287929d0836118422f80a30cfe184c33a844309821d443c9889318a63d247ac93e098a74de498f93dd2656314c80b824098a70dc41c58c88967f028c287929d0cea12042c48c5309d21e644498b3f26324d4e233931b83824f3298cc08f01164dfc36b8e7b010d314e2c484810a1e184c94e86750cfe028c98d844309821d443c9889318a62cfe1538b3e98a74de498c931f27ba4cac9c98c530d5a3e467c88bfca63746bc9e482cd044e0fbc0b4816b010e119a051c50f0c2612042c4875101461cd43b49007a7924d3a29cc08f272e4ba2051c50f0c26401c24085890ea209bc27787730a724d3c44a929d08364f2490c82cd07de19bc051862c8a73162427787730a6609bc287867f0cea401c47692e9112a119c0de81c10c59143e80384810b121d446c78d950e6a14cc3b687870efe143c29c4fbda6e20a9c3e187c711d71584420450fa69e19e48d791b126a60dd424488eb0a1e0f3a29cc539269d34060448840925b06f459845398b1241648d8869f0016122c478450f82661c12240c5890a721cd449693711a02143c3b587851e4e19d4309846309024d82680c01b1f7a16540e080148a1f24b49b8931b0cea3404287531b925a14e49b88d950eda1dfc9ea91518cda1f042dc8840a00f183c8a8450f925a14e49b8873508861d449ea84e90c26183c33f929d08c64d9423481bd036612049bb876f0f020ccc287884111d218b43e19007059e129c1e0931b19ce22649e78c3ea7d337bc5d553d59b2a4544295876d08d206f49e9c62d11294f3e5dc8e7517414f1616783749f7b00642b193ce925b14e439a8589088613047de81c1278a138c9e9877d0ed61e1444893d50d8a) (q (ReplayFast.packedGroup 6 0x19ec36286c70dda1bbc276806d282a005400d8699285a2a046738bb528020ca42518253059e0c325dac78528a912661f3889107ce1df42c4878909e619d433f929d0c26322400d878b0ee219bc35080a309821d4457f849923560ad4a0693fb0472402c19b82df26d20fcc5da449987ce1df42c4878909e619d494e86130f1632243b88c77054e0b34a0743e798ea12641f394671f0a19e435084c10ea24c7426e88930ea2226460f8c3b17c6390468d942c893339747c28c7509821d4485b83e70cf23e142c480a30ea24cb424c88f100164eca24ccc751f0a0f9c33c8aff01461624a33801b265a0ad439a8c850ea233646c582df066612649db532d8cde46aa7c2ce5d0b121d449ff93e509e50f9e72e8c7528ce19bc3508589014613043a894690d3e06540cb83e726561d4439a84dd07d64db43b78b3f06ee4fa41c58a8119ce226c61f8c371cfa30ea59fd00b27e24dbc7238ba687cf162472e94690d3e065c0ca806728ce006c33780a30ea20f9c27987730f1a08dc8d58b3f26ed0f9ea3483e718ea519ca2f85891cba1a7c0cb8191032a019c00d866f0d42028c3a887350f020fac15994431f090f9e2c48e5d18ea13043a8933327fe13cc996936b0ee60f9aa34c75109821b0c72e946918ea4eb2a34d46728ba1bb437585890cf601b41958881106a4db2990c66f0146418298ec6a11589397672e867f28ce138c63a86a109824c8272ec66f0b12028c8d54c75a8ce19b42c4875118ee37ec3c9945f002a31d472e86a1098222645fa8c05177217b4302845526393976153806d032e3cea63ad4670cda37ec62b8c750e86505263ad4670cda1e4c6fd80150cfe31dc94e82cd05960b3c1538613036a315c40e86a101461d4457b882d094631d459fcb3f06ed31d672e8c3f174631d45e84e5d9cba500aa33c66f0b12028c8d584eea8cb0a8c1f8546381e229faa30c3b906dd517e36686cf0029517636286c70029516ea1d801b04721e5426c9430a8b3223ca168a81150e339c73f8c3328b24de445b5459983230bc7208ff0a8af10641dc943ea8ab006c3b584e10d32094c036829f061a514e16a83e8a87f0fa417c849ea2db2f7c5c18c01173a2fc48b68b66a8771cd42709431a55a4f8c03653fb98664d5c54193fa976b2ed469a8bb093eb308c6199357150650c4a1f943a82bb4b1c4fa837506de05741db80f0a63722645dc8c3f186e30a49988bcf0faa47924fac9f526352b1644c8ac49a63459c3a8838b113634c27c2cf85177230fc8e88bcea8871e043b483310946217ca215451972208645bb4ac5986e30a461d87cd1589245e8c68916a89f4ab41f44ac5986e30a461d8ac517a5513620d93e2a897233ca188e0d25194f8e14f93e2a893113c5e754479ab22f1aa22cf5516ad510e129830ca8832884370543f973630cca1ec40b179150ee69a8c32a873226ca1bc399073a2dcaa1ac2f907d150ce14f83e8a86335645e5542f83264192a16d00711954d3e3a8934e8f2f1dcc3ba8796a857383440f8ef2a8530a8c1055427a00e397299dcc2f267650962278bc8a8472f24617840b1e35508615683f0945713bc0518a2b0b12184c94e8ee9a35e3ba49e4541f88324862a0ecbc70faa2f2a989ca2726260072515c4ef014616246c78d95235e1e0c3bf83eb02d628aaa0dc37502720dba69acd3518b2373aa0ccf1b185d4df69be8012a82f46cc04494158f821e4c42053ef9862322c5e44a2b8e6a1e1c27391af27920fa41f5883b054628ac5058fe5003913be277888f28293ece80593ef27e22ec45b88b8b174a207c7d94aff811e2bfa842d085267e328aa0ad4090c5213bc3c7941726c213bca0a8613253a5036455940d05b20dc2842cc3315062a24518890d210a34d46115417a8121202a0ad4091b1d504e5378cc918ca2ecaa08d00718ca2a244868c2f1702441c5e4540989de1e143b587352812184c33a940fa6c250364558372a817007c5cd540989de1e0c6ca4a7398462e045e48a731735501e1ba836f077e03c2277c58909de1cd49b687690eda1dbc6ca86130cea37945dc94072756402aa03cbe31876307c2e58bb9179e11244498c1f180a497e92f8e00a3a347444bf540592fe357c747540391764f445c58dab17494f3e9e893cf171550066198e9f917622dc74f87cf176e25fc5e653ff8ed24db2842cbb51872306c5e58b83210a2d9a9fec87709494fee9f688cea7f31f3c75653f7a4462e6a9fac7cf109d4fa658593e917694fce3b6936ca7e32edc00f8b9ea7df2ed400f8b9ca4cf499c5cf53ed97664fae2248bc8a7d338345db5335a66a3a3c9f48baea7c70ca416f4dfb8ac237ea9f0cbaf0d5a2eaa9efc31f21b54f768bb8bfea7b330046f88b66a79f102c5d24b359f9a2cd29bfcc4d177d4dce9b98b8a89df14e42774dfd869637f205cc0b9007513be24084ee8f271f0418287c689df1d4427787931ffd460e5858bb2a27f088414350e18542021c125820a951f385c0a183c103d91e4e3bd862889df13bc89f8d8f0c264a743c98a8f0e861f0c1679182951f402c9b78b71171643845db44efa27e13043a884ef151d4dee116836ea6431d4444c8d309b7b17b47bf44ef8b1213bc3bd933727b92a3e89f84c10ea2363c309929d09022a3c80593af17622ed45db870723b12a3e3a887932642366c8be8dbd151d) (ReplayFast.packedGroup 6 0x1d02698c41b1dea50a2647c3b7260517fe00885fe958b20c488a49f58cee4f2a439c63924b11e5e2b0882f0f811d1620888ba8a6f0b6494e44ef8aba005224cc06b203d0f9e1f583ef06060ac2137c2d90881028e095888f014506be1dc8a7e82bb00540b48672814704ac051867f0b1205742798773035e13bc44984c10ea2126485b415d814619fc33c812b035e13bc1f384bb0ce600642c487510e6a1da43b793b10016057447841af814619fc642812b0b1213043a881af087a13cc7a48773277906be0518c85084e19fc33c868502560f9c2c487690eda36242f5857d09da23c433984b9287605a49a540a382560f9c051853704de13bc24c8589097619cc0c5801902da224c0d784c10ea21d1433a87970eea4ddc98d92c722ce34c41c5889b26611d16260875109e61dcc85b426f81461d1494e8fb30e8a04ac29b88930cea4a74260826f0ea23d243cbcd9b158a4cf4722932484df1d141f3867302d204ac2c4853704de224c33a80a3253a184c77487510f2e1dcc3ba8629003608e44fa92ad066e4f8c00a88330b7616f443984a3038a22645c38c29187e307c61b8ba104321b9c8ef8a31144127d644c8b87187e307c5e78c051742452c6ad47458a6e162409583e709821d4421e84f30ee63e9433d806d1e924caa29bc0a30a6e4a7427184ef1f6614dc095876d09c613bc94e87690e6a0f9c339816b0e8a50a4989453782561da43b6858909821d442768893275a12663a18c56825714dc9b68c7507ce27d42c4812b09e613c43c78499087a19cc33c86850032323c0b6808d282a360a647d36d0a6e323c6424537a64227d42c4812b09e64db424c84f1003214dc9c4843d07ce3e94339867b02da02340d794150e0a2394619900728260f8a990c9f50b1204ac279936d0f1e12642789389087a09bc1f380a309823e94339867b02d201b47a486990b7600546dc88e528ae516a74fc22d2645346e5e7840b174104ae74f89f5025650241f3936d0d0a12ec3398589093231d43c2801902da022c1a0801b011a321439a9415056a346a74fc58907ce27d40959409097613749b684990032028c339818b02da01b434f808d035e505474f88e50bce22c425082d509493a7e6198e9f200e29bc6648bc91d1e2eca916c8a91146179a842d0a72835143e5dc9405179d04ae095873513ea0f9c2c480a30a1e1e0c793857d003212e4339818b02d201b47a48a2b210a109c4518d88a10b062c34c87510d3e1e649569431002a16ec2de86ff1b1630bc1878c33210a401c4295085949e3f866738d639cfa30b2515d1af280d1e666198139827214ce5378cc9179214ae8038d628a1f04ac39a89f507ce1624051850f190a1a1433c84271b1223c4a188fe10a5614cc9998699145613743a88e7b0f313f862be84ed0bd63d2425c86990ce616ec0b480148a1f1624051850f00da058c8d54a2b9f6616ea287c50f09ba28ac3c3934e8f334f0c0b494650109143e05183e713ea1624033869f0afa13b409587991e921a6483081690a1e12e40338589255a50ec19980150b761bf4433c6ff0945143e3a893ee827322ec45b93bf1e8e102c9e6412b8efa1cd44fa83e70b121dfc2be84ed003212e4339818b02d201b4095850f084e3624439885f2642219a095c735279246c4078813902564f4a287c9f50b121dfc2be83e709da19cc0c5869f00da12e400d878101461d441298fe10a1e20746199085179236ac5cd508594de33249a6944911993d1e5ce8dab1795143e33981690a1e21dc7a380149fc3239c19b92ad0946127c0f383cc90ef176c80b450f90ee0cac2874c89845a0dca4fac3e7191227d433f868109821d447f084ef003212ec339816d011a50549eb4fe1a6da3224448867513ea19fc05184c10ea248b499c4c89a6da19d44fa929d0c261a0430783e70b12028c39a87850f06138c02885eb09de4ccc830867102d2224405e8c89286207b409f933a99131a6428885bb013927d69b683e70b121df44488c8900321e243c580511fda19d433f929d0c261a0430780a309821d44339933513ea3f840b6808d011606bc9cb8843027e375484249f5a6d23ba46118bff18664d5c4fa8a750d5a399c60d536991c60cdc95684a3093e0f1475e5335a6da1df43c48fed07ce19cc2c488910f16322433a867f253a184c0518c5718ee1e4c7a4881d105e218c16782cd002a06bc6c5837526694d1ea12918aa66b4da4a018d5f26694cce7d98f48a6430a7c287531d807e00ec316522da53a0a9c94e87c71f6719c48304f85866e4ab416f44998efa1e2427943e787ce224424c4bb5a55a0fb2581c9f91c21126624c83e70cde16240518b03190a19e433f8aff176a13cc3c7877722a2418463a8d839f66228c0054c7591b2360a5dacb030cf2321463a801b15fe12641f387350ed61e148a88bb5056a4f9c1a08d1b85be0fcca088bb2976b2c0c9908c84960712641f386a10b122ed468d8aff160613cc3bb915128b12c0e1f3888f1605362e25188af09392c0e68d929d176a12643508b031b1639766198c2d200e48b46114c758cde028c63a4d8b8cda315c3e282a709dd346e5da849907ce19b4350858909821d44240867528ba13cc3c98777268d2ed624c83e70cda1a843b58bb516061f04a2c4c75a0c213ba5dac3e70f061e143b584990cda1a842c480a30cea))) (q (q (ReplayFast.packedGroup 6 0x4db400f878f17ba22449238bfe813f53ac617936d154630b46e8812b26da53ac6178c3315462fbc3a88c23266e37e43c7809f17b937e69b68bb329d630bc6198aa3185a401c6e887cf0ea22e0496e8df91791374661987cf183222dc5378cc9163638a2551d36d1ba22a8c095c12b27652a8e9b68e2917de308c9b694eb176630cc6e88aa30f1e2f749238c2e954730cc6178c230fbe2e04a768aa3179137465d9845526da306487083d711222ffc6e89374a1c32ecc22a94eb1866530c5378cc929c24dd265bc8e50ca2079c1e285e7011a471a644c213196d23ae53082a10122480a314c8e5093d1576a5e8b6c89bf163440d443fa6da0ef43c794eb087e18a405184df1036184c944443fa6da1e3c44883bd29d652c42ae8c891422088c959867d253a4b1c64090e1268a23ac21f4c8981ca322494e455d94d615742894c51a9d61e549b68c510146139440d82db11563202628d4eb29c24db43ca86470cea314430a804d0cfa4a7407288ab29e20dbc64082cf294e459c3e3853f0ac21452a78c2db044e459c508539580264e52a5cd2c7031e12829d9c8ab25aa27d29d8d4eb11224db43c2878300a204ac45588a927664b549d88741045649d42b0855b297201b40458087031e03840b091c7022e02faa5cc841297153be16982d506e937e647283b90cee27d49638067281a0dbc169849f094e4d940f381df01e24d9c00c8df8a5034a0445b54ed91ca0ee433b89f5258e0dbc11382cd05b60b4c63b87c30f8e127c2538a11061615840ef8010941f004450754eba6da1e243be878b00a22ecc5c094eb0cea224499f900b1cc6460c22a834b16ca2a0c1cd89a7231544be5cd8bb3179244bc53954eba6da1df4611878917ba2fbc2688c330f162e045d994eb11222ffc22a802b27fa51b67088d2328d900ae5d9834b17fe2d941cd802b231553ae9b6889117de4db43c48bdd0efa308c268933f17fe38444fb94e99992460a731c0eb077e192c73154e7931225929fec8e10f121e2c02883c503ce19440a28705238e06f49fe54e583ce19440a291c7037a1282696c4d106e20dbc060820d1a59538e102803c8127024c5bc54e191224db2a6fca7511714d562689354a9bb11545d454db8bc24b1aa6cc38f174149fe93f8672a9af08bc16f54d58fa236caa69c6071697034c5a5506f820a032c83752f186960fec663844525e153462d98566a99f0e645e5455d811a00642ae816d0ce506260c4806c996f11e423d82e3033632da9d2cce7274953362db85b3097e0222a65c7fd13e953262b08a68a98f158456b443f99060b3c21f54c599162f1a9dcc1b3037a0512807d3b9116e22ec80787df07f62f32a55d4ab06414c9e1da9326a98730bca60cfa1184532362ad8c8ca97f0ccc24e54bd97ee301c6d78ba2a9770e2c1b854b98f86044c3a054b7990a202c6ef54b59e6e1e5a03ac3fb19ce26c466383d90f9601d2507c013002a283aa59c3c1094952c6033929ca95f039c9cc410d821a00ea5a5c0cb169552b60ce81d2a95727944ca54a98d0a31a26a0cd4116c9529e7d385e90b5a1f02a52c2a723c1528e34192ab118d528664288bf0666127aa4fc3010412095aa4eca8311a1526e3568e70864f2004048832725061f1c2d98840a933193c1dd80e703c63b4aa4bc22d00d952566458bcaa9274dec03652ef84964bba143ca61050d5246156820a831f06340c78370815b02b406b54698fea51a2a47c237040e5162a46c2a707dd522e17c8880a0a30704828548986060faaa43c34512b148ee1988831247552160608dfea90720c43e14a3d947a28b2751c0151d455206956845f094540c65178999206227a2a3fc01701e151f61da822d050d51ee7038bdca8f32f543568bd88b7f16fc44390d6a8ef0ce41da88e7258e127a62cc83d18b23862925d3d3249551563fb945488071fac20188b8a5c3006c970547591ce3382110c221054a0b7aa39c0450a4d51c61e081e7094d51be2b18a68a8db2ecc4bf8bc8a8d7239c0ef8ce0a8d3156c8d954678ab651960ca806ca49f366c9278010a8bf158c3cb8ac502b951768bc806ca8b7058c3395459a4ca156c3e35265a4ca01b2a2ac421066a0a9ca21c22d05bd503e4f7940ea8770d0c4b15431a55a5004467541ba3663b8c2ad92aca827173c36f541188be11842ff540f98b6173ca04c1c90dc53ece2b18fb281334ab49f84097812e026423e540188864fc285fc011217d4ffe4f685cea7f746bc9f8c3eb07d2058c8f453ef8fd6103445c53e58d621acc62d91f918f947a6153806c86330c648f453e3859a48429ebc59b22694f4e5178ce7241d4f3647381e71af14f2e204847aa78708648ef53bf8a0200fa96ac06b25a90ec61d783b116a14ef62968a84a76f1ab45e053b38ac6459c339818b21b94b761fd92dc98a3192462853b18e661fec640539781ce0dda9bbc7cb1b894dae1c98b8ea6d30e4c5c84dc593662a0c1ec88cd052637129a7c401068a0f629a6c39d16e104ae398812aa69710046cf5339a84a233a99ad00711994cce20d8c6aa6572a046738c3317924c866308b9aa6374cfc67d53138466321292cc23505b22d1a8b3c563097e1f042db9414a22b46cc156820b0ac21f0c1848840a03f35844664fb38a0212fa6cdc16b20c20fac339929d13ea065c2bf869e98bf317c0444d838146) (ReplayFast.packedGroup 6 0x53d611591ac814313d405054c38b121ce29e8cb651cea4e966918daea68f01d404f924d1fde4d1c5dd8bf7180e2e8c5b6839101fe3f9c4d28ccd1b5d4d1e5ff8bb3013e3fbc8758bef17362d942008455120b03441c88904a49b30cc5ff802b013e2fbc60c85ed0d5a47ac8c1507d8ca64932566c8e3206a0ce4298888480eb01d4619416d8ca253ca03acbb31792027c015920302da41f4a7a94c308aa30bc5c0834b1b0226f44dd807519922b3283ec09f11c22a8c5d98bc929862bac83e89a706964d1a83ec44907f626fc53a8a8308f2331c466830f0f9641f2551c651077e22ca0b6c16d240600ac9d28bb31792027c9e890eb17de2e6c6ed801f071a2d94551899f0ca20f1c07b899b1cae0d8410680c10e7605040f190dca74b2ecc5e4816d274953d66168c2f200e53d29d2d0071d1e4e9454054f58f9e48da0b6d20302da00aa1eac7f10e721cec2be83d482db027ca7590eb17662fbc5e48b9b27a244dc1c6899f15462d944cd80f706c203040b694f0a9e70f1c459416d91c2194445983c700a204fc0f181dd102605b439c80191b2953c633989f50afa201c39c54eda0520e5c5a954eb91c219342f188b30e0a11fc0f189f51952204c1698884a9c3207442954c3877a4a3aa5ec7f10e721cec2be8233045649d2912c231244951b61158ca6a7f315f49bbc79302261f1a7fbcbeb17ce2efc5c88b5b0892376687a8ff71a3d34366868dcc805700ac6194d7991c219344598d7908fd00ae448802a95470d2c6ec402b98462fbc551802b26ee51b49fc4fef91ca19447f75095869610041c89094a8db239404f864d11660ee41e193b4a6ef308c5d98bef00564ddc9fccc2f17fe491c5ee537780562a8c04f9377185e2f243ef8cc714f624343268d8117020f1c02588b327671bf49d98546a6ef00ac6178bc917fe2d943ef83fb117229d44d38dcc9bb70fec1a291369b9b0d2c1cb8dda8a3b13d42de853c80572a8c015838b17de37348dc83b907860f1444890eb225e2ec45fe8b9916c62f6c07f84010a3944be5ff8b9b17022d9478c8bdc9b9b22445d9802b17de0e2c6118bc917fe11141a585ed1b9a32545b283bf078e44ba6e6c3fb134a269c67389e91b9a4ddc45c53d3934e267a6bcc8e10bc635e409d90b92767151425c848088ff23842f18705032227d40f4808d011611fc8b5c88511061fdc421402b80562eca78cc5ed074f0e9c8b5402b80564eca31bc339051e0a4410292990476129c16d8f1880572a8c04f88e1116618dc328864d009e1c045c08bef18462f7422a84d100551c0619c828f0522081412b8309060e220c38084a4a767308c551809f11c222cc326863717de2ffc5ee84d128d940a61c6839116ad39565ee865316c92a8e8148c331546530a6dfcabb17fe4cfc2f6905b0c3a131c6df4b4f969e221c72a53b192c6267a6ecc99f134e376289bc3a3226d4d9e7be8f8f15014c0e16c806ca5c317b47eb8f7ca51302ec0c380f0a05340a44719288a5bb222c64e8370a05340a4944c89124072ecc619933f23a22f22814d20307160ee41e183c5112240a2901c09f24060ce490892890d3d48462c69210a4074d8404f920322f21a7c2c6857f0b0a19cc43d888505fe210c046936702da005c0d75203813e480c19c83c324964a260cb8191094d492e79b869f242316144425029a1d648448059359171640a46698b54a423402c5d45203a6c2027c24c83b9112222cc7d292030ca601348bc8f370d3e52d497085df0a2a15028bcc42d22f1480e44883b90932195c98180690fea15fc64692750f8e207400b9211280e0fcc5d98d9f18652a764fb8cc91bdd027e04f867f153924965d58be717f62f044928b5ca32f2e645b78eb91719446e3418c85214e0b6c4634a9d813e19e404f936d153a44363c29361114643866c48683214d2a7604f867926da224454e4c51894e4d940d98080953b3144875809f26da1d4487082590f1e1e2c6178bb315762bf459e8bef18462e6c60c8bff17ba11542f68d67153a2a945418a8515122f245188e4d1336269c4b18e8d121a0fd41c68f9b223e456422691972235438662893609bf33fdc87a4dd19c9a275c6aa8e7f0c1237442934a9d908a31d446c8a9d0f964cdc8038d189b0f0f4c3024c51813e4db43a8867918a2361c3c783bd29c22ecc5f78c2318322f745ff933f08aa13442e585ed1a3e2a0c5438e4d13ae355473f86090a4e4f746e8d0230dca0304020910c9b0f31449b6809f0cf20f5c3a887950a2e2ecc5f78c2317020d2c22a94e118322cf457e8abb17fe4cfc9ba85ed15062a1c726897d1aaa258c73f8f9b204637c46e687090e16041493788f71792244c18f8395231a011c10b827098a34db404f83d7185d10fe1eb88d907724ada1ebc8d51a8a321204fd36d013e2ecc21f87850cea0f5c0018b9a87af10fc9b6809f0cea30641eb94eb18662ecc617875118a230b480393f898a310fc9d8936c887f53ac619809f185e2ecc9b68c230fbe19d460c843f1736488c551ca6f1992224499f9182887f30cca758c2f18461f7c04f936d0ea22a8c3c783bd087e2f7461690070b964f4c6c34aa39866308ca758c2f0fbe4db404f8bb30ea22e046288c2d200e4b745e483b9249504ae5f792471865027e5f7809f173653ac5d9936d0256308c3c2801e825730cc5d994eb185e)) (q (ReplayFast.packedGroup 6 0x44365418d5520452bfe1de802b15fe443411894f504ae0a24514836e9c43333467389e91c424b729c9c93301a94d9e0da8c30940f2a0c07b8a069e37239c19887f1106221f20dad393036a52845d986c50d8e1a84a7e947d186610049b394ed185e007ca7488b91e361f2c3ef8c2d282a308c2be87850e7153a6a748a6ea9db2ffc5f786a129d94d9e472864d26ce007ca80c3c30f1e22caa7fc1e70ca2471aa7ec6790d422f248e88c32a9f3193447087891166178c6b788850e76004c169827f046952860da94a129e719e461954a197de2ffc2f694a0a9db39d45978b64a9432ecc200834512b229bc45d53ed8f1653ca9e8d43b15054ece1e488b2a6cf39d43c48fbf8c9a178c81a8f71809a471273acfef03ce0f1432893fd0f1601448e34637878618dc81a4d6f91c21e242f18d6e84030cbc9d941b5a7261a8432e9367110e222457e8c1917de2aec5ff8bb3036a51f45e483f527da3df48c98a83150235544d890230c3a0f6c1ec84b5214a422c1008fbe93b7276c29341b597fe2fbc60c8bb3110e1a841a98c3326c24f447b88e75036a29d45ee8e4d1aaa384428c861ca8fb4f9c93793369d37220c74d887ca6cf4e4c3508afd18322fbc55d8bff176617b41a293671f1e258c4b28a1f150229d466b933d28fa434c619547da4de3614a2bcc2d163630ba9b3cbff17de17b45d986a126ce2f22a1fcf0317b94ff61e2865315914fe66af8b0a9de3004400a93f8836b194c025878f1eea1b5c0df81b51de1289e00880150026289a9fcc01314b93f2e1c68e5706c2084c7e5524d91aa1df492653d78b0e17a29d9c78b10f94e4e0158c30a71f0ccc1178baaa6c714b44ab535995023a3a9a3c4e700d925ae6d9891b11e625ac065836106ca0e8410f4d298bbe34a299ec0d30c0d45c661f8fd5185144de2f79170a0bf102c89b4919905224623b5c76b26c5101682f8404951f012c5474f538f9a3d4a0b9c01702e524161a18904918b231477f5287885a4a1a97fc3bb25fd4a962f78668816f0d2405b4d998cfe36626a2c8db1a8a3a928d0c68d19b1434e7e690d2a0ff0e8c83f517180464682835ccf522e140f62d1903c82ff3f340bf4ced99da41aa31bc8e70c6d493e0b5924e951f19245474ebba3363aea0b9d2a502e5473635e91cc94cb466c53246fb8df64eca99dd3fd1fdd3cfe22f943e918b231479f51e78f7a479a94bc06b252d1ee615687b88cbf0d4c32f523b8dee48ea948c45f28ad3e160358f849dd301ac7744ceb8c0233aa928c8e724a102de2f980b6a4d30ccca3e51b790164e3a8c2c58d252144d62f19184a1e311aca7650858ade4f5a81bc35327253fde04792689cdb15bc89a4e358c2646da374c8df0dd12b3e25d8ace9beb0b748d14dd1820e415a5d5c3c11cd923ae3fc873a84fb1abc098c1c90dc1027e3f88796805700ac33c8891005609f49378131013e2eac7ea88eb185e2ecc5f78c1917fe4fb499f8bdd184638d42e585ed26ea1d5426883bf1506374454348eb91d6046c6178bff17662aec57e8bef18322e6c9f6933f17ba308c2f6865f26ea172c2688755150639344eb8d551c62182429383111be93f563fc8d018e724fe439d4bab84fa04c40158bab24e23f541df8c85118622fc1b8836f01ba0b341138c770f86021c6804fd5976638d622a937517de2ffc99f8a830bda37166aa93dc975700ac13e8131013e2eac1939360975700ac13e926f11d743ac5d5845526ea2a2448690f0864f0c9c3fc873b045e3212193c3c70ca6012c781926f0d061a1464288c3117e0c9c11094a711d6151c21e87c69a331124747903727412c1e15c8b0698a34d6c6018b69267a37c229dcbe7177e37345ad427d805609f4098809f190a22fc29d8891124a2ecc803933718ca2a0c5f78bff0bda3f52501ca831c9a4b72492c2330e7514ee0158c8504fa22fc46b8131013e14ec78e936084fb00ac33c802b013e1a0c342827d101a359213ec02b0d0604c404f827d0a760efc88d9085116514ee875933711222fbc8038bb318ca2a0c4b185ed17fd09f60158683026209f488d90a7268610fc448933a84fb04c4015809f04fa4ed46428c7505ae0b6c3418cd907865284628828884fb4cdc448827c8a731f3468c427da1d62eac7fb8455124a17b44f48a8126e904c6015809f11aa280c92687f311aa231c64282cf18ee19e49ac889105aa3d2c28a887d10620b6429c827d1e06194c12a88b30a8604c409a87c7041619c405f803884fb23543f988c7190a0b3c63b853907ae43ac33c935911220b547a5851505b20fcc3428d8501ea2eac22a87c70ce2402c4428c770a760e2c456854304fa082c01c80bf01ee38d46e2453b916614ec1484a03805619e401583d711aa027c5019359268e2eca9acc6830d0a321468888c705aa49e29a3cf032015280e4488a02a4f322147a585e4940700ac1eb90eb1b0a235404f8bab08aa49341eb88d5201636147fb93371b0a1a146428d11066a231c43e8f4b07e60b6440e884306120a241c5927917262e5c5a98b8d0bda1ab45015279919a2a0c4cd896306c217b40688b5c97572ebc5d59359174a49e45aa4925924a2e4a926c68310063592777ceef17cd00ae448802a80eb53d41188291051a0cb412b402b805601d49a383b9249a53e4a7dc677258d53e61b794f7846627d26eec5f91bb9) (ReplayFast.packedGroup 6 0x454644b8aff02563e949a983d7077a51540ae816b0f2e0234646836d24e24d0c060819307e64c4440e88f917d62efc5fb8e611ab523e66ff89f71c9a332453a88f88f2f05ac233801107d637d43cb436d82d60234646927106da478479d9150a4e305ac05f8f5d249d323606e810b017d057644b8aff02563e949a983d71422158c9388c8d011a17b40ae8beb177e2fdc79d8d5b07e639829a9c83105564c3a646c56302563e941eb889715fe49c4046815d0d423cec1f991af191a162440e8a6b09ea18745028d5519ce2a0c47cc8bb11f22f42938c01508ce52d403493fa86d305ac8d783690ab602fc7ae8672a22b4f8c11b82d923c13e96255889715fe04ac7d282ad24e24454105935304aa0c1c1848ebea6a737d49a15271912e2bfc09584ab1f4a49c4111822709be523a938c2ad002e10948dd92b307de058c63494071f7a523a7d2c89715fe04ac938935328ba0dbc1ba83bf25120fbc1f582a70556119c7d2808d010a2104070949b991a01b2a2ed1af0842156c7d28a1102d6137c3398dfb28294d4e44b8aff26a608dc9f182db05b23ef41f45353912e2bfc1de822d1f4a284426f945922a237ec36b94151e76156c8d7515182d6366c33983e10ab651727d2c4df0ac6459c3c991511f4949c6212927126a65026453836ea6a74a4c11b82db1f7a4af2949c22d190949364028ec097e701a403388168957225c57f812b17e612ac3be924d04564164654524da32642f48ba519380ce08cc6545175a35e01b40b183e6a1ff46bc8d8837104664a241f350bd900a530a255cbf3112e2bfc09584ab1fc330cc60c9007185e37bc7f08a8097e7225c57f812b09562fcc3be809f0a4e1fc4562873b045608cc2c493fb235e01b445084671e760214070924e97e704ac44b8aff29da41ac9fd844320fe306487f8bbf17e62ddc5ad86ad217a40aa87fc5ed17922d943568e78a0ff0efc780506b8ff6156c3c9941522a21554339816b282d3c068d791b106e208cc073806c94a31e0c780473d8ff64992255d0e1084a12ac45f86830d0a32149899407236205ac8f088af19ee0a7c9a9873c89571fe498982478e82028c39d412b97fe04ac5f78b9b18322f2444b8aff048e12ac5288c328957207492690070ff21f0c1538c84848f306412394fd1865091e9268c2f0d5a464c59e8afd157617b4a4d844f06860e345418a87151239344cd89a71aaa39fc486844d23220e0c30e918f22b2041448d906b048e23ec2558e10a0d72aec57e8cc50dbd39c61a38b1c9bcf47ac6ac4a518d5a53ea225c44b062e11f247cd3411ce121266ce85e88a4f1df46be447382c60fc2193cd890d064aaa095cb9b18462f245ff8bef11f204aca828abb15fa30643569193064e2e0418f875708e641ac5108a510a4e463c6f3882510462122835c21914623934833447397021ab48c98b3d15fa2aec2398a83267121263f1884928122c9a293ca8314a21d5c18f86ad22ea23444298e1508a21f8c66244738eae0c7c10c83a10bda28c4726897d13363554589906b04e2187406580d1008e2444489910b252612ac395432798321ab48c98afd1576096419385cb0eaa149c5108a511506463c37281c908e620944118b27063a1f8c6f3447391a211cc429452789a217b45188e4d13ae355467886090a4e0c4406580451222442c479821319610c9e60c86ad17ba41fc5418b1b185a0c9c87f8b64a0ff2f743c782590d5a2bf455d85ed1aaa41fc811861d16ca03dc27a804b078e194c744801926bd541e2f6943aaa0b23e461743278f1e0c9a83fce4d128e266c83f5503862e213a095cb9b11f230cc4778c1917de04ac61154fd9b56357c6f74e038ac60572095cbff267e2f2461790ff1b561f7c0958b6514ea2f747818e02a96f126426f48f9912e2bfc47c88d5296d53ee9208daa91f32e6c6198bff17de308c2f6884518322f246d58a7514de39347188cc919fe38448478d1f09a2114447c54bd919e232c221881d03954ec61a193b0a8b72d2c1af540f8ac2516ca5a48f98d5a17b46d58a7514f239346aa8e7f1f36384467a82651f9a23e4a07523b8ac60ab404252038c9a1e0c45946f380561b1c36283b911ca1df4a7e88b3297a1bcc3789203066212941858882a407210c23492029faf00ac36386c5087e0ee447286a11fae02745f78bff184630cc61785ed0fbe460c5418a811aaa339c6f888b916ca0fcc0f384a705fa12827ebc02b0d8e1b141dc88e50d422fbc5ff809d0bda48ec99b8fd6a4770cc491d94fb094d53a6a748bb2a9fb1e24a79c8e10c9a178c45991a9238953b61de8785251d53a65e494f300561a848e84aff95fe30c2a5cc5ed1f630d2c7d84d69999a339c6b48e10a8fb0ed494753678f0e4a3a970c23129ea487e148828d05f6095a57fd36700561a8457f92e128fa2e6c1dc8bef17fe30cca508ccd19ce37fc90f88baa9432a048c152e180561a845f78bff0bda3f5e5d98fd72305480e3be88e3077221ec40294b9102510fe9f3926f087d2bfe01586a126ce1974970888715fa30645f78abb167a2ffc5d98bc91736528461792031efa2a0c5408a871512269c6aa89b11cfe2434811861d231e463425a810529d2308c57f8b81254e441c47d83f7123553a6385910b11f636cc4a883f721163adaa50c3d724054b8601586a117de2ffc5d992e11791)))) (q (q (q (ReplayFast.packedGroup 6 0x110c4698a8119ce506461651e7a00e30bc7628adf8f9e30b23cac79515be479c17e9371094e079486e51e78942127c0f282ff05f243743e14adf88d2210456f849e8f2b4b1c215855b0ff649d2377c12b0f2a1b1436391e711ca1bbc33b89f5013a0ca61949480a91f2a0c6aa8bff0bda4f72a44c6c728d31b1404e54659fde0f140f38651238e1e14028545d878a53faa2bc18d094d515647283c529c9479e09587950d8e1b14350866f0cf202746198a7f19d70fcc88a4945854e43743e343d391ae0f4a3ccc9971cad1e5609586790f3223948f3894517de4de46198677255a22dc5378cc9266a110c96583e90f2a4f8c6118fef1db644ba65bc41918a525168f3812b0f3219e433b89f528ae014465b8ceb28ae51542218944a8af0f0c3c28333045e3fbc0278290a8ab4ab447292cb26660fa41658a670c5222ac39d50ffa5c21ce42c0806ca1f30f140f38651028133ae1dc920b21fd25166198945200e2a349ad88b71cfa33ac5f84945986625146929007185e2f743f285c7250125166198bff17de30bc5c08b9b17ba2d94616838f0686034407f80430f9e2a94826812121f2104c2088945048a2c9c98bccc91d61479e3cc812b0cf2479c619867713ea4ab498b846108be02742218fbd298e1f2c9a1c81d203d4c5e4fa94a51dc64d0a8f3c12b0f3241ac33d89f521ba0a9c7de8f490ce22ed23ccc12b0cf24c5c3cc8c330a6619dc4fa82a7283645342338fbd261e479c56b541ba7e246ac6fa86710f8d1e6698b812b0cf2506c3cc801902d6366c33984670cee023c2b34799825619e498b941b025619dc33d89f50f32509e1198a2aa83704aca0d846729964dc2a0dd06b0256366c9f893fb28022844a10816321ba09bc79354018ac627d46fa8f48a68728442b1867709e62b5c53594cd0a2506860d0847aa62f04ac33c808d02d219cc33b89f5235615f40d9922d25c230cc9878533a6f214cc45b530f9f7a0a9c6fa83eea5c31cfc16d8738a4e3380c0b48d9b28420212701c08b011a380a5a0d06113e92c06a1388b6957f2afc5808b4118fd49be55b8af9167231fa925c58d102d454612b828e82572244095513d82c64456a4483eea1cb221443d82ff0675417e3ea8b9ca0270cbc1474f47916e36ac7a387d5173132ae5ad8bf71722102c6554fe18686417a75cc5450a86160c2f44dc587063f9c9a84dc38f0a0ef49704dbf80fe0cfa692cc2f17021d8c5ee4c8da1ca19ca63aca851d1a30b46178b810f9a3ae257fc38d072a2dba566c38d1b8503d60c980f4953b50946464a7f9cc24ce252ec2ff051d292616e8440887f162c27943d3a952528a095c12b17fd0db669288ba85e70f4c6d6415da7c60fa2095c15d02560ee444b8aff08320dc4060836d11c62fbc60c933f1bfe12ac6668443143e438c250415d82ba04ac1b68d8505e64cdc5f78b9b184630b461987d50686416a179c15d02560db46c288450f362bf459e8bef18322e6c6118c330bda0d0c88889a5140a287c5409023098e37bc7958d1f06fa0bcc524436d86da04ac1dc889715fe10641b880c102ba10fc450cbef184630bc61987df1bfe348c45b436d82ba0db44508a47a6f2306461988b7153a29ba450cc1917de04ac44b8aff18ea321416b836d0bda1ab445083c5118a110c53f8dc51505228646c841f093e129c22181c50d5a3a0c53f436d82ba04ac9378c1917de30cc2f68b9b184630bc1a187df222222dc5028a1f150229d47268dbe84bf0d0c7c6415d8256225c57f93e704be3b6c20c83b9045608cc450877d11c64a440ae83e722ea05ac4028d9d0e7221ec2708089108505763be88b3046608ac04f85270fe213040ae931710f620745238def150639347088a5d06da3bc2523ca4706da3a8a450c12b27ce225c57f825f1db608cc1dc841906e222847f04a9d9992515a450d06b28c912ae35688cf190e37fa12fc12b09564f9c44b8aff11422fbc60c85ed0e2630cc55d8afd167a2e6c616933f06863e346f78eb1104e20a448c892714ea39344b19063211e097a450c77d013e149c3f884c1158a1cec45083d514ce493426e92ad23c2404c54e8ef1159a2972809cea3159a291a54ec7f10e76299c3e1881d153a3842566c46128352286471877d06722b3480988848f2f20748df44ab895604ac9f38fe089572fbc095889715fe41ac956871318322e6c99f83431f1a50049ba412b82562ffa1ebce4d12c618141a7834d2279057627088a127f504ae255812b0f2e0f5c0ae8bc9184630b4619933f0faa490a7d2c34f11f51e5e0ae84ab1f4a1e5c44b8aff0256109400b8685190a089ca03479782ba12ac3cb8fa5a6f2306461988b714de3324356933894ff1ab464648f9982e307460d8f5316f91e5e44b8aff025610940ae879702d647841f3904b059a50244634797912e2bfc095842502ba12ac3cb8bef11f2058ca0393e3046e46ec16d8443118e30644538a7f01821ab46ff89f71992323680388d091f30f9c1f7806b00ce4f8c5154797912e2bfc21292932685057644b8aff02563e940ae8369855a4d4c987882f002605a41f79469235d05760958fa507ae12ac44b8aff26a645440ae816b0f2e44540468c8d24e2038447c88a706d222aca52833b249523e69a98797011a05ac646927101c203048d8836f00d60fcc988881d11f22fba6a8c5ed1aa1) (ReplayFast.packedGroup 6 0x1be43a8815d011e144c100802b0256467c1298d9b053e4e2443b8c3317ba2fbc5158a751e8e2f22515ca3126aa308a14fc8e113ea0a7c19588811bea0fa237cc15d04020144015812b233e094c4708c330df20bf443e87cb1ada2f745f78857a66e327c6bf86ff89a24d5c5e48a75264108f6045808f14d61fdc043823d26f91be609588570116467c4708d9b023219ec37f86f901e604fc9d94877839629ac043485791c2220c19589f48c53058c524415d8402094c015812b233e52243148877165e215c2338d9b0cee19ec8d7815d1455215e42b80a3011a144c42183690cee29ac8d78085294a27d2597c12b0056094c1008877291218a459785e10bb602748d7816907de19ec4fa93e3054e39eca034b2fa33e23845978dc308ce366c37788810cee19ec4fa8e2385b628aa6e1c8e1011a28540d987050cee19ec4fa8651116239ec515822728c52cbe1b486771ada46bc9fd888128be119c19d94a5010921de095802b291218a44708877165e218423381b311521c12597c877025600ac12982012912119c0d98b2f0402094c015812b291218a443b8467036606f404680510bc221a433d89f50df2498c73d8bef184603cc09f912e993f2ff45e38b990bda4ec2597c12b11c21c143288a2797de44bc6114877825600ac8cf825304025224314875110ee2524619809d105e2f745f78c2309a24d5451a8cd71c4521de095802b233e094c1008a270dde04ac43b85db013921de09588e1110235b48628a4907d214467978c9f0036004c2888876944f04ac50ac169168118a6100802b025623843148a1508ce02340b48a271086380c1b480850cee27d48d794a4944f4b942f091af07de48fc16889f4942b04ac01588e10c522a8c1008253233e366c3778a15129202747a5882f218a27d40788ee8942b3c5c43e91af27f6206486282db280d18a6100802b0256467c4708b2f276618a4233808d02d219cc4fa86f925ca45ac42187bf05aa0fba507ca15217e283c52f8a271de23c648684b2f84020144015812b233e23843288c330c52110c233808d03ba06f409f86770cf627d40798e7b294a3cdc1f982d510fa207490b46298c521bbe377833a8c5318a44a4809d1e9627d46fa8c6a9293023493888428c534b9478b85db235605a404e4201805604ac470878b02da013c31486c50d8e02741978201077a22cc14786f10612220a100c02b0256467c470878b02da18a435086c50d8e0274197804f04a6370c221914d261a0c0c1008f1705161f2c16d806d02c60fbc1f98949177e2fdc5c88eef166d25263ca8b2f195625245e44dc3a33e23846e14ea185b608ea6e1c32f0f16370c1008f171d4241941f882ab218918a6095802b11c21e2c0b6804f0c520cbc8f383bd22f60a428f3c02b0c520cbc045812b11c21e2c0b6804f23ce453498682010516482e16d89f4a3cf00ac314812b11c21e2c0b6804f233e0cbc3c58dc304023c5c8d58ea182c601b452494329b87022c04783051c1e0fc41f4828b02c609ba314c12b005623843c5816d233e18a41de88b31b86119c6cd8ea122f708b44fa4dc3811a27d437c833522d518a6095802b11c21e2c0b6919f0c52119c293867b13ea0cd47a582d11b2b29241f44629805604ac0468629108605a43c5919f11c219ec4fa833510fa0b4452483ee8c5304ac01586291adb1fdc4fa4629825600ac314844302d20234470878b02da013c4fa8335054e45ac43e83ef0df2207416c88b305160e2c11f8b9b068632fa597cbc117263f845ae4795980e2fdc5d1890516d918a60b488e10f1605b48cf81d99b3604540e181d920c9094e095802b11c21df412986c50d8e18a4597809d0f2a35b48a682fd0606349c43e880724c935b66ca81632512204c774806d0bc235b46934d9587d60fc48d782f91a4d1e56363877d11c24ecc3788795229a33ae17e8882965f18a409582530d8e1b14015877d11c22a8c04e8795229a0bf437588828f2b467c3ca8163195209bc5a347958cf64192314c12b04a61b1c362802b0efa467c470816d009e370c293832f1a4e18a40b18ceb005604ac8cf82530d8e1b14470877d02da013c6e18527065e1a843ca914d261a080414787cb165d1e56015812b233e094c35088e10efa05b40278dc30d8e1b14293832f1a4e18a40b187950f960fc4180828f165f0e2c5978cab86862e6a597cc33165e2efc2278cab1ab12cbe5978b9325da2d72597c94916ae2cbc5c64949a2f62d923cac8e112920802159c7f11589094e015877d0256238412982b3011e119c33d89f510263d2c377c2cb28a50ace095802b04a60acc8cf86ef0f2a19dc33d89f51cf6509a3cac7950efa467c4708527276653c40b18813195209bc53383e90df24ba23cac0510efa467c4708651154653c40b180bd1c1632a409f826f14ce0fa48a6846705fa1bfc44146ef82561df4470816d009e370c293832f1a4e19ec314c32f0efa204c0368201045e383c14545278106295452f8ef1142a47c486842b38a4e1fc4a2f8d9484a71df4095816929e100ae09588970dde06d4a748b9b1fae04ac44b81b529d22e6c1dc88e500561b1c36286a127ce5194027920b1b8634945f78795200e5224619825305660c3c3148443291e234a159d007185e3d9c5428e8d27ea30b2129d0070d32349412983f308560acc8f3830f061a)) (q (ReplayFast.packedGroup 6 0x4e411c8679022908e6095802b01ea057409c824b07a62fbc6198bff04720c345cd8bc918c2102c53a899b1cae308c10c8b80861b1f2c9b842398886119c046884113ea0a9c69988b717362f2453a8a7b068632ec57f840b1c9a266c486904d06be00cc7088c23012e2d2a0aec0f5088604ac33c815d04a608e2125c0f5088604ac33c8c3304960aa6a6581d99f7a27d20aecc0717462db477089a5199a157209cc64d00960f1c9dc8467011e076208ad379200e30cc4668a81150a339c74688b91792102c8cb8b9e81eb03d4095867917de2ffc2f68115266e04e40ae424ba66a2a04673830c82bb2f445d193d10a5504560ae811505563c2c11ccbff17de2d94a1289051735057608a808b011e03d4015812b02ba2fbc0ec8c33284a2ffc2f6824b0471094e5e4840b1735092e155867728350766326878f009605b41e391c50e06471a0aec67902550456095802b022a19e40ae869903b202743628d9b047a284412583e9054627d2125c3f3200e092ca12921684972f442278794847b175c27f84ef202d0576095867904a6027436285611b3605745088ee3284218a48d9415d8256500433b93f0822b03d4015812b0cf22fbc08a8255186650945ff85ed02ba08e699b9379200e4cd45418a85278e258c7468343232d05761a08253013a1b146cd82391dc60ab40ae820a8473175c3628a11047213fc79e940113ea207415382df119a08063e58d60822b04ac3c7804b0df605b207ac12b005619343c1811501ea01349d98201011e1bf48e2420181ea0454095867900561e0c11e825503b2149c3628d9b040108f608a812b0cf208f207ac115025600ac3c182a90116045c125816b017e03d488a424b8116023c2398087049608949be447389ba4b844fa43d5a88a2f02186cb9b284630b2154c02b0256045433c8783047a076429386c51b360aa41ea822517e60c3439f8ef509ce50a403643d59d2e0aa2186cbf314910aa662f84dd0111076633c86c702d2076211ec253047a149a129c6c724e10456095867900561e0c08a8253055205ac5a042a9861a0aa41f483f102ba058c524873a861b405426e808684a71e0c33c8a1504aa02743628d9b040219e4835809d27e21b142b094011bea366ca0b423d8ac219ec4a289f4840308f4129829f09ba139c39b820101110a7e5a3873e84a72d1c39d423d847a1cfc39c8bf304dd08f626e84e70112057439d8201a852205a0aeca6708e609ba08ac78302561934025816d078e235c08a808b238e1bdc6cd811926bd045619f8257044a3bd45148290805704ac44b802b022a06d4a748b9b0de63f5a08ac12b0056057408a8edb08320ee41b8823d04a6013c94483ef27c61e2c10042539fde51543c58050847b53dc76d411582ba00ac095811508c2117c11e829f00a21be4513423d825623843be809d047a09947a541158056057408a825302560a7c0458e75144d0c16149830c84a70cc409588e10efa094c6938305289d0456015812b233e05744708115103a0f5414f805118661be431b8949141e20bc42b88630cee4ab424f838b0a220fa41498bef266e1c0452087b10faa308a42bc02b0256467c08a815d07aa238414f80510df218dc4a48a0f105e4cdc619881d047a3d2c3e58df5093e0e2c288885714824b7a42bcbef0e03308c6bf88768a2345b461243d5825623843be8fef009e08041ea8843047a349c7a592ad1e22204a08ac02b0256467c0ae8253053e014437586f90c6e366c08a8ed9141e1c0486285110cee513a380c5db1baa27d237cd33b0d8e5172375c677013118de36286c7141d0a7e470878b0c6e05b40274253825623843be8fef009e080412985e1255a09945a38fc684cb201c4fa4253910608f619b89f4840323841e1870120690576015812b233e094c100815d047a20c4182830b0dd508f6095802b11c2094c100823d02ba0b848cf829f08860bf418186f90ea24d4c42b85e110d246bc93282b727aa0834619933718462f745f78cb1145a28d464b8cc91a9e335c53b88cf17fe2f2468285ed0d7e47e41328cf5167a435c63f4857805604ac8cf815d047a094c10088e1053e4d4c97490c5060637d48f0920b280d1be678b887d235e49948f080671c450a7e51583f30df21d4442b8c3318462f7414f8bee8df304ac51591af0bc21be2515c3eb07d2058c0b593e3280d1be609588e1110621ec17c86f90dd70fa41f98c3317ba2fbc37586f19afe308a375cc23053f134469a8c2c847b0574100802b0256467c129823d103a20c499b8c3317ba2fbc14f8d7f193d0a7e5158a83284a233211ec15d040200ac095919f04a60a7c35086eb08860bf4183830318661bc43a888cf15062a045188ce7047a2fbc3e1887794562f7211ec751011e144c3e588b907e64e148f0823d17ba4d545f7423d8cee13cc11e46f18256467c61986a100a22384441887d0dea1bc43e593b310ee47841f986ff9dd6233a375c29f02561bac37f487795e604fc70580f30326445237fc29f0d420574100802b0256467c12988e10dfe1d4442b8c3317ba2fbc99c8a2b1505215e15586f90f851bfe441887b05f21be48628d948df311cc79b429f82ba0804015812b233e094c47086f90ea20a7c1818c330dfe21a43e18bdd17de308c515885717921f544cf8b9c8dff4ba43e58d6d17ba2fbc37f8c22853f) (ReplayFast.packedGroup 6 0xa4c1dd804b1d0e46ea18ed1e1232e0d0436186a10cde2b1c5848bf5186e51245e78c050e0e1f3470691b91ea617b4a158a831502264c4f484cb063a28c44b6466fa2ea1a8438387cd1c1a2a0c44d8a31071631144db872886831a843378341122e400e7118c28922f1d4c5fa8c3717721c1c7d885ed21dd0d068f086a1200619743e68899158e2d2460f8bf528922f3c5dc93e9103e46e4a158341063a3ab454384d30996164473f89168cdf23c4a51866f190a37d483851e79dea2fd28f0d4c5185146e638387cd265238328d9d0771875465e33f917b987e2f4416f8c8aa2eb525461b4397872e2daa56dc7f715b621f28b6c015272944f63b79010a26708bc654512f96e60ecc5ab50d18f4a0f6285fc7e5116d29960e9847c92db29941a6896c823b0c7c122811d08f941de6268bcca0d7076ca5950659336395a822d059280d3fa67f480d4a02f201c43f4fd7976e39145d84fc5999a2664a2d8604841308241284fbf97563ef610282569ee30e4c5c94f5b87262e7a793c91b1b6623ec79381051aad0f7647988fb1b66254414a83fd02aa0f727a3c2cd05613cfe11883bb06dd2bb618e87d3109d00de01b803320ee2bb279ec7d30636213a793c92311e604142cf4f198ebe1d845ba4f118182003a6b6c941187635b4613494195de25045c34f0b8e6230ec434cc270eb22f82398c8690e622f8a77acbe309a230a2778c43d1f4e0fdc92b853c90d31d4c4344eeb989a2e9276ccc4d17a139ee9478b849ceb0d2c8884e4b87322f1a711cc4d178d358e6178d631865384e654822f00d91abe357913287ef3e9c97b4097812e33a463e83f708f1383e1fb8c7c9b071fe46c188ea9bb32f743ac8c229bab32445b54dc39bfa2d426b9cbcd1ae62e7a182c30f060936fe44c8d9b97ba1d7c6174d95866e21f2579c86f15e504ce2518133093d35fe8c484a29af3204c32d40959632025458a4d6d8eb62e1269ecdf5252934d681b8c45174134c61c9839f16a534363b692e099d70f047ad4cbb84561d024a4c949176532c67138b9e993f2274646c393173531d6a1783ea98d715cc36f44bf8a0612fa630cb9f0ea62e6262fc04d0a812eee2488497238d2d2e08993c4968308cc8224b2f91160f6a579c2f90f8529f66268bbc94e7204c43f82d31951297619a822d052129262de8e129457013c1454a2980a204f2513c2290e752856963921886ef03ac1bb4a11a8f6308a507c3bb251d25265cd84011865241695683ea82cf059c6464877a5762272434c75f17b51cc63aa8c2885bf30f43a98c2a84eb0ccc24e827505bd028e39880a290c7076c53e4857986e30a43ea8c3e8f2b1d643ad8b748e07140c29e447b839a11ea380d3c908420b341f746fba38e06440f646f98eae476237bcdbf1c1e297237ac0df0c29186e53a8ce71aaa186c7b546f39a1a3f12375cbbb17a230845b68ba31bb2301a31bcdf505b634f2314ca73176517a66539015046a01ac27643d587aa2efa29cc7070a7114ce2c285e88a57269c56645279cc2232a279c58909e514469f183ee89df223c07a44898276013223fc4d117aa36bc5ac4473854e1fdc3e143d38e9621fa1a0c707103e0992186c2a307dd0c1e88a924e85530c2c41f429f903e1f3438382658f5e4ef4466424b8a0e4a1211ecbd517b22f8458d8bde847336b45c941d986862e620dacbed17fa4c945a141398f1e0f1c725411591c21e2c0b640f5912200ae0958897005603d40da94e9173623941dc92031fad03d6095802b0c9a03d409c8ac927fa1e242f183b91f7e1b148dc8489022904e609580f511ca00ac326950102723b6c20c83b925224b5c90184a706e24f8c0f3928907dd04e609580f511ca19e4015864d0272118422f8239013a1b142eb870513ea079c0ec87cb1f7a4de20ecc1d9173508e622f846111ca1934901946908be118424485d7013904e609580f511ca00ac09c86c50d8e027411c823d11563cfc33b92ac847b239432695011fde3dc211cc5dd0dea4ab4194913d00d904e607a812b0056231409c823910221a646cd8677255a46ac1f4816902c629840368d31289a284411e809c847304ac37580f483b32fbc6198bff16ca4e9445b4139825603d401581158c9a23943c195010cee4ab48d5829f07d2058c26e8a6700da4ccc79340f5825600ac32680f511c21e242f188b302720454a798aa30d8a11fa09cc1390d8e06cc3824115825600ac07a8789022a1e24a7586c50d8e0994a7c4139a29a33ac23341159af219dc99640f581ea045409c844303b208e46119007266a31d45e4423981ea04e40ec802b025619e411c8bf3049646bc40b942705a24782125c677025508e63c1824a83b304ac1e982a903b219dc8d7881b00ce52947114139822a03d40958139145619dc8d74139822a03d4095802b0c9a1e0c33c813904960c1c2ee84e70a8e08e40264307a35e31ac40b424b8e761ce4115823309ce45d211cc12b0cee41fa09cd06b27f5045607a812b005619343c783bd116653b446b8bef022a110c09c8c33266e2ffc99a85ed1c422a020aed28906e104e60ec813906160bf4183830305121f24116855b103504e62338169261e27d208ac0f5025600ac08a81390f1e19341de88b311ae53b42994139825619dc9fd41158c9a1e3c1de88b311ae30ca07ac02b025603d4221824b02ba))) (q (q (ReplayFast.packedGroup 6 0x76c1e0804b05be1e3c7818bbb09364acc8a842df821633ac0e2804b0782050c06e80eb018235ec35182df141e085216fc3c100960ce42ec828f1756151410284ff0079085616f8c4304291a8e3a887870f1a0b7c10ac89917ea304c602862b0d4643f209cc04b02723dd43a8877b0f1e3ffa09cc10b19d6076c02583c1028603746bd86d713724efc02583c1021633ac0ed89b91af61b5c5988139042926e611192ef0025085602583c10216050c06e80eb112608543c3878d0f1e45f210ac0751d1104e636b801b112622449b6921f260a525a099cc1d0216012c1e0814301ba03ac5988215137233ac0ed84ff002a0cb428085030266020409c88948267042c675804b0782050c06e80eb166208544dc81db09fe005419685010a0610bc09988d91129307602583c10216050c06e80eb166208544dc842f183a3a7c0364c1d89b2161429f4bf98b1a1a5a598c3c101ce2a3e0f08ed2825b49a4036410b825a1e3c085936c8c57181c282c5ef0bda2fe216fcc1f183a391460b4215844610bc991412d821604b41e0804b042a023408781db00ea39cc16f801b1d390b7e09683c1042a076c76980e7021e042c025808d238a487c116858500d9085601d810b025a0f0402580eb01ba039c09382df017208542a1850102310b7e00d822329ea35ac00981190a0a3a2210ac0b909b24b1c036833305bd042e09683c100961dec313810b1662141c10a80dd11260462085c77b0782012c980812d021606f40ed80851da6140c07385450a86160c96394bf00d9189e127832d051d16e628385d30a8104b62dc877b025a00ea2dcc04b078216e43c380748b7304b4329862b0f1a00ea16fd15104e7023c045832d051e020424e42158782012c76985450a8607842c1812fa58e4bf4036403b8782012c1b8812f051e12542498f031da618f444a83c106e2012c097828f09263b4c31e864f027a39cc24a8f03065a0ce41b9822308320fcc9938d77251e0854598810b21de00ea10ac5070ba60fdc3a78541103a20dc2dc84c124fe4eb47288f7b0a4e0b7a097c3c106e6088c1b88419264e35dc0258273025e41f4769864f0c4e093c3a4874d260a4424883846900fe12942e988e90a82162c7b7412f87820dcc139822306e24c9c02581e703b6125c781812f028618f410a88948c5749dc618421580960f049938373044609cc0f381db06e2125c09781430c7a10b45478d77251e3c0c215841904d20fcc12787490e9a01fc6418f171de2174c9bc85bb0a821a8436884c1042a394437f84551fad04be025812f0c56093c3a6807f0ba61512315c257011e0c2478b8eb90c56145489cc0190231189e1e0804b20fa04f47698627112944261e0804b0076538c77c8493051d441e08581db1df143be2819304a1c3339c73350718eda1ce2801c5ad0b721c12735ce6b0c3d3b661dc8f6c9d0f1e0c740c64724d9362607683bf0c964a6c0a34d5386760be417e83e8986b10bc46c88c6976f235c46389418d1a429a48bc2191d023f7406580d322111b4e1b891b101da0b6c03642bd83e60b9415e82490da60c82362c40b063e455423c46c38816113c6d5899f229229ea355d3d31b2119be2fa9138868343743a08233045649d4193c57f00d904a6094862c863b08fc3a7419f833e1aaa131ca1b16c9085610a8c3f0cf230dc61d881f18521a847068a81147e2c8c5418707183e30c433f8bf50a72264c4498bf51aaa2b1c60285ed1686258c1a68a5a842b0c7423586a10cba085461c8c3d18560b7c13142158cf249dc18e867f042a309c44c87510eb61d645c28be1064e1b3c366916d065a093c44e838b073e0a3c0258b68864f309c61a87070d424d6c7d88bb71c4e2e7c1da92931a71085635088990ea21cc44a087530ebe30947068a83150e39fc44e931f073e10bc5b1804b042a1b34284863d1d7108561c58d551c9a2fb460b8c25156e2be43508bfd20ae17b48c7810506f6258c831870f163a08541b84263903e38348dc87070f9a226c5418a81150a50ac5188a3f1d1a1ca45918ca5109a098c15e85911cda0b8ca55431d863a30c4627831da3660c7476c8c3e863b0c74350867f064e19bc5638b0917ea30dca248bcf17724fa41a58a8315022a244cd89a71aaa26c4486834111e21b6c36186c50d8e30142ff85ed1be20b8448b8383020a041c1a5881f197e418c7d8870f11fe23f44bb895f0492311618f912314c919be33787510cfe1d843af8d890d861b1436386a127d22a0c6268d5501060f545b98bbd113a093c025838b1aa631126c4c8f121c24e0a337c67f0d4222645638b0916922fd461b9449179e2ee49f48a8315022a14544899b134e26c4746890d068223c436186c50d8e30142ff82e1122e19ba4dbc3bb26cd25be3b78a0e8cdf17b44d3834b1f62418c387866e922f2f3c1c59037072a2e845c386ed8ede4a3a337c81f15da444c1c1810511fe23cc4bb8249063e385489194d486830d2c5e794490e26362487083f317420f64883903706be0ae48c84327863a0c9c37688f0863b46cc8bd91970d420d0436186c50d8e400c18e8731128219bc48b431d8d42465c1a086c320060c7444c8bf5186e2ee46028707297125b62e6821d12de27ca337c7510ea62fd461b8c050bfe1c1c3e68e0d103e17b41278a83150227a46aa8a3f068637c43d88ba116d6) (ReplayFast.packedGroup 6 0x44c470e91378cfe13ba898c425118e163483e801722123cd4036904b01764a5a884c0672301387621288c70b1a41f48c382d11d4e01b48228195040e45fa3bcc425077e432c1b7837109de039c06e90fd059a01b43bc858d118d1de621283bf06e2039c86584ef01ba43f41b78207059a2364884808b056231a43bc806d011a23542ac8e1d0f8144260b7911508ce0faa87ec42521f9441e7268606a1fb4abc8dd50ef999226d450c50939c8227e4649507d884a231c661880d101e062c82c822b07cd40261dc8f929ff71f6c45b4fd798d618127dfc7f10f8513fe27f84269f7b131c71ecb2b0dc135ae2f1878d0a89282e19c878d1d9917fe3ba917280232bec00885fe93d7458c35a8ffa8d5703fc9029022813b1e2444783c681070d0c355407f8d5a35aa01cc5ef0c0a35ec4fb40138c9a004a00ec38d068608ea00ac6b51c79004e3c49092802322740088c4d0105004644c809d0ea20e2c00a8013002200e403f839d14164c24146801d13d647f27ddc81d0e9d3dbe3b6874e9ea3019c15392829e1323747a84ef18ffa498a43cc5f70e1a27a21e3c64b00963c0c1e386fb011a022c8e2887924c23b7e7de82909ca339446034c79832e1a72589c3a1063e08642278d59068638f454192bf048628c44cd8963080e102458983630e1231e2767c4431dbd3a8e89b88ca959710bc4018aca8fdb16241ba90590c261a5a1fbc8911fde079c99d945d011a48b20f4d1c5011a3dd4382819103d10f4e2db854486af23943269500800f339c66685ef117622dc30282c7030215dc6d9890100be24e44e58a450fda001c06a835707a60fdc4f44007800e02ac8fa47ed999a17bc3028577138a134426187ed07a6035405580a913d21e8c95243d3999a18142bb908f07a623ca74fc00701524a94561859b0aa53a768048a869d1306fc0a24e738b121a6a707cf8729bd0fe61fc8e0e9ca32db47288bd09ad735ac6ad4e51a68235ac6ac4d7b9992481a6b5ca83134e355460e4ca19506269c7f34c1d9e1236425ddc6ad1a3e33045a14b318d6a2d0a52fc3ef07d206e48a6496f88860fa452a450592de14145f34a5588aa4d424dcc44f178525be2828ece90032d745fd8e4317811f865df81cf16b51d26047833a8deb018c09246a394ea284c5858aa1164217d433286630d3f22dc45d857102f64a8a295cd59089e14ac54145d38c961bd2297c7e1241913fe4008ea489b3200c32d449b84321d5c3ef8f86890714bc0284427918e109c75243f7a2161c343f643d39b260d1c3f682a98e1e27a211dc40b226104e6865810b9bea4ae203ad38f268d00f602583c10c4e01d4324863d0c9e00f203ac5452772140c96d403d8272012c1e08627007600f403a807f03b6042c1998bab05b2129a085c03b007a012c1e0862700ea01fc23082af037a076c09e80c10372070411f81391e06110c01f874d0e920fdc3e486731ef643ac9f48a831c9a269c085838111320e4c6304075851e0a34199823a807b4e3c02583c10c4e00f494f846107a500f69c7804b04ea04e4781803f0782189c154849b0a821304273806d007a0a3c24183d31986118413c941114aa3a8c52f916d1c221ab48fd403d80fe01d401e449b8782012c3a58ca1051e118419983d3809609d41e0862708d2076c0de813d010a036c03684e70b1a41c209cc03f00960f04313803b091a123c1478bab00fe4ee40de86530c9e192409e88e9027208ec10a807529c609d628184dd0a810856036880d1d8104e6033822f01e649f43a68540821718ac5fa403f80960f04313803b06724c245d5824d00fe076c01f810b00ce0b6c16682d904ea129c9dc88dd11ce192434f410b809600ec19c83c126122eac126803f03b601b411d807529c6140c26e8541021641ac25381bd032604f2085c86d20e101d61e080db220d00fe034806b0bbe08ec273881307a6150201dc3c10096042c09c82150ef6189c980849b00da00ec19c9309175600fc03f81db027a037403a850329c500fe2ef85b91066162c43f403b842a1dec01f80dd007500fe09c849b00da08541e0804b0ef64c0401f865309b2333c27f850322f9136627384d922f913fe10a83c100961dec980803f0ca6333c8be803f009608543bd86490c9e333c1fb84be893708543bd849a85bf15643e04215807e18f432988948273042c1e080e703c23be2099c3c100963efc14740758782012c52e806d0782012c19c85df24c2150426c803c807f042c1e0804b028635ec5988ceb018203ac06e81c503b604e416f89b909fe00fc10a807502564db40994215807e0b7c0858ceb03b6012c1e0814301d61dec4b78627002a3a2203ac075026747142a18eb90b06297403640758f0e1e343c78214807f042c02583c10286037409c8ceb03b60b7c4dc84ff0266071407580c1166235ec01f85030ba601d43c786a280eb042c675804b0782050c06e8b3101d604cc09c82df03b626e427f803f0a0603048e2921f00ea08b403685df0daf22845ff45d382564db47dd91c489ff18b4280931c85bf04e408592d30dae012c1e0810b028603ac5988d7b05be04ac9b684ff066601b42e985890a8d13fe36b810b009635ec1e0814301d604ac9b680dd16620a3c5d58205007a08b427f930500d91b5e598804b0ef6141c2a285d300da126e116833317550b7e047810b19d6)) (q (ReplayFast.packedGroup 6 0x2354463819707e61f1403690a719b24aac16782d905aa2954442887d1e96207404e86790bc604ac17d89ab1506234c578cbff0d6a3032515caf1181526ae4cd862885f70454515412b85f6095c421801b1355027646a887d103a43ac52a8891111e1f1493c812b0d2e3dec32388b30c2a0e2c06088d31506266c4d38629013a0d845a98b8d1b222e4a095c88f0cfe04aa3e2c8030efa23543e242fb86120bec43e49e5884a003c1f780bb030e43f22cdc59b0536261c4f2807d0d7642122f3c1910bcd4c560f388e7094d43ce6b390f2a49b1dfc926531190fe125443d530f97061f545bf524f8b1a37d4927530ba86a0cf2929cea50862494a6c1c1e711ba0edc21784a7066e3a923f6d0cd1b061fb285dc81f1d5925e63f6874084fb0eec9cb4097872a111418f8a1d12f226ec85d827d0b86172404b891318b6011c982c24504d52fe65fc88c69a1710dc68552f791b24a5621792951e694bbe3bc8df5176d3a7674e8f7ca5db1ab45c952df81fe0e6c6f88e251fcd44368868b1a82db235c0b652db81fe27aa861c0e721854b6600d946ca5a7469433152cb8f064acc942843710e92306118913d101a23049cb52bf91ae2edc73c843710194ae62178d1110d6515c1b84ffd9ffa231a1a0d07d0ff2330c0058197068139e673c88c681c3038404252b3901e2492957cd9d21c94a962949314a2b71d8c8ad529f8ec6385294dcb1b149a277243ac3bf10e93f1e3f88fc685fb128425382fd06794a5e1de8370a52b0ee48bc41258e721cec9bb8a6702472b3c2d987c281b3048c09280a701b14a4e417883100214a163c18214a4ff1c2c1244c0396d2300c93ec0ff22611aae04686aa9eef2e545c68b930d6a490a264c8f7099231f20dcc7f3105a30cc41687f30fe220c4417801124fa1eec0dc4a8d8696428c7bb41b9836606e442e8859103a110c611927f08c2129c1c58a8d250a33841dc8b811ebe30c2942cbb30f964fda93fc3ef08c549f640e87cb07e6110c6198a8d117149de3e185b30f8d16063e187c90b02159293ad3d11ab149a62c48614a12f1a4495550938c960efc07581429f3f30bc5ee9093184532f61f783e90372119a299c5332389278e2c889e28adb3ea477b84ef0d2a03c49349275112214141e8888f179230349038a8315022a1c5448e4d1336271473f890d1586198c59a918d0dbe1b842b68b9b089e0d0c1c6852b197a456484b8f9e9a17342c4634e1b972e2fec70d8b608c6b172c31a527589de4322934c4ef0d2a03c413c83c3083e3bfc46c858d2596223c34b84430322129c19c9268a4e739fc7205269983230345cd8c2f0d4e233c5418a871c9a39fc84d8e41287e2d92931c6a71cbd495e34080f4a49f0fac999818b00d9038e0718084a47703d45f78df31819348e726862b17dd033e45b8d23224d00b62f791270c0a435c06780c500590ace15683ee813f027c3f882b308e61f043e18011262248ec6428195249d1bde90c80eb258e139430a446588ca22da19fc33f01161bda91fc50309b614f2287c50f187d48b639d8739046613ac03651e185b608da66ecdf519be478486e8cdd05b6137a90fc46107d1483641b883900210c0e93983032417118400851e180d2019c21680e72616206a66fd20b241a337c8f08c68a41b10bc46e8d110322338266fc8bf076a337c11892b6a41710bc1da88bf241635dc1b780e1046231a468892b6a41710bc1da837123f64b62902d1fd113a39141cf8b68a3fb4f0444e51fb8b1a02228fac81f1875021e3ba8339051102160428086a3e72a0c6b3486991321cc44344089876a3db49639492810f022404380109ddb2dac6098bb9180a1ad42fa8eed1615478603490a7295d15ee41687f510fe15ec3e051b38fea178443d519781160abc8c3d2ad08c2128a8c0c1e70c9e33aa76fc78b0c96013c76f828ea2ff20d44198010a2fb237c66c84a0a2f73dec6518a831aaa0f5444788aea2eb2ecc5e48dcd16c945ce5ae8b7917aa2f9c1d38bfca2db149c61f515185960cf20bfc6a71e560bd40bf4d6b8c9e012c6b5514d840a09428a4c5ef209d44c68af8cc122c53f46109800522de0d7c0c08fd0a08b221c67389c5116e1e8c331502b806600d458f42f591960bd44674cf9878233e27d5c7871a553e4e2138e798d1e2032724c3b911ca22ca70ecaa301d6503493d48f98ff21f1639c85891ac91de63478f348d57023c23340f191223e8c70e88d90f8a03c43558f9281e303c42128e4904663a9a355c4250ef2387446b80f1226e3dec05288d507a241141b8928907d6110c35547c59c3a235c89b80f111aa23643bc84251f5623e422187c491f303c400b842519ee02ec774917e8f8b3dec05283d10f8a1aae28286ab18122d84776915e8d5714148988b5f0d562fa23e2c019002e0394724837122fe0ef403582db059a1c0452f814902ca119c04785650f8a23e48a4902b182239e45b4502b96362a0454489c5121a40ac5bd85f50cc940ae7a9902b16c545265b38c0f1cf317d473c5131a2be2a0c5408a871aaa271473f861d231a42ec13e86650cc61b842c981530966073c4a88b6913a2445c27e48af915e2d92822c8a71c3922be5ff8bef0d563062078ce1d0ef2109445f9137230e03c475382cd281103c68228207059a03c40ca91f281e303c4036837122fe162445787389c3b) (ReplayFast.packedGroup 6 0x334e35689f7199a39346648cff143e3ad475882f51c7928ce519903e8f330d0c10c89590f31332e1a182190c0532b6697835e9957267c2058ed6990b13443ae8da8986b03ac8824b8d8f160f0c81a88e30672191c76f808f1d3514de1de80eb273214dc1b94a47911e2bfc4489137148e2ffa57fc67509dd28a6a12943d0dfd0e361c68bc893fb223c48bd1371865235685a872e82cf45fc3a740ef82ce19cc9cf80ee82cf00640468166915f129c24f81b3231116ae8a085aa90e31b6c6e58bba90d73a9c4078dde8f8b235c7c9477186861b0e1d086c28caf0e84631840b093629d2298c01f16a910fe5af8b59195a2d8a1e4c15b07e10e9e8789029171907b65b28dad173504ae2a692a8801707b4005877111aa04ac9588bee82570f2421f800b0ee22e6c4488af1025507b61e4800b0f121dc43c587c50a620e9c32b81ed11aa079c1e292528caf14c40058771079210fc4488f7b02562e6a298c00b03da235432b43a798460e9c5ee41ed80161e240f6877117b907b621f800b0ee230340f6853101e2002c3b88bc91a8a306464989f7199237dc5d943a797362e041d38b6483db10fc005877103da1b4660688910d6a2ffa32bc3b9085e4ae44634569981a17bc5f7453596f617bc5bb449385f62ffa1e4c43f00161dc471482fb8bea3032095c1ed1b4a002c3b883430a6207b43c4878b0ea21f1409582c9266e255c64b8bdd170236c45f7412b8f8a002c3c587710f1210fc1a181ed025614d417d88d517660f247fe858517de1154249838f1701124e78483f30686002c3c4878b00a21dc45ff83830c7603dc060918b078a04f424981db25264e3229ac7f307930f245f7412b887e002c3c487710f161f1477f87cb0fe621ac242838b078a04aa17dc53100161e243b889a5199a2fbc17d86048a631f140058771184507b6448800b0ee22ffc29881ed21d6002c3b8843f0f161f145cd8bb3181a2f2431493eb0bea0fd44cb89af136a25641ec933705261fcc97387c68a63002c3b88bef00161e243b88bdd00161dc43e28c230a62002c8cf843f0a0a1dc4268930713ee27f45008d4f192e268401b8b3d00163424268843f0ee21e2c3a888d517362f245c08343207e2c5c57f87cb122e15ac7fe453194aa002c3b887c518461f14005878b0ee21e245ee8bef13562a0c469881d13661d445cd90eb17662f245c08aff07ea43a42688e39199634cc99b443f80161dc421cc67f01e907b646a90971b4502fe502866e813b02340458842812b02fc042400b813a002c688819510163a9c64287c50fe6365c6fa8891012a0ce42b685050f8a223c94b93370a6902563e2800b0fe6202c6cb8c8511223a9c04e887110ba34440ca8191031637d440487cb11aa223c21f93371ef614141818531116610e41c581ed13d2255c4b28b9b0de2308c4bd89a5192e335c8158f7f0e520254a698bee8a632ffc99b85051736308c5f7896519ae36bc6c384d11ca910e699b86d11ef614148d58d53222a0fbc2438461056222cc0088017003604642b484390b76194c27a89fb0a610c7627a831c8a632e4c5f38b5d1f220bca1e4d3371846361c17dc4d117b904ae37893371846255c64b872928a20bec5ce8b6f172a04ac5c742fb85f62e0c5a8870705e50bee10c8cd316be2d9c5ac812b8e0e1d74656409d801634440ca880b1d4e1f143f98d971bea223c448843f11aa0274441881d0016202c7538c85112214143e287f31b2e3dec4478d110322062c6fa880902560bec1e481ed011e16dc1f583ef0d560ac4253801b115a13c429e42fb9122141444793370a62210c1859115094614d2095c5051ef61f1499b856d21d6258c54188d308aa2eca04ec00b10163a9c64288910a0a1f143f98d97111e4cdc68881950322062c6fa880911aa027409585e5087e14c42b690eb26ca258c2518a8305f514c64488505111e4cdc29884a70cad14c644788911736141499b8531078a195e35591ab0a6b43ac7d782fa8a632244447917309e748ec5b2443f90ea0dc445790088257002c4058ea7190a224428287c50fe6365c7bd888f266e34440ca818b1bea23542ec812b0792442443a83710036013445685150a850f2644885051ef6223c0f683eb222a0044230888f266e0bec5418cab12c50c0e4478caa85f7223c5e48c19240e30320f6d33721d6258c4b28a8313124f749fe8ca2825715b4781929721d625944c493dc813b22442828d97111e4cdc0ca8191031637d4260843f1b1e14c42ec85350032006c4599109025602742b693ed22f504ae251830307de43ac6c38bee813b4cdc1e4813f023206f48d590eb12b2265c314400b8f8a23544638197111e224404e800b0b1201b466c92ab059e0b6416a90eb14aa221443e8f4b103a0bec33f860f0d12184c7bd8acf025622cc93c87c7071614d442188d30516022c54183c903da269c70b80f71b890bee2c484f30056178c34b409d91aa231c04e806b24221a3434186910b0a21ec17d8c3501e2295440e869111221a0c282868d1ef6223c3e288d315062a047268d55138a2aec5f78bff18462ecc6068b430c3e04146498663121e3ec217dc8d510f6207444885051ef60fcc3e282fb1dfe0ce48758891111e2e6c5f78bff18462cf457e8b8117660e3c31d84551f8a48ba21cca290cad0bee0cb90e50ada10e204ec891111e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33f2092c18502493376325921a8217042c6994c9f8c8640d49fe805107ed28d651a8cd71c21168e2d182e9124531ce0c0847506b64a8a26bc4d71e0e173a601c5ef0cca198c74f815300f2154a5d6c3390bc61e344428ba98fe6200c4058d9696af200c7738afb845e3a92579cca9085a09f24b0c4531d5d22c641284511199001e6668007224d21a61a480cb06c51eee4bb82488993420439487270426132237ad0dd2459040e9118103269d18c6318926c8d8b146430246b78dea181a08ec39502391a8e0118c728d2b414c81e45eb8d5a52822f4c6ad0d450f1e9fe83c68bcf002c6d845bb912e21a21d0c3a10d8915561a1906e85ff0d2c876416b85fe2bca072c82d1ec50216072808482bf057c042416582ca021206dc0db0109037e06f808481bb037404240f382d6021205dc0bb01090296052808480330064079416f803205ba00bc01702dd046600b811883a31adc6e8419d813243740ba87f90f9621d40c285bb11220674619878503a23fbc66e42398d6a397a0e8cbef17362d9406880cf181906760ce8c33116e29bc6648c9e833b1c4c2358f7b186622dc5ff819d04f215520cecf7b183229e473f8a751aaa39342828e110c3a187c11c8695196631ac80d819d09ae07444b089ca8473141461988b717de3dec53a86951c9a39a411c45bb912243743458c190ff202646198f7b0f9622dc5378a79199239fc36f81850b761fc43e59375119630bc4258b568b771e1474045319ac2457a0c2cd230ff2026443a87fd21ba1fec3f887cb030a30cc34581e511ca2e6c00f8c0d17de2ecc45b92ad14ea0bf472683c521362d920c2c7f9186606143e58f9d013243220c2cd230ff221d43fe90dd0ff61fc42218d251752179c2989361255a3b8c98590150bd215f425c81851162229c24e41858bd61f2c0e2818503ae2ed415587bb15f616ec3508c030d2b29e473f86e1183114c62f38695175234942218d2310ea026486e87f111ca22440f2853111631ff43fd87f1255a3b8c2519015067a415417c857d0f91179e5d48d250886348c43a80990ffa43743fd87f90fe21f2c2f392ad26163b546c541ed83da2fba2f3c4431b1231e49b081e505fa362c458833d011e179c3508c331ac2460a34ac7f1175201442218d2310ea1ff486e87fb03c20f1434a8bad1b1212840c98b2d26c136264729360975b0f1495688a305f91a566918d250ff202647f78694975334942218d2310ea02643fc87f10f961e0c6c48bad1fde22445d493ae975b1e0c69284431a4621d404c87f111223624298d4dd281614c49d38b8b1be62eb26c4d0dd0ff64ab477183eb202a057c6c44d259d0e1fc486e868b0ff21f2c6198d25185e30645abcbdd0b9622dc9408a79119249ca575caeb16ae0e6c5b94dfd975e2f145b08dfd17f537ee115820a90eb21d4691c0990ff21f2c4488cdc9a1f1ad42278bc099bb30cc5e48af12485327e7bd933890eb21d43fd91af0ff2026486e87cb1db20ee41b880c11122348c53a8c03916e30ca43ac7f9013243743e588911bea065482c83710e6e0ee44568a5515c621d25d4cf7b0a0a2ea48c191eb29b92ea66b0937490eb30cc578889123061bfc5418a8107e6355467388752746331c1ea4b53980630424a4d17517fd026686e809924ae223c04c46e78886128204cc7f10dce0264618936d0ffa1fec44e889907162d4c3b0928f170102664a494cb01321f2c4498ba917724cc46b08b0a97531b9c3f88099175222749a6839f07322d5466e8ba4975322741c5839d0dce532c44c8751175229bc664928f21e62df25d4c7cb116d252637387f90fe230fc44e839f073a0e645b68b8919ba2f42373c6e712921fe45d4888f187d2ea63e58099299622dc5378cc91387223c5dc8b0b11264cc2373c7f90fe2532c04c90dd02ea1f2c7138b9f17462e5c5c58ad9116e22745378a79199239fc44c84572252270c1cf8c4d18ca2cac42586e69293327c3fc94cb01321f2c6188891176630cc4a4933f08aa1bfa5b4c45525e52d4e1c58e7b075e0ecc5e68c8f16d11cf622b83151de505860b080848a6314c45a94733a86e22722aacba91722537420086fe81331ff404c8307a53a13ba04cd4cb060e1a843fd87cb0aaa1ccc45b8a6f1992233c221809928911cce2aa83070e661a843e58f9c8e6743740b184431a1e1fc439983070d4215543e588b914de29e46648e7f1c4e2e7c5cb88991196212c36f45558e661fe461f8e2717450c1e86e8163060e065c1594307a1ba058c66d87fd0ff215540428df5032a0c1a399d0dd02c61ff439e87bd0ce61ff439e87bb21ba058c3fd91af222a3cec0088cef1bf616d4763917920b245341dc87330e9e225239ec73d28b137ee6fd87fb0d564fea2aac5610ce6062c0b5806d0aaa021271ec5ed19fd38e6324926c8e0713743814e29832a3a9c33f80e5059a43f270bc42f118e065488d880d05b631a42c68d97230a1a5a6efc58d0942127c0c882d700d9372e2178cdf118d362626e80848ba71dbc66f901087ef22441e281e728ba3a241fb41b181d60efc0288d890362224473184eb21964c0c1b941b1a1260efc3258e650362174c97d81189b634bdc95b4da9883234e494892d7094d368e9e991909a130e541a18d0898e719943318179095a31ca6a9d0971a671a4c79a4d2f886e0dc2684c2191955) (q (ReplayFast.packedGroup 6 0x94c09d8c33091206745cd8bc90cae113c1d08b7e891302f4408413b8c9a22cc5518891026a094c6fa8ea50cf21a3c79a8e7905a240242448cbd011e022c2ca86d902761c12244caf110b9094e32688b3026a094c2d887050912151c2a284b9111e16542d785b720ea16d43448d651b1d16d63778c328b63193445985b5009a46a409d888f026a16c42138f068b6304d483a864d186618fc2d890030ddf1f0456f463f98661a8499c8a8119ce500c45d8adf07e62ccc79d80108b6b19342da42538c9a22cc2c48547009a46a409d87050d1a1a844478c3304a629fa2dacf750b2b19344478891238904d63c488e10bc616d409a806b0b16439209ac5b5026a19343c488e1153a2a8c2f1800b111e224407a8c790d3a019c0f190e50e0a16543f88d6325ca400c421459580ce439427890c50c7e006c2ca808f1e9a1aac377463f8d421b640458f3b25ca207442e45b5a26a23842f1864d0f1222cc54e90b902761c142da86a1026a2a8c447889101ea3bec36c801b011607040dd901525ca2074421885d0c7e1fd48d5485d94aa26aca4e4135953a19343c488e11166178c42e8615026a42e242ec8e10f1222444478a9d0c9a22cc2f184db09ca2fdc009813b0cea49ec382885d1ac7023c04586d890bb4b94801856522d6210c42e82cb0f8d2fde848808f0b6e4b9254ec5e311c21e2432681e9809a223c44881e88c7f178c4708d6f0dde221212fc6c316f102f605e860104be2a7405e825f0c7e18043c1888f1fde03d44488c091ef2358a31fc63f20e92a762778c14817b02f47438bf6817b3a1c83a80bd17e1097e12f8a9c9ac741d43c1942d16022a0444887cf1ad2300254eca9d20ea223c6198601017b1f3c05e4a9da0ea1e0c60d8c391fde18fe4478ade84bf1a9c447942d1502339c6b1423da26e3f8c11e88d91f52402444786a70bde2a745418a811512266c4e2890d0cc62aec59e8afd284a2f241a1838f197e0c7c1228dc122b240ec095423d9f523fc489b8fe30d4e08f476489f6847b1c4c80485ef0d4e08f444788b311220e2c4658a831502269c4e2902b0cca198c2a5854f17fe44347088cf51f1a02bc738423d8d4e194c31f823d04be2f52014cb43005228126fccdf91bed40f64fb8d4f22c540a64b08cc101f9273e4e791629c4b389464a41af818206ba804c88f200d3ff6620889a9f9f34245e44fc591ae13fa7c8d04118c93d8e41687c28e57132c3954f4581c20252591c81f16452bd6692892320422bd2679c373046633cc1b84f299d4e10d4753823306ea3a9c1198693101a184c3a0497990d63a9c33f88bf046625e232bc65717012b7ea12900715be407a783d40b01f53bce99c8a83134e50941c1492d861624b276bc7df198d37b61fd8a7514f6269c4868c2f08f20c7c6f68b509dab045483a4eb383be0042757ce15149b29347ab4e9b94ea2a0c79589189cf717d423287a9209d39564708643116530d61dd8c349ba3114c79441a188a60682696d1db11752f7e40e852695cf33743c581b0957f239c19c85e324a9047e73d88b5023e223c42b411f823e3134a0e411f916a2b9c08f808d1d36227455f8bed073e2f7c01f8dd0957f047c74d8e0711322afc6964e2788c205a41f5411f8f962b9c74d86cb1a5a22d4713811f113a39545ef8bed073e00ec6e84d2d912634b274dc8b515ce1dd45f68e6e95ff45fc040874e957f1d945bf8ae70f962274626931f283a047c19c946b11ce2afa367c4ef15fe2e32366c6cf0d9a0042744c87d1e96210a73dcc230faa30b2734c2ff1ccb38ec6b346cb91ce45fc8b08e648d93239c36486cb1ccb45fc008833110f90aa61a682a8984b088c0434b358b0a179255fd4db11092ade8bf887e88db08fc1c4411f913a39a4732846d15062a045438d5519ce39fc44c8e0711762cd42e286df0dc2147c55b82c708ea3acc3118901023e3d12236c8b5113a2fb47348e6515ce1f2c46788cb103a11b436f86e10b7a11c444c8e070ea22f1c19c887e88db39a44658e7b119e0bd445a889d17da288450f8e4d19ce381c45d8c2508da2f1c55f906d1e5a44745d88e5504f2507c8fe4abf8fb6117455f4e7b904e381c6124e659cca305a55fce7b184a1fac55f4e7b8fba1f549374e698c2e1ab473d4bed9cd24c3c5f6839d10ad39ee9928e658faa306a6e3c6bf240134b660087d517f92fb673d8e691cca371c1c5937927fa223c4488bdf266e1bc40d88d2d17d93a0632883f69a5b223c07a85051d020d2c07d84191a5a308a740c5051b0e13446114e7b9cd24c3c1c78e5497db2fc43ea8bec97bf2f7c3ea8bda9cd32e241ce8fcf10ad39967328b89072a2f42732d30f1cca0e545e34e65a61e1f541ca8bca9cab417c5cc4dc79b8e4c3c1cd8dd196ce1f545b14dc797120e6c5b64db191ce4b1c250849f03ca362e19b806c94531dcc2ec887a817b223c07a88911866401c5788e5e817730cc4488b9b0f96067457f8af11452137c4488af117fe019c16e82d126660fbc90f8443017a05bc00b88cf01762a0c87c89a71dc22d926c4c6df0dc215d46e3452f9b6614bc10d872e9a671dd419c91bf10fe239c8674d258d76114c4674cf983ce239c67c4b5581f62ee41cc8ba501f62ee41c9839f269a2e2c01d8b549a471f3c94d4205840a08d207dc88f1765018e07d80c50c12018c0904cfd8d7a) (ReplayFast.packedGroup 6 0x12bc7da463791be3f22315c33111ce079c98a84a51bea4ba22b7c4b10cc62d0c2b7890f1f7114ce3c7804b0266023c29945e78f1614dc0278a5c8bbb4a7434091328b6b174400845b381e60fba2d8c5c30d4a1b7a2b4c563097e459a284c63d0a7e151c284936c8abb043404a453b895a154a28ed3f31a5504c6354813089df243c33144978e160d444ac44399202246c4a988fb095a2ab21eac01b02750dce16c819300d903d644780f48473113c8af41e9919614ec46641af94562d8c7aa8bfc81eb007c07a81e920ea06bc4658a8119ce530461941af97de207c61985691702303455d8b3d15fa308c3ef81af1f4107a607a86d0812f007c1dc80971122239444780f50bce07a407d8af120ea30cc5858a8119ce53020d7c46514de26d405ec6650fbe22dc5378cc914ea393446588cf05ea208c0d28c5b13be02f42b784cb0aa502f637c860b0152420204bc01f017a224400f82390eee2fbc07a80971ef614141dc81af16ca4a1c36b80c118a60dcc1f993e318662f7c64142398772007c05e88910472223c07a8bef17fe14147bd81af16ca194c45986d70182314c20c84972306281c0a041af9ef62ffc6f88a051aaa3334541862b230652f40d74239803e02f444780f5012d02f61dc88d90bcd025e7bd8e5c803f1e0c00f8123012e02f411c889109de223c1ea8f7b0a0a30cca168a83150235546738c511cfa4f621eac64d1c9108f607f910c847313bc447801f012e02f48048891047a06145ca926704722e4a0c2cb6524762ffa04bc4ef0246025c3c183b929ea223c0c2873b0e7208cc27384dd258e10e40364097911e1e0c0c28096847b305461e8c07187245a45418e4d0ab9048e091878309de08f404b888f033908f600f87832012223c5f7823d07a9048e277889102450f566198adf182108f661985ef15be4a348f588cc824708f4804801f02460f5460a8c0725b62db21eac1230a3a08f480483d50a7623345408ce70b6239f460745b18d6a39f4600453b9a1e26e228ed28d16a50f5611e812328962a0c6aa8a8119ce0f542278b531cfa2fc45b38f55180108f6447823c849717742738546847b06143c1873b0e7208cc115824b09ce01b426e86ab047a46bc0af83ea847b007c0c280fb047a30cc5e487c3103a5012125c0f5159e505211ec0fb052630cc5e48c2f07f64f7c5c04123803e1e0c05e8123111e061407a873b0e72139c26e907f02764ddc089808f159d048e447801f017a1e0c0c280f5012f1cec39c8a6709ce137409d401f91221e0c04b84ef0246402400f824b0a76007c1258783012e13bc0918f7b28962a244868a81138a2a0c4d3899b20ea145c28e85b118362df411e8b96824723ac3fc8a670e72048c3e3451da0ea194c277801f1ef6092c04b878328962a0c5408a87151239344cd89a71aaa271473f890d0b623e8c70884c10dbe14745a145b18a0a2efc5948bf1154e2ba45bb8b9117ce2fa4227838f06864644226831f0cc62c5c1229123025516ae5438e7f150635547268e1119ea463c659908f1ce23e3229dcf7b0a0a013429d8c0917d62d845fd8b971eae321c6d7453b9196321c4658a83150e355473f88010dc21b7c30e85bd09ea150426086050fc1092e29d801f09de025c3c188d91dfe231420f88f91122203c406844308be11840c890090a0a3dec469801105fa2a0c54383c51c9a269c73f85ab0dbe16f41258b9117ce3b845ad424b809a4c1c2608547049621c45ff45ab9c362faa29dc01f012e10de80580fa803f1e0c46b8b0f003d025e89b878325664a1482c878325664a1421b8175041a14ec95f878301e2145496585171122025a29dc3b911b2385c1b8409781f62bac52a8b530a0a3dec2d58dfd15062a1c6648947134e355473f8a910a760f5401b8f7b1f9a1b8440081cf1b86025c5af451591d61fe49bb8739159e139c26e808f022604ea244c3bf01ea4a740758d4b219512060758cf28873038462943a19666210212fc74109c60212129cef124f507a61dc8edb083236a49f18c5307de487c0f392890cea465209dc7c30f8e16cc2b2401f826a007c447813b084e2edc783413b911e04ec33a80f4827704d43268891111e007c09d85d7116607a440e900918662f248e187c1181a50945ff8b81159e457c2a1914b23522e6a0f4c88f181a223c619864d1122223c00f813b0bae1774459838b03d22e6c1df91a904a62ffc35a8f57150635541df8b651eaa2fba129c1350c9a3a1c3458bff16ca01b435a8f570bea03fc5418ef31aaa0d2c31280fb09ea150c2608acf1e9236e20f4c891111e094c7ab8bc90816452c0f4425397820d0c12f41e996f21ad429340bb949a214a00fc13503d22a8c09d85dd111e007c129848901763c1a129c89108723c1c7e292ab266e20543448b9b05a214144b793d12669007e09a8185017a2e6c3e2801f01f507a66fa804d0276175c2ee864d11660e2c09a888f276622440f485430a2a12f412992e1030a39e49254253803637d43e5910923c201b41ba82d1236a25bc344881117fe29a452f80fb18662f246f68cc683d3223c6fa85dd04a607a434c88750ef213c431b84de84a737d400d84dd09b644248f091b506e907a644781e90d124afc6c741e98bae17740f48e87030a03d45f9869c83d3204426f84810aca29a209dc64d03d2223c09a90751546))) (q (q (ReplayFast.packedGroup 6 0x28c467383b9241e30b2523ca47111e30644488bff17ba1ab4448888f005619f41e48d6701f650c499c4ad18886233a1e4ca871cfe390461741b98f8e1f2479b81b907924a4a44acb8d206a0f0c19c88310c8e3b7a430c88f05b20b4c52f83e908be3a22092c88f024a4a4a42dc77d102648b209ac11527fa04d2382c8e30f120ee4926919323d64b1c03688cf18a6063437346c381f61b0c5b78b7321324d62361cb9b1792452c74741d998660e2c65a8b9a824b194402883f711c22244005881d011a02740ee8ad110c222ac092870510b618a40ec8fc70e72299c56787c68c5319d401541d9801606ee0dd81bf973207645e38b7f0d8630aa0ddcb9b17023f3c6194125912a194402883f703ba1a8436381c1037e06ec09f8c7514aa234c541899b024a18a2430c1dd11c219440a2886111652b460ee88e10ca20efc551814510c321840df8704952b106490f47958f2a40745bf47158c9e317a37bc5f50d6a4b7a255c34b177110b60ed810f02810ece06e837087570be48a842fd80660bd475a8fbc83a30f641ef817b211500de01b889c826f03046bb4037873a00da05ec053006617bc3ef8465116e29bc66489b51c1a02f2049c4a705ae0bf201bc03b026e07445c4889900660edc01d8d7701822dfc01b8b77152a1d4c8de8893170a2de40498d831b0a10b47bd89f7262e099a0e8c1d1007604dc01b84ab07562814540889907662dec01d889316f214d68b1837d22bd0ece01d8b7f0ea62e1425583b3116e29bc449803316ee2a545bc80931b8e099c35086ad279a2df21d9cb7f0ea62e145bb811f0e421c541d9836901262dc41a58d86875712ac01d8b7f16ee046c67383ab1c8a22dc5c2811f11260da40498e7516e112ae01d8b808757014c0198b77152a2dec722800683a30eac1db837101ba030401d813716fe0eac01b8b77076e0dbc9f1823723c20b4c5c081d118ee2e0c3838e45170a20044498d8516fa2de45c48bed20b60de425541d180662dfc5bb8a9516f614d421689f71a9e22643a98b85112620045bc8f7b03a2099a216cb770a6a181a09bc03b07560edc1b78371045608cc06e8c8f11321d445c08d9d04ea04dc38143ab807600dc20c8b7106960eac963803b085e2e2420c8b71085a0fcc45d8a6f19921bdc40990dd170a40e45c146f791321d4476043ab807610bc5c492c707e60eac5c1889916fe1d443a991bd170a20b42ef87f526210ece44991bc87572dfc6e78707113229d48de89631126024a01bc6490ded00ce5948b09006e2b8401983b307560e741cf8ad500762b421d5c3b316522c845844035a0a21c12019cb2916122b9401a803715c200cc1d58ad923f640b456a43ab96522c2444e8b2907262c2201acae516522c247238b0515ca00d457c8b291c0e2c2201ac03315fa1da439c86130c1e0ecc01b8ae100662ca4584838b19e62b641d483ab15aa00d4568475ba4f20cdc75343b3965242aa01bcb29189a2c22019cb29161200cc50d8ad080670ecc56a8ae916522c2457e875b160a391c5728893113200dc44e8753141a2be44d68add00662b8256ec38b16522c241d2936715b11d6e1d98ad516522c2457e87750eb62b9444e889907161d6457c803515c20e949478ad8806b2bf43ba8b2916120e4c56c823115e500ce1d98ad516522c2401a803324920e4c56e8ec715b11d6e1d98ad516522c2444e875b15c200ec590c39315b11d6e5948b2087672c943a88b2916121d94572875b15f21d84582889d16522c241d983a9075e2b4456c8ae1168b493459ed193191d2c965948b249673287c36f4b29911e2bf2592c89916112c861cc8b089633014c45b88bb0cc61994163857102f646621bfc34d1f49099e0298d4f20ae04146648e3d119e0bd41bf826682c3058404a4559a5da2e5a0adc2ad054e05940ad855900d925be0458cbc90e321c43f988dd118e20b43f987c10afe3362438c00b18611d2e3c691be892b423c082903c867f076c9228cea80e7279c2a94071892a01be1478291049a4a6202bc74b067d01565308ea10f8500c639f84b9194d00860298021006231fa029c05500a6015c037807100e62c9c4b788709623239c251888303be2c4258accd9118d2c462ed801095230ce45484b0f8f0e312a56fc78128f92a7602583c103ce46048e381bd24f60ccc8354a918782498253fc41f249e231a515c15f00d9109e46f924f084d25be44e896f07322c824b7ca7f12de2c545158b451c8a2ce4118838b11321d448d64a2b945629fe1c98b18949b367493c4a2b92de2c541cf8b1100762c9452692c711321d645158b39046209f2526c96f162a00ec5928069113228ae4b78b150ea21d6459c88132021281e3c08d269373489c116927a93570ccc89f496f80de01c402a807300a6015c593888f1f862d2243ac42f28c11456475931325661fe439c93770a2a3a9c2be4871911e2d2242eccd91e1121061678ea4902b0b9c190402f805e1b82400c3b726291f8662088988a3b026428e4777866601b237cc7390e7613ac117868b00d914de30a81971ce510ee81a800b0a6e1a0406f843b1e6e01b419a82208ddf201c93d46d9905a3efa36bc13d0282193c02846d1a62a37d47a546a996122b1c62e46a58f0246fa326c2c525c6193234cc77d0d1632a2335c39119422c2a329c775237d193638e866a8c7f) (ReplayFast.packedGroup 6 0x8646738999156a0d8c0df80c307a50bee1fb82fb0d1200ac447889115e239721fbc2fb2012190c47288b3005622444478e870f0a01441fb837f97fe303496d8b6485f70bec343888f112200ac3448af117fe30bc6198c23181a1f7c2fa837f0d522b5a1bfc54908c90bee1bf82590056190c448888f1d0e01441fb8bff181a2bc45b282fb01fe4b7c4f580fb103a094a1bfc88f1702190c47288b300561a24448888f0f0a30cc5788c2f184630343ef837f0d53207472f437f911e22445ff85f500562bc493d84650a9229a2019c03306fd099e019826680a7014c354464d80a6193248fc053233124760298fac887300cc02984388b5700cc2d5452f80a614ba48dc03300a6362248cc03300a62bd248bc03300a63a6a095c053006604aa481c05318e5132602980330991168e02980330b451a8e01980530d4524060198cd2800f00cc02980068b3700cc029859a87f3014c1fc48ff80a63f420bfc03302fd00b60198053005923f601980531d4523ee019805321ed1a7e029869e91ef014c0198b1287bb014c01983dc91e700cc0298f26823b014c019811c880b014c20248ef80663772456c03300a625aa454c0331f9522960198b1c9147014c63d43d780660f5a44ac03300a633a220ac05308291b0602980330d8120c6029803327c920be01980531fa51e3e019910a8ed700cc02990208df7014c95146f18066014c8e0441780a6105a2fec0330bf9085e0198053042d026e019809a8dd700cc83c46cf8066420234ac053006642a232bc05300661a52314c03319d9179e0198053216116ce0198b2a8ad300cc66245338066434a289c03311fd00260198008891300cc47e4437806623da1f8c05300663eda1e9c03311f50f1e01988f2874f00cc0298c5a865300cc0298926860f014c019892284df00cc029890284ab00cc029891c80fb00cc029807c848f014c48041eb80a6247a02fc05300bd06fe029891a8373014c63e40ef80a636ca051c0530066246204cc03300a6369a015c891111e18a4447889101de00ac2448c19179206e45ff402ba26e028c0778891111e02640158c1911de2f245ff8f03037100ae44788910056026407780a317361e3c1e38e51074e2f2444881bf17f6020c5b041bf8816113c448888f03722d740e78d2c837301fc5b240a381de2244447802b01323a1c33f81bf014630cc5e48b9b0cae41d2051c891111e00ac94e80a30cfe402c07d82a724ae03bc79b847303722b1463b881d2526297c336867104aa06dc1f9826f24e250a4221809501be485c72840ef81462244447802b0cfa03bc89b81eb201603ec9568e2727e2117c008856108864a74a648f49103a1f2c80f8c3283d703bc448888f00560264323867d014622547fa8bff18321ab494e83330a662d9407f866b01f64ab471393f10886117c7708011134e5324541881d11a103be448888f005619f4044888f112200ac04c8e8717fe30642448b65014607ac07d888f01de2a0c4d382ff07362e020f5c891111e00ac32383b915923a1c20c8edb18a64f8c94e861307de0b6c113856901e503be3568891111e4dd48c18def08863b6c40e93e31d7d028e448888f0056026432380a303d603bc18341eb9122223c01580991d0e27f405181eb27fa091a0f5c09901461e24448888f0056191c94e806700d60c1c19b88e3206a013480580fb255a389c0f58329002217641e98882860f2244447802b01323a1c4fe8247823e22dc5378cc9267e4ce2114d3b7178903be1dc8ac88147223c48b888f112244dc01580991d0e30645ff86ad26f2402472f40999122223c01583f1013244dc18380a30f96201c16e82d105b630cc077836f06ea22ac30992e081df40244478b9b01de0fbc9a580fa81df223c5cd814901de2da407d40efa0120fa4221901e81470c1c04c913707e22244447802b048e08341178233059a0b6405187390efa22a4804876b173630cc30a83e90686030422190752636407c4cb87cf06c60e3c5c140a3860e0fc4123822f00a20b6411482cd05a608cc03580991122223c01580a309c6183c309843707de025407d940b24f2229c2898f5d01de045a289c891248a337437d44379122223c01583f109c60c1c123822f045208cc0798436887713ac39b8c8081332244447802b253a0fc404c8247045e08cc166822905b231dc2d9843687e32244447802b148e1b3c378882f0a260c1c03587f70bca0fc47a487c7268a03ec9bb949f059e0b2c21d80512016398c1ba8e3514d6021221dc78b110a229c14443f1948e1b3c3789293103a44dc44787bf087605a41f883ef08860fcc90b8c3288771b3c37887bf1fda158c523882f060e01ac2f287f71062207489b8891111e00ac07d845518ca2a0467388a30c2a179c80588950876500c37545e79122223c0158085044e082c12a83bd0bcd228e45288a9115a221419a82d305aa0dbc80546f18d9e291c448888f00564a743fb8a690f86433c1658881114621fa367c88f1fb6306489b888f18661ab44478a47112200ac08f8ad50d9e1bc256cc07f17912b5608f86ad111e291c448802b15aa1b3e3678d6126711b3e3c590350d9e0f0c19c8cdd1dbe013c6b84ad5911e308c08f86ad266e2b5407d88b7248629d45e48a310e52083476d8b8104322e6a56ac88f1846047c3568d67201647945418a811792)) (q (ReplayFast.packedGroup 6 0x4c00580970126402495a88911ef6223c5f79183111e22440158013012e2ffc7bd8a83003e35547aa409791b2110c22a8a7f01f5024e448802b00263dec447923111a62a0c6aa8093003e3d545ff4093911e024c99b92b517dd024e46c888f17de1a447538cd9101e231a00fc00b20ea2a1c73f88d9112200ac0098f7b003e024c5fd8b5d1c820f145288bd48127024c389800b20ea224401580131ef6223c60c8b9b079216aa049c8d9077232e48bc880c803f236400588910056004c7bd888f266e2ffc94a8601150639345cd801f183230340f68f031f3d007e5c08a81138a2a0c4d3899b071e24f41c18c19181a308c08283c909de2eea009c02b1122223c0098505003e03d400582c914c6402499b8093022a03d400f844308aa109c07d409381ea002c009801f01260d5c04b83028127223c00f80f514c60b2499b800b11ca224401580130a0a3a9421888c70f960b6c16b8c2f10ea2e6c1a1896519ae26245f78093035e048c23f80d10c15024e47283c503ce51c40494123887e06bc3aa8b58822b2bc491840f581ea00ac00f88e5002622444478bff181a2fbc6198303173637cc5b286511fde048c5c09501022a1e145ee9075248e308a091c38f04b230345f78bff1be62d940f383c50ca22bc455d8505092a048c4fb8a011a9e26d44d091631e46198c07b90f9028a030402883630a2e083c52d412384b23fbc1e28c3317de2bc46068abb11ca1414893860501821304596848300a244d49019075017a308a07ac01f112200ac0098505111e03d4091812500a206c40ec8fdb22ee28146668c0d17022d9489392df018232dc07d41d9805622444478af08377303409a8c3283633a0400f4135942629d454186650cc62c2c34f41258246004c00f80f5112200ac282888f29da2ffc5788bdd1866308c2688e1113ee39346a78a7522ee3e8476a412380263bda07ac3b906ae410c07a4119878e03ba00fc119112200ac009888f179250940d88b65026a41d400f88d71e06048c5c08c23024a3d4c5cd92ef1859007e447889117fe00ac606907522be2a046738c331f42451c6118b9b29da007a0d8c8910056223c606927d17fd0466448802b111e04645ff8c0d284a49f45b2416d889e44c208cc119112200ac009888f17fe30345ee8bc9284a457c5418e4d0362308c3c294ed02da2e6c8a38c3283632fbc2688e108233194408d8013005622444478119077e06c4422800b18662aec5ff8c0d17de50948af8007150106de18380ee836341d40288bff181a2bc45e4942517020e5418f9131267203dc5448145121a071423e4119802600ac448888f023241d45cd81b117fe30345e494251702451c32f8c330f8a03ea0d8cc23024b141455d8af117de2f2447b8b808233223c00581bb00160144009802b1122223c3be8119194e32a47e3873b0f9606c452a8125186506c60f186510362065409f41b18036224489c808b1e5e06da092d3cf15e21bfa08cc65111c21df4459838b0056002c0098891111e299c09287cb100a04641b980c11c160fbc8758c33279e41347bb41258efa23840098739024a0b4c87282350bc2006c276411994ce083432888e10efa22cc00580511122223c409880703c608d409f8119036e076407d412591c21df46938a670016004c447873910fa13b440e8125003608d443086c31865004e1de81b100261df472a838b0e2600ac00586431122223c6198bff181a2bc42fa830317360f0c64f903516ca2e0407f916325be283407d89ad0d0e4ab464a8443168e1a621e1cbc9284a35645418a891336269c4869113195607cc96143bd802606c4345885a802706c4470802b1122223c0098e1d17fe30345b280ff077a509489843bd911e06c400983bd1702238470e8b65073622445ff80ff005630343218e4907861e246298bdd0182010c2cac98522c50f0e34392c6877b1e2c1de8e54802706c4005888f0026045464f81ba85f717d493a40138d161a1c93d81b1001600ac47086431122223c6198bff18463034578830317362d9404185f501fe0e445e49035066e01345c0801304322f74021916325be273c8568a0501f6071406089e9230e185499b92931fbd004e3c485e300263b342db859483d300ac7f141b18056224444782fb0d122bc45e493391502339c1e186a903d20bec344888f112200ac0d88af126722a046738bc924f6184c619802b201e490c774811f0d562b3c7a446a983d20bec344888f112200ac0d88af126722a046738a83134e2f245ff86430c2a49ec1e180eb16ca373407d84211866490c08f843b854e0fde5998cbc87872e6c6d58c3283d30bec344888f112200ac57887cb1792490c61941b18d120bec0158891111e06c43c294ed0df21f2c0ce9009265607a20d8c891111e2ffc44782fb00560fdc1e182fb00563a1c32181b119e649ec575806b25aa08cc271843b23620dbc04280fb14aa0b3c6fd834b027608fc8048cbe87ef223c17d802b1122229c45583f70d162a8c37a900906fd0fde447802b07872e6c619942517922e04606914b22bd0bee0158891111e0bec1dc83c3078a0fdc1bf940b103a401c12980fa87ef0bec1e1888f17020bec34483b9111e2e6c1c5889117fe0f145b280ff068600ac55d8c2f1866308c60687df0eae08642fa8ccb1c1e1c2c384841308220fdc502916287ef) (ReplayFast.packedGroup 6 0x3a423f420fa56a1d442418d6d1e160f04324820e89071fe4475873909d6138c33f813b067f0b34753420f80961d4431b92b51886189c1078547247e1514272850700220cfc0ed824d13564b14769420f841e14a43488e94841f3e9c75c85ad041e4b043a741738d223a9c33f92ab02e60c321eac6911d4e19fc15283d488ff0f04547425784ae527ca41447b80960eec8618c34887f141c2ec8544886300244e5428d851a0b4c1474427801640121e4c8250e790f163ef831f15710f0e41183a6877f485470043bd897a142ca0a42f7832a34ba0fdc9411e6907760fd81ff05ed04fe0ee9245027d0e3626c838c877319944e28a04871f3364997438d9006237458687690d121d6a1bfc297052a04aa1abc9d106510cf60e0922a83d307a42a94303a21e1b5217ec0eb1d4e230c11ac3bb25f9083e41b87c883ef03ac9cc41ed983e1a9c33f8c1283d3277c1d341d981d648920ddd0e524f21d242f241b1a40e38ec88941af80ce29ca0cec1c9112905b6804816c831f30dc1c98b9c830b047c45b417f8f2a226a0b6d1f5186d051661f8dcf185104967c688ce81eb1f743ed80ee81e325d419440739f0253645c3402b84563632009c8dd1aea3382005c88f001630cc009888f183201cc4478bc91fb6356c5408ce7024a00ac6d58ff4805703c4325800b002600ac07a41259fb6356c5408ce7150639340788013005622447bd91d1248622ec6d583f3081a103c0928b9517d20efca428370824b004c039802b1502339c45d83f301f6224428289c515063934078811b1ef6199433181490ae20fac88a8467033204940a9895112a624dc12380d5004e3452092ca831aaa3f6c447810520462fba078c01300e622440058e511fb6223c078812515b22e5c0418bc4827306640a9412586a63f6c0098073005603fc092813900fe44ec6aa8a830bd104e607f816d17890496604807f178503d686c80eb0a6d01ce448888f17fe002c44780731865025e152806c80e701cc0f485f5005622440098f7b111e306486380fb012e44b46f840978026223c60c81e91576025c30080730bea11ac015800b11223dec5b280f517ba3a1c9fe8c2320ea1f7c72f8465160220742a487c114d2137a07ac0f5140a35546738a21150622ec3a2817e81eb0d0c07a85f50622450c89d86af024a2a045438ce71cfe3cb43a285c520e5049608283431a3e0bd4091837d0652266c49b83d303ee3e0c1b1841301ad025e03981e90bea0d0c235802b1122004c7bd888f012e2aec60c8bef17ba03d46f9849512024cf46498e1121ae3e342588d1f1d620bd4091899b1aaa450c89d8329164e0df41e9841103ee0d7a091ca2105f9045617a8328812f01cc447809727fa13ca07ac5f523a627a44b1845d140a287c540866f05f9025e28b80130056002c03981e90bea0d0c4488f7b111e41d404b87130fbe2fbc60c88a11576119482d8dd70196243a04bc013005601cc0f485f5068611ac4488f7b111e30645f78c231f1a37cc3c1942d120206748e5407380563f8c009888f0bea3fd40398097183219bc08a864b16c9025e009802b11223dec4478a051aaa2714541918301ea3062039c00b111e30cc00985f508d600ac4488f7b00e637c45028d55199a348409a4073911e2244009800b1fea025c0158c330bea11ac7bd9075157630640dd8bef120235543038b31018201cc62984190bd5045600583b9111e2d94a0f80eb24d232ba039c9c519ce39f445b88bb0cca198c3f387e502f612cc2cc805f00e503c64478b64812f0ee4015889100263dec44b884501e24ff45648647022a025c46589eb1502353407f80071ddd0456009800b01e24ff42fa8c2116da03fc3379131140a355498c89c5150603d620c8a18812f004c01588911ef6025c1f9841911764fe407d409781ea207407883b91592191c471888f18a60dbc0608115012e033c3e5874b017f4f8c3e1409781e20ee4564864727fa17d40098beb16b6025c05f4115823e033c5f740f5802600ac00580f107722b2432393fd0f12238c2fa88911ef6223c9269193258e01b40c784a1088644c461987051ddd03c6009888f1832238c1dc85f50056002c44880131ef6223c61980f101ea287c54086e11a3e460c0e28ece81eb2074447800b18660ee4015889100263dec67389c5012e198c61687a91cce38846118bef1db2216a078cabb108a0dfc465811b15ce2a040038bee812f00ac44880131ef6007e67389c523ed002e005834b01f603c4181400b912200ac0098f7b111e007c99c8a83012e14144b18891111e2ffc0058013005641d444885051ef6223c99c8a871cfe2a044e28a831aaa2aec60c8c0d17de2f248118039020a445c2b74097803e224401580131ef6223c99c8a83134e025c0788949077e43644618138812f007c448888f17fe223ca1288910056004c7bd888f26722a0c2498a89121a2a0460c88971fea35344b18d55134e266c009889100563dec4478097181a2f2490e8acd03fa04141e384b51e45025e1c68ee10c0227141c0838303fa041c0828bc91266024c06b836107ea3034332866302a612dc24489528127102423d401f912200ac4478493012e23640058013005622444478093103a402495a801f0ada107c07888c51ea2117c5fc8b9b067a064425383c50309007e009889100563dec07d8fb10056)))) (q (q (ReplayFast.packedGroup 6 0x23167c485f5016242944b2898b0cc922ce2fa904e91571c2438588f2872f002c95d8397179d22a60058c051baa2ee20adc15b0f85229e1378a4a914351bca4d41c1838206f4339946701291b36366940e912f002c5638bb9186e05440a5811891234bec2c481f7244e4bfc8d7928a911f10944bc48818696428c6f54875801637c460242bd84b60af2437c82f0ccd21866aa8532833b07340ce437f8f620dfc3d7429b9506245c6f74207840e3d1a144c2890535216e1a188a8904324d408443ed9aa6230c75382a707d9203e2fa94e70c3d11060cb84408da746bc36945378a6e457a403cf3100d91f16011802506cd152e06b836481f703ec5dc41198a9e152c08c47939cda1eca3c8c8212a0514160dc91dc815702ac28242c3999a28bc302860d110e17cc06a8939048e0b0c163872c88ef419c017804708ee09c2285c50b0aa11e2e1f482a71d4d1e2648e86e483f307e40e847858f82433c43f478388320dd41b883b5046d1df63b58c64802710bc0094777885e3c220b9c69302e51d6e239927a8e8f4a24007430586960fec74c8f7307b208fc182440b8816368c1a193ba8e7f0ce45034557993601b20adc7c105560a9c0ad80110aae3fdc51546f591be33648be849f03ca1dda354c45f2415191e3f281b6875f0ce41da849e84ff0ebc13f463181821b5a0eac19f03a916063438a14884f1dbca3e440588ae0c1c20243af8016304c2138b7b075e378c60543af875e109e00585811826109c6058399073e18c45e18b5f17ae08c40058c131132391c3a88af31821109e2c0800b1826109c3ac8bd70c63002c6098399073e2f0c01d8b5e8bbb00ec23dc64908f516060058c1307262e5228ec72906b222e2274c33926290ebe0058c1316f643545af827f075e0ea45e18b9511321d443b0876518222d145eb4487a29e0ca220ac065069a0e021d5c065049106060c084148647263c191427f8016430209ec3c101b604f2102c24d044a1d24243828a822f1db469587cb0c624bd493686470c9214743fc90dd07561db469581170a3a43746fa87f10ff61fe4274926d0c92191c97a86310e7e1f2c474818b0322081413f91ab14a91476274876d1a1a34ac28e918484ff128413f84a28a3b045c2748ccf0eda49b4324864725ea18c439f820d1a56200c4098df50a3a17747bd818b07d64dcc2c08eed1a621d6a2eec76d0bba045a2c0cba3180e2db407f866a8a3b1db46958803102649b4324864725ea18c43e583ab888608163408f7b1f3a1b0a08bc76d24da192432392f509d21cfc6958117102608141158207075637d483d43aba0164dca102c76d1a56045c3f88813161a49b432486470c6213a480a94b11bea062c82586a91dd9045e08b84e91a1a3a9a08bc76d24da192402687470c8e4bd431884e91a1a1cfc69582050456160437a87fb11d203b46fa819103160dc404a877d0a3a0eac1e79197022d1df697c92cd09460f3a3a3d2f509d21db46958275097e169c9eb45818eda13a468691851a5508163b6926d0c9201342748d0d0e7e34ac102901514ce006c8c2851d8eda49b432392f509d234ac28e87470e9e141c2c04747906e4f5c3a385408eb722745d08cb517711d26112876f24691cf6416887e8e0b037c09f46fb867215ec04446f98672127c67091bf036645fa36acf69113914ce5108a7515063ad436f88b7117614cc2ba86fa8d8730fc50d8b6c8d53227443b80891ed11a7e4098ab08d33258c1f84651929e13ba325c3bb1da63be431e80f722763012321c1c704663a9213ec231101a429c13e43b187164a3c1d8912e825b176c2f088e728ee4b1c67081b303ca0204096462d801630c2308c337230d17ae1a18d568bd3039c65445b795f623aa2d6c54b0cc516661e08f4e8af346dc752456d867251c22afc49d10de12822aec18b193114de6608f228a53113c6d1450b87a62782282c0a7070514063e1923d1101006600c810c89e713443ae8bd289b32a0c5408a871c9a39fc69d84d889df02a40bc815289cb253c1d344d98dc2073c00341ef8d4e3a0c585418d831a07ba25ec3451d1e34645418a8112c628fc2f7866116462fc225dc3831346048225ac4cd0b8e152c2bc44b1940a35546668a831c22181c26588fc82cb05941f54493950227145418e4d0c0e05e43324245904a091465f448f8ed603ba241c597060e4ffa1eace651fcd0ef62e6805f13e50c062d986e484130c0410443a189761ce21bbc4d119aa41a2181cec311750a264c183a6841f032c069811882e3144c3dd4143876e0dda09dcfc90cfe3a9c15392bd13ca122c7148d7682534ad47ff92b51b4a1d442418f0a824f3f2431b92b50c6622fc0948ea70d2219fc461813b024e2cfa09dc2a71e923d4409d855f11260e82094cfc90c6622fc31b8143083e3a9c348867f07aa0a9c09480df021a0fa4247848b028104a631984db0a020a248ab94a7060604a429f41438c66050c95a820f17722d5444d4127878219fc31b8fc9256a1a4c753869107aa230c19981710c26037c14483bd00221b549b88793297e49ac093862c877b043c43181c10c5a224c1de42898a163b420b8c3330782455c21681710aba138c25d87c726ee224c3c8949f0511050e33f863709260f04025847f18d21a441ea94a70962455c0a184db021912c606f85010c21124e31b900a88ff) (q (ReplayFast.packedGroup 6 0x1f5c22086a706a221bc3db845111a22a1c73f833f1c860b8400886a7081a11444688f4115122434541899b01f60da43838155012610946f08ea7059a1c5219fc4410d4e103422888d1151224345438e7f1506266c07d8707123605547a086ab012610946f0833f2375024e353840d1a9a422448b92750002024c2fe81be9237103472184408f6f21bc38988571e820d4422083690e0e246c07d83690a9a1a9c4658a81138a28fc33387b702920a4c34892ab07dd246e437891a839307340e481b692370da43ec88a1081a11043538d4d11a22a1c73f891a90df0da43cf862d1142110435388cf1502271433185f50cc3224c0b045fb8d9a42221a8c441081a286c206844907a2110435383690fb21f5c3838d4d1362271443785fb0f4e19843328351246117ee22086a71a9a0da43eb87d910de28fc4e287070bf521be4e286a714551986445866107bd17ee3db8663053217ec4374a2b904e20a43cf8667029e052c0db4a29938a26c4873814b165d225e224889714372a046fb4897868a26c44e283d92742026414c85fb105d0d4607d8351112d28564e28a150a9e198a50ac9c513d22b0c1a8882e940f3c645c2876517c127f61b4828b0f9a2a5a4fcc9f91c8527d61b487cf05151b7608f8cc68a7715cc0e486dd074e198c4ef853a93df1a2c6bc401f8bde007a3a0c7390e821e1c53349458e1e1c3466689c51bfe38442d68ac30152193247fcd3119f201ca1cac399072a2b0240ac84f0aea214a21cc887087112c635a84b0864b20541924001868e000237cc7750df11a763b68b4482b73c7c0ad45dd9372177234dc0671289197632e869a8d2f197434e45658cba1a5a00bc65d002d05be32e816e84ff19742b240f381e609fa336c66d04fd19f633e827e8d031a0413f46858d0a09fa338c67104fd058e0b1827e82d305a413f467f8cfe09fa341c68304fd1b1e363827e8cf719ec13f46798cf209fa33bc67704fd19d633a827e8ac3158413f45638ac609fa2adc55b04fd22ae4228110887322244554023804610e21eec34507b912c62fa84b08f8b1ab470f46958f8a1a52000c00111fd1be61da86f8848b116c12244918c922a72038c49100e127963ae90fa8993466c264403d8ef600f2249c5ef09251bee3c686fa8da3239c36840638be6018a4b7c7811c25135e2b984d68b5b17bc2d644b58fa212d21c7c06b071d083e011820e8e2b487c4b7453d8e2a14f2481c023120523ee6a0862c91831a9c82248a58776230203ac78700e900fe3bd803e804f009c47d470180d61c02326c027114911fe324847e887f1dcc21f4025804a19324f0c833145126b66fa8dde8e071db438149ab91be2eb24d1c787271d04be1da812e84eb1db413a498598aa0a2a492c7fd124925fe630908892f33dc40b0496ba99e0da24a4d36b0381250698f8a96927b4da47a044b989724a9249acf811581249e26e8b4c8ce719cc13f40db89ba036c77c492393ea09fa48fc87f10f60cc40f8491d873e2d92070c06d01c24eac99382368c970fd49a4400b8016192a361c00b0d85063e005818e922f002c69a4073801601ca47ec00b1ad923c6005933083db002c0f6414580160512255c00b0955014e00580528483002c120450f8016143a476c00b22d923a60058f0a91cb002c8f348e380163bd2398c00b0e61215e005885691b3002c8b848a180165122418c00b1a351b3600590368cb3002c85b465780164ea232ac00b270114260058e2e8a0b002c9b744d980164d7224cc00b15dd11de0058da088eb002c32a43cf80160f3a220c00b183d10360058bce879b002c47843cb801619621b4c00b186d0c1600583ca8587002c1e6428b801630ea141c00b11d107c600588ec8383002c5f14161801630120aac00b16d504460058c42821b0a2c1e0804e813f002c2828c1f187e11ac47682830d421a9c13f809f103a4a4c287927102d2110c33992170ab61efc24c92651a35027e005846b11da307c61f8bf50a0a0a0c353827f0d661ac43508ac7013e29d45378a7b1c9a266c4d389af121a07045dc850f08920fec1618111029219cc086855b093207c4036817502aa0e9c17784ab07b105564a786eb02aa02a4303411180162ee425583da821b002c5dc8449187e11ac677867319b6156c24c806d01c20584088810d00220e5c23183048587002c61f8bb907f6112460f86a708d62e8469a865683830da420682c30382126422083ea881b3c7c7b282ad08e6058c8d183ee83830b0c24c844103810da61b48499058619cc2ad93fb235e0702161c163114203ca0e0ccef222a336c0e08010813f002c60f86a704fe1a842828c3f158e36ac4bf88bb174203ec2068369013e12646148ab510620b84366801124e205a470181c0850735640058bf523a203ec46b8ac70f3621145418a81150e13645188e4d12fa339c73f827f1b5622dc45d8e430dc21b7c5d087cb081a2dac0e284750b7a15d41b481b9123e0b0c48989ef0e261c94260872123ce11dc9c88fb30c7a14245c3888501ba0a0c76945058016307c61f8bf5108a301499888d723a203ec46c827f11c21414034855b01ca30c2470d241117514160058ac708d6346c20693fb0886233c5dd8a83150e393473f8e1118d61b7c28c85930a0923662f6879b108a13646e888cf0de229bc50e846f1175235e20781cd1cb5) (ReplayFast.packedGroup 6 0x138c753889305a60b3465e845307d23aa40478afe82573ca48448117081a11046a687cb01f60fd475386910cfe1a4c15b86a7112e1f44145876912de1ce402886130c1e0c1488240d9838211046a68161062217144174023805e05dc0498a9700463ca48444023881a110409580231142290a011c02f02ee0da40498a9701b2103422081cf1a9a0564011867f036f17d41b5412b81262a5c017817701b2103422081cf1a9a270473f88a10256484c0ac412b9ff20daa06cc40d088221141e6886b01f643d44e08e7f0c5a18d408b81c0819b083432e402f86d21f6c3ee89f5081a024c54b8601004235343e5802f019a42244188dab14ea266c06c8ac10f0218b45868ee712de1ce4106822502ea138c1b280a5127606fa06cc7710819033645a81f1019900be45a81f106d21f6c3ee89f501262a5c01084410f9600bc066c62d022e44f412f402f881a073c6a6908910620e8c72d8d2d06da1acc3588451019a06da010c09306d204ac0ec81550cb62b0401081cd081a113c1a98601081a0eb422081cf11162a5c6a687b701f6223c01181770f9e1f74696840f037e03bc02f893714e627cc5418a87128e39fc06c8043005d0b1e0e082c1822e18b212fcee7161a1da427d4159880e102412f40238aea15c43ed81770cfe1a9c3718f950cc500860ec81550256103432d8ac1075a11040e7809306d23d040ac90892016034401180210aea15dc4834023858a0b1c1608d1706cd0086220840d1fc20d244458021004505667a0812b1112024c54b83690f961adc4fa828b079a05dc3e987d102b11ade0498a9703b23d04095840d02aa1f2c31687690e7213044458441149627e4302465d9dce18b232dc65b0399139634284e48cb7024c54b87cb0bfb44f43164593911e135e212837106de08f6944820683b308f47a0812b081a024c54b83690f9612ac1a1834d069e42240ec80eb111e05dc4fa87dd0fb6196c0e081f10b264bec26b459389d64f2439a84fb846606ea26bc4411a9a05844788d5b11ae2a0c0df8d5506220f4a268c4c1077338cc3164159a0fa17f407d402382ee222c2208d4d0f960d141a38349004621140ac825f1506393499e402381f60a2c1e69141118e2a0c54092ab1c9a27140118682847b0cfc11e4023a67a181c0118604847b08f41a1908901260584095840d088245740bb88f102c210344458a97088212ac1dc8e011aba28721dccd550c3a164c726907d079a181436288451966135a178c5750aee2c0c70042e18fa61f44077425f80be29143f7423d91e20584095840d08820da46a687cf0fba1f6c46b805f048e06fc4f989390686235c08d8d4d069e00cc06a8dff1aa2333427b84fb143e504a095c4ab0256024c54b83432112363420c83b700563c041d98069047a114c1788206847b0d0c8448093152e04ac1db84190f9600ac1d98f0109c21ce40bb81c913e907361a190888257222c0498a9708821f2c0aa84ab0686422420c812b1e5205dc4fa823d04be0734103425f8f96024c54b84ab068642240958f2902ee27d411e90590cba1f2c0498a9709560d0c844812b1e5205dc4fa823d08320554445844100d6162465d83e7039b052419f816111e2073211ec67d0d0201b41198f850546097c9e441cd877219ba0e4c7690c59060e353853282573d040aa8343211211ac22083690f9604ac0bb9033051618b4449823d02c104ae7a08155067e0d0c2208d4d02c223c44308f5481271f2c389885713fa234407d809311ba3c12049c12b0686024a0acc353081a35344668dd11a0a233c53982e11052072435380ef129e17ec069840902b2060c4de409386d21f5c3ec871310ae024c468812b1142222c07d87cd0882422426881cd001e03048838a83091f347c1b5c6610c590b864668829091d073607d9089084a0da4383836b08a6081c35b818b0292103422081cd00da1a0c35391a7240d07362068ee9045a119c17081cc8d6f062c00b822709cb1a0c03641cd869e0d34560818b041a1c4c30084411a9a08dc035856501e612a4019843713e206fc24781cd15062a1c5188e7f204e00ba268c8d101f61c4c42b8425012604ac450860106de0dc417b8453040e4a24268806d0d0605bc00b80dc840f0fbc88a820689a30d3c1a6837106de10342208d4d059a089c65e80dd05c212a421b8a03091f374468283a688a7022c103871485e305bc341402188a611447b080210d4e1ac42728158804303441d181cf08a611447b08dad0d6e1ac45008021081224a2095c62d01260da42478893088217bc35387d90e0e35340b089fb101e258c4f48959111a361c5098a83140a27dc39284d10cc62b0c46286070f3e1e9c52d81a302f2234c49582f10255123e389809306d227f442b87d90fae1c1c2208d4d0f96224c0b088f10bda258c5108a83148e10344b0918d091e232a2fdc40d211235344668d0514e620a40e480ef0bf64f2a539cdd10ed62332535ca1b259220cc59a48d191a229463168a4b912623c2468c369012623443164a4791ba28ae463868319b1192e22a83d1081a192c6514a1b91ba194a468c7071f6221be2f686608f6f0f4425545fd881a0d14844888b0882353446390a70d061a9c6fb8a151501024e38989fd10ae3d046d2871310ae3d04049867e86a3422448b8e04867f224c3164093881a1c4c42b83690fb2))) (q (q (ReplayFast.packedGroup 6 0x38ca197c9f50042239c08f83691a9a1f2c40e862d0ed21b2c43e887b03320cdc2f0876b00da05d407a40a9815203347a0836913ea047c2f7809507a235343e5840d11420e54197862d0f3e38cc260838d01ea47e42078a751a5a39340be860a871b20a43b589190d764b4a197c8a1081a1f742f78d4d0f96485c466862d081e2a0c5408e3301ea39344d389c5055213044a6860b0156046455640a981520daa0a5c78111ce0ce40ef8d27230d02a64fa811f019a0da401086b5015218b435a8f410bde1f2c89e9089068637cc0aa814b0cc61e8c918844319f222820a5cf410fb61f742f787cb1426393483189630e1e083c1d040a9819a3d0408f85ef06d21f2c316879d0f3e44f433190892876284a04ac38d02ee215c0a58095095603ec066802106d21f2c1dc862d0ed21b2c197870d0e1e1e743d2876908aa02a463243a19e820e8430540a99e8235343e58a83150239344d883df07b205ec39c80f509820f1c054860a865f06646a6888d12c62634541832f08aa0f7c1ec817b0efa03d21dcc0cd1e820eb62f6836a87470e440aa438d812a00840a588e7095603ec0668f4106d21f2c1c68a97048228ac22a85ef12c62a0c446898d0fb21f5c6a6832f07be0f640bd814f0efa03ba197c96315060cba1c6c02114c60252197c7a118c9052e04a8021071a27f204ac4ab01f603347a083691a9a103422280952112245c1fa814b13fa0a2c38987d30fa205b48a08cbf1506266c8319053153622b20a5c095122e422407d840d088a052c42b81770e2642644de82f182ee10344cf899b0815052e0108679029618b2162cd47152d052e1788259019a3d042f780fb081a025484483f5122e111425583691a9a0cbc7c7948712c62a3454089971366395c1ec82c505721f5c0a5432f81f6103404a908907ea1114255836904821e940e383d9041a41944d942f1819a3d042f780fb081a025484483f5088a12ac1b481cd0c5a071c1068e57132e26bc8689486839b2b047a085ef01f610341fa8a9704821e6204ac021012a215c6a289fc82970f6c1ec814f02961e8414b80ef11a61ae418340958f96025432e80fb081a111425580cd1e82008436d83690f960a2c3e987d122822a0c54489a720c624342fe80fb081a11142558d4d15820e5418f92a70399025607d840d088a12ac0668f4100421b6c1b48d4d04622b041ca809505161f4c3e8831f02da450465f8a831512090c4d39063121a07366e28a6d224611f41fc80ef12ba0f1c07c94ac812b18b42068231072a08cc07d8445019a3d0401086db06d2353432181770fba1f6c1fd80950382493403681750372257444981610bda0bc407f94ad1a5902561b480cd1e8203ec255823104660084321832f081a05dc1fd87db0fba0e54560822b1a9a073406e8661088a17b417880f7020e02540a48eb7136626c472689a71aaa418c4de92a7223e23ca197c1770f9638cc2068395158211146a684a909c2224c036816102ea17b407a82f1020a041c1e3876b048632fa178cdeb1102269c3ce8a8318c9073628b87cb1c66130401082310c8605dc2068395158208cc07d80cd1e820da46a681550086073425484e1112601b40b081750bda03fc03180f511021c3c1e341cd8c860554719840d072a03ec22284ab09da4e1c01180c1097603fc33040cd80420cbc0e680cd0c5a1da48c9927a819b008419782f1039a1a240bb840d2112245c06643a1898238ca066c3430f96033465541cd839a0082178c32f00420bc41c6c9f514c605da178c7cb065e0ee4307832f00420bc43e5838d0c5a13ac27188e70ed21b2c0ef868b24f6184c4b7922d066e289c02884a7027e0b0a1c6c021065e19d4275868902ee4b1c84492ad01f642645408b0b06cf1ad41b5432f865e0082178c02105e20cbe344885685e300844f781cd93ea1a240bb40938cc63e54370402386e20dd411883ce8043024c010836900463d043168a9705e20a2c525889308821f2c0b083670bda0cbc2608a1d20e207321b3c1610bda384419789f685e3024c316802306d2008444988451e8211040b088f10bda0bc419789f7143a38440928f8d0dbe427c46582f5090614643ce89fa865f33244ac879d119504f60f0813c85db115407d410d86720434043412588820584478812485131dbc41a824f065e1d3c43f84b90e71057e3c0815f02c61ce42c4896e82bf1e0433986850d060e842b394d100da169c19a90168257231c34192aa8047024c54b87cb004604ac0bb89f502be18b412fc0fb02ee1104586825f0112422484c8a811126359c0b0425f8ed22c3407d844111260584805922d23263db4647838b1cd205520afc12b02ee27d40118093152e008422087cb0c5a224c071c76902b22c34956811706d235340b082251d8e0ce44b78e9721123aa40af80e305360fac04a89a70886118407b846d02cd089608b8b0d0ed205649568ee7044a118422f917f229a059c2d48ea9091a21ea112c7691dce3c940ac925907d6057c91641d9852644aa0e7c2ed0511056627187388257008c0498a97025621ac46e867f051605b40ac862c839b39040e0415988821a9c08b8aaf038104ae07d802301262a5c7538f2921121f2c316838d005e197c560402f8ede3c72011c62d00460554017817701262a5c1b487cb022e04ac43583cd038e2c343b492ab0e72) (ReplayFast.packedGroup 6 0x8140f3838b297e0a1486e924a850b245c1c5908907220554018828b01b605dc10287cb050a18e40ca842c850b35840b0828508aa326c07d4285a2be19ea102c19906861f2c22186a901f64264200922325e6040c54086ff14ea4504682845713360da412a83a70c5a43744a98983112605d455e816106ca1ad482440db901a1a3c3fc803101b6110c48b908907220554406816d08660a2c3e5807308824f5c4668a851d1a08140e085cb10a20c3c45f8598840b42241c8815500e6245c02587870c5a081401e40db922e42241c88155101a0784219838b01b5043e08782818c7a33aa0c4c1db10c6043c16e8189038501d619982dd28e100c62d0871300e6245c1c580310db601d414590890722055414081c10f0e38e449e82850ff2063c19f816111e216ac58d42858f0e012c4d186db0f9605dc14188b714de33241428817081e161c2c59164850b43740f08285119e2c2c22180fb083a1282142c6db11e218f4142428180ea42241c885a1051600c43e58917050243743fc817706021a843538561031619ca180c5cb02ea163c2358e5f104a22dc5378a79199239fc7958300850300c42d08075051642241c889170716063c0b6828102ee18b4789803100ea1b6c52542818516172c0aa87cb101a10cc0f08281119a2a147468851061e22fc25345a982c21abc1804281901a10cc22180db917e128203ac5a11eb612e403a81750b423d6c1cf83930062163c3e5891708d6036c3fc8ba3116e29bc53c8cc91cfe47bc7958b9b0b66224c97686e081b700c4698891700ea01cc23f893d0f0e012c0f085a11eb60e4c1c5818f1736141c44987491726443423680f701b6150203ac5a11eb60e4c6988073122e2e6c3b78e471292012c4d180750b7201b2033c06724f500c61c5891700e600c41c98b971a62079c2d08f5b0502063c86e84b90c9e0a160ca8ed2850300c41c98917172e298c2d08f5b0f36492c6988073122e268c25c4031888200c42d090dd02da20340bb891721120e440aa81e70f9601cc1c5828100d60ccc2bb901e8503437440685a1249509ee35a8f128063110448b9089072205540f385a1011a1f2c039838b00d2019c2e28a63102e05dc19f81610062471c322893d0c5a20dc2d4837d12461ad48b1801f140900c60258285050209ec31688370e9e49ec01845c5a1120e440aa8073122e171446f85fd886616622e2c7cb02ee0e2c48b806921120e440aa81e70aee0cfc2d4c16100ce14c449145a18f9601cc48b838b06721e044018813100a16842d4908908820e4436881548b5301cc48b8339071634c41c986d1172d168603989170672168469883931746406448b81e10716169e5c98d611a3e359c2218b8b255a12722d0c38b211205dc1c8815503c215dc19f85748aef110c22a849d255a03ea2bac6db11e23e722b8c0110f0245fc144891f161a17922aece071291155e7238f5a80333c3c00c44fb8ac21f02184ca910f1a0ce41848133106600fa276c78d0672023c2ec8ab70265138e0ed917e8977237419c919d1012344466c859888db3d6c23684b99c8e2522236c93d1eb622643a9894108da3232254ce45128111b62de80731a62012c48b838b0e9212a4246846c89530e4c30b80f725da415c6aa8a210dbd123602584dd027a01d2236c04b0e921e1c36d8fa7134612fc09e8d9d00d9114e02587491346130436d9057168603dc27a85411f4e114c2dc806d097e04f2229c6db10910d5e2fa8f5705ea371c2d0908d06ad0ea61a983a912690e8e1d19088888b2c3c08b840911f62e6a207c369051605dc4788f1288131e1c71c44078d520faa1fcd1270cf10ee62f78d4d138a285456180fb02920fba1d0c06b00ce1a5a1c6c6fd10f90cbe0ef917e812b239c39f402d8d521282012c02d0042025401280a914c605dc4fa87cb0cee19ec956806d066e07244738f4b110a1aa443342e18afa43fa12dc011020305a41f540f985861282066d08911ce01cc1c88781067205547a586a919f102a601280210cf2215a016c095004200b442b919f13f900b60168917004a0da40668f4100421c4c054867902ed02a68448343081a35343ee87db1062267c294801d1336418c54d80d3115900b601280210f9619e442b817713ea19dc33d806d04661972012c095019a3d0401086db06d235343e585ef005a05dc054840d065e27f414588a122822a0c726802521123a94346823327920304812860a804b4504544890d0bde2a041548a83134e266c3e887d306861b3490e8acd13d23f0481d820f05c206e41b183c712ba009412d810101f22992197c095005a05dc8cf802085970b2c1958cbc81530254016817700421f2c20f88df118d00b61b480cd012a0f447a085ef023e27d43ee83a11a9a03d44a681c9015200843e5862d0d9606641978ccd138a0aa40168155071a058435a86650cc6054c3d18992871b1b2c45a86c9080d00b67a08d4d071a00b40e0432f80420e8405483691a9a27d40668f41023e03d40e487cb065e18b43658199140a2a041dc81c107f21982203c46110e617842ae869687f317bc35a88d322860f6e22d8306877302a401089f5012a047c0e487cb0c5a0e3647385e3110a0cdc365838d08c24ab42ab43a18c5a05d44fa80210152239c08f80950f961da436581df0742184403643a193ea047c3e5838d8b12)) (q (ReplayFast.packedGroup 6 0x213c220830f05c6237c652947100c20da2022c917006211ac039825900322504844805502c2031c47483430516353408d87cb07160c1c1d38933131e01d402281b70bda17dc2fc843704261ca45168a37145e33244d08a4f10aa0c9415f8059015a0d920dbc95712c6325c7468a830e52215410d8324808b046c12c8307122201141948975074e058447481c11a9a11ac44382410d9e49fc63487ff020a05d42d981b70c6e1bd4472844313b60e220dbc161088223c473586e480eb245c018805503820a2c03985cb00ea1102063c8e906860a2c6a687cb02ee064c6648c6f1a9e3ac467e91ef060e0ca41d3898f12ea031c1ac8213043622e4124832514ea3b140db89630bee17e402941b7910e1b3c08283891192187a063c28b19fa0c1c4c783a702ee23a40e08d4d0f96031c46a872f0822104c51783250372293c2e38854818f05dc47481c10f96133c26281b7060e35340778413117229d4518899b0e520d943858d4d060e014c06380ee836f0adc26f419394de22da09ec34302671ad42fa879b02ee0a2c45b8e5f209e1194537881d104a208c384854919922b5c758856b03d1036e0bb81c10516110447885cb14e22ce205bc0b7086d015603980310032245c1c5805502660b2406d862c826701d4408405580620a2c844801912821f2c039891700aa064c099818f02da09040e581b7075a04f20e5c34313d225644ab8f7f149e2a04516852d109e38346328729107a1ec459182e70426166a099c193122e01cc00c894100620154145908918d211fc49e86850882145c1a18d4d0f9617bc353862d1126058409984951b6e12c44e2856f13d1064e48b8073003225040188055051622ac449819300e60064455889311e2058422090890686250448b8133199a27a4120871718d211fc708893c832705842f685f5027b19fc7a04133940a2a047068d1f06d20df4634902308fe3d0202ac4410096145c8448343051635343e5838b02ee2044316877b11260584478813d20b63d0432481891502232c6b38d1f103a03ec22181cb00aa0a44199881b0b0e04ca0c4d05b145e339c4f48e1911722ad479685f700be0d644e584d50e5904f647881610882145c5388887140a2a0467e8f2b1a3e473c194837d13a23fcc31241338b16151a087ca2f19ce147206dc8930096079c32791c7277237d4a5f84de80eb237c03a8ea480630e4c00c802d92fe226200cc073005a0e4c00c87f117363d6c48b8d3121ba00c41c580db09721dbc025864f0c4e1d249eb801104ea491409e40db80e6245c69881e10716019c05ac04b1da633ac3a480b90a06249a033c4b91eb5006600c8073005a0e4c69880310f96245c1c5908717360ce440188131746078403380b5093a23fc0c483f31716115437f88930ab102d60f0803f0f02036c57f88930a1a44e405a40db837a02d60ca814080cf00b469880730062245c1c98019210e2e6c01f838b00ce0ce44498475010337d498a4067902607844018ba3100a0ce43e586ef172e019c31985a680cf204c07481e10282065c571855f0e6e06f40408086803301cc00c893d00ce11144a44067803224f401683930266204c03388031746204c3e592630d01019e0338b96803300b41c980731a6200c43e589170716180405a87f10ff643743fc8f5b03c22e8c723894900961e1c00c8b93203e110c1be845513d62e2c956827304b502d6016839315321f2c0c780db016a043c7ad888911160dec1a6834f228209945418d551c8e2e6c52d88930c422e4a06dc073032625243c380da832700b41c9838b122e34c422184551716155c0c4c81303c210742af41338aae00b206dc02d072601cc22a8b8b1a6200c448b838b0266062406d413380960ce4409803f0266078420e8272831300b448b80731a62268c025839306fa063c7ad910d172e193c1258a63102d043e039802d0726063c6988031122e0e2c05a8f5b22822a0c72689a71aaa391c4a4804b0f0e043c4438b9b0c4e1d24008883f03b6062407b92450712140c11f8f6e8313224c5c9878723023be45cb85590182114c304410f8726258c2f680dba03225e200cc63d00960a040878147002200640c98272816b1f2c401901f174500b6018871300e6245c1c5908906860e440aa802d0672200c40988050fe205dc0f08577031e05d40aa8d4d0f96096406d86a901f64264200922325e6040c54086ff14ea069c14a8299052e2334682899b060e0e9c3d5893312ce258c10f86eb016a152a06dc1e106721f2c24e84a519f20fcc20e88590dfe03ec35088f1020606241498011223218b2016d089072205541a180310f9601cc48b838b0516036c0bb820508820a0c01681db03c2004486e832d060229bc6648284860305dc45c865507e61aa424f402d81b608141418177211200c43e5891707160c045408ce7213222e407d83f300590c0606d8205050611040bb828b21120d0c018891707160a1679589ad0f96110c3549141119e233468280fb06d21a9c4128255074e100491192f3020643744a9898314ea2af40ba899b20920d92102c0db02ee0a2c844839102aa00c43e58073122e0e2c0f3820500220cb41808a811bea12742219141050a43741b4430199ce426445c80fb07e6117c24e4285919e18b444981610d6a19ea102cdf5122e01cc01890890722055414580db02ee) (ReplayFast.packedGroup 6 0x2962a48ff7014a054c08486690c32199a173c33308360a9ca6b42bd83ce0a143548923083652fa142c5610d36248a140d2810fce1f9403e83a7132a06e419084130606214a018c917005a42240bb844100e60114235803106d507be2e88f1f0f8215842b1855b0d5200449568164839720941e140e9a3de3cac1e188ca810f021c3718d1d143e2874412882319ce332455488b71e56191a043ceab1e59019e8f78f2b1196208c2d94031851607046a6811b04b21ab40188e41143e28746738cc9108e37ba018c6ad00ce172c01886e5143e28746738cc9239a4c5c55491ef00fa0e9c4ca81b9064a1f9451140679c82396479640318d5a00c450e8e40806333248e6931723de16ca016c02d1292155c033802d072603a45c581ef191a00c41f980730032011448b838b0672072c354886322fe00442b8824f2232298404341cb80e632343ba8917067200c41f98019008a0e2c419887f0baa072c24e81e100da226401782bc839700640398917067232343ba883310fe16f41c9806703962e4c5cb844324bd09d641b84fa80cf0e2c48b8073008a00c41f984e9005a019a06fc0df0f8100b61c98073191a006402289170716050413a8b97016a00b213ac91700e6011400c8c8d02823d6c13a893d022e12a213ac393008a01cc646889317264bb448b801902823d6c3bd81ef17462a6408d846b071617b472289010a6625047088d5508a503a6039839303de2e8c64680450236245c235845501d224f414082851292012c3bd8893172617b413a8b9708da2eec48088f51c2109d61408274816b079c32780b4850b155c140cc8d122e11ac022811b072601cc0f78ba301d224f401883f307160ce498a8019028225244498b9708aa2e4c26c88991776240428d8e10828300fc04684ec81d301cc1e881ef191a00c41f98019008a245c1c5828101d22504173855c81d30ce498a8b0d022e38cc4b781e101d212749b28571037a183c0a042819eb60e4c6468e471292045c01641ef922e01cc022801900620fcc1c9838b050207bc5cf4281850a0a0444c4285908a0e4c48b8019050a24f2171c8df28e20ccc75242058f8211cc06fc55b00d901c68e381bd0d0e01b42488071297d00c644c8205103a00c403983930032011448b838b0ea20af40ac8e9701be2e6c08b802f129249ec39c873b0ebe13ac5cf806d067221fc0f08f990e9e09dc3078146857b1d441c98019008a01cc48b894112fe1d6419c887f12922e6c2ec803e840b00c41c9804500e6245c1c5820503ce1a2415e8ba2840b0e4c1718ba3040a339c45d42e78096192421f803e840b0e4c540820511950b8e44c803105031d4448b8da50d260a0216dc1692526056a15ed27b066649ec6cf92171716110c20d849c84e70c243a540318726006448b893d00623d6c1398ba3050b391c4a4828511320114039804b0726006448b838b0ea22e6c4bf828111261d245c99071091a03dc4f58684850b20748438b9b11261f0c5c9889912fe212c3748741172e15642608b030dbd0a067ad8393008a01cc48b875f12fe25244d1821484e70e4c1398b97006209d6022891703ce01cc1c98f5b0716391c4a4864f11322e6c05a897e84e701cc1c980311eb624f4022891707161b6c72288bb128229d47268d551c8e22644a487511736224c5c9855908a63842018c07307260064022891707160ce40189315172e07bc1398ba283df0ce498a8b9711ba129c0e28485145607bc5c540318726245c0188ba319b2379448b88dd00e60e4c19c8019008a12ec69485831292381c4a08e33173500c61c98031172e01cc48b8339003209ce45d8a6f14f2332473f88990ea20204102c55903970e4c80c40819196292436f4031872601cc00c891711fe239c22191a1174622ec5378cc9113223343a88796803302040398917008a00c400c894107160ce4030855c8103072c48b8073008a00c403a8177003242244a087cb0102081449e4081922e01cc022803100ea0204220817707160ce43e582730fea3cdc0f085771f3a1a9c3404273922e01cc022803100ea02040e581770716006419c8061211225043e5818f04820cfc10f424b88b611742f3421f888207041a18d4d07160584478862d05361dd44b18a3113ae17dc2fc872d041a0d6410982910dfe10dc020845b08ba39dc1d34205916e29d45188e4d0c0a1834443835d0e59020648b8073008a00c41c583390101072e1c58073008a00c448b83390102072a0f4c8b302c1072e19f838b122e01cc02280190062422419c8061088207044a084cf00ea05dc6a6816111e2072c5108a1f143a35546738cc9262e38647968d1f05ea06e41be83a709f2188a0e5c8f10882438c48b8045006201cc03a838b02ee11040e587cb0abe110c2ba41cb91e205841c5891700e6011400c80310672018422081c100ea05dc3e583f311721bfc53a8a7906fa355473f80c7a036188a03ac3391a2223742fe406180961e3490482db0521011669883a2806300c419f804480ab041c0828052808b245c018846b00e6096400c8941211201540b080c711d207041a1828b1a9a1f2c03081b7008a117435f8eb1020e2a0c5428a311336269c6aa8e8d07120194124897312e201d44c7885506420af415f872906ca42cc36741b78b82208c7168cfc80c31f2c41291ef15022a1451f8e8d1bd2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4422802d2112011408d846b044203ec14380cd0882058435a85f51a9a048c6aa86af0a6a2a045438ce7138a23045388e7f1e5a1d1458c87e920e50336018802d003201140398917071613a467c80cd07c21aa493b8240850f00b411080fb122e01cc0229089068600c402c81610bea0ce408d846b0716258c3168775024633e436886a882472a0c0b086b508823cac0914221805a01640b0908903b71ad467241898ac61f0209ec46110c50166449805880e323749b28469166a4ba201ec1410c5900c6016803d02ee00c428b9089068635340228073122e0e2c09e802502da076c4a0862d0482224c0b082211e8201c42208def03122a02038c64908fe224c3bd804b03ce01c48c04221805a00f40ed813d048200940bb908906860eb482741db805a04f40c7803d02ee0a2c02280730062245c1c581db1e2504f609e802d007a05dc145803121123534022807304b2245c1c58221128218b43ef8893116e05844788a6f0d6a1af435f81e70c9e46046648ed301ee47bc06083a7065225d414386751e810a1e4a788b714ea269c4cd8e4d14de0d0c2f6904f0c161b3c93f871f124249241b2817b02ad088609e8031005a011403989170716076e3168893016a23c209ec02d067e00c4022813d00e60e2c48b802d007a05dc14581db0fbe2a5c05a862c83b704f40168161007a05dc0189089068600640228073122e0e2c45b8e5f14de2074664862d161602d407d8941026607ba09ec02d02c200f40bb828b008a01cc01890890686006448b813d0812250431687df116e04cc72f8a6f103a33240f78b0b01f504f6016844102c200f40bb828b2112011408d891708d624f42f689010c0e4cf41ad8e5b1176357c03341279126044201ec303008a01cc018804b122e0e2c01e8ea70666049c16682870ef62eaa093c91700e6011400c803105c600f4753847f0606250409e802d07160e3c106822103b6049c1209283241a18b2093c02d122e01cc02282e3088200f433f86a70606250414590890686049c0b085f523a6258c1808fb10886284c07d8e4f07d9049e1458893024e22ac0128e091ecd0886220867f0d4e3a9c199864919b2012ca5f857719d6051c0de88cf0c26471c5418e95024e28c43a8802504821ca201ec93d0606250448b813d005a01cc022803105c60e2c184833f122e01cc09e868500da0ccc1818cd9008a006401882e3005a0a2c1c5816111e217b41808221007a18b2196d277057900f6025877b0c4e09d4a538011007a218a184c4410aca07840ca862d1df2224c07b8161096244ea181c917027a00b4039804500620b8c22085170516422408d846b07161c4c4d187871c7201b449e817503c21a140ca86a71da63be431e80f702c244ec2d58d5500ce5102180c02d21120d0c0c782411f5e3832143d49f050d04f648b802d00e6011401882e30d221a0c2c285890c5a00b422086a7127a0114039804b00321dec44990710a8205844a084f509622d0a018c02d008a01cc48b8031027a1104171d1a105c504f6018802d027a3d0414581c10b96016400c804500e6245c753867f005e1a9c4a087311d220da409381611c02288450e8d55199214d209ec02d0516016401881c1003201cc08186850d0601b409e818f02da14e40178a96827b245c039802d0382422408186850d0601b43008343003209d415e80fb08aa0c04149813d005e2394181413d805a245c00c81c102061a0c342806d04ea0af407d813d18c90c0e5418a811c9a26c4306835b07b10c0601681c10c02172c8448343003201cc48b838f25060834117881d12821cc44728c651d5a2a0c5408a311c9a1c6c817860c857b0a9c7a486a90ce22ed209ec02d0382040c341868500da1b6c40e8f511385040e35385ef1c82288450f8a1d1c9a271466486050cc6383446580e9099a130c2ce8f8a80b300b43164031805a422400c8073122e00c402c881d02da18b404d894102ee0a2c3ef809b0f860a4c4498161027a07bc07d84550205026e3b787c10e7215f4017927a80f347bc465809b11990166018802d02ee070414590891a9a01cc12c891708d60c042e085c700f2250439887df116e407c53a8a7708b611745188e8d00fa0c1c42789950642016415b852f24f6239203cc02d051605dc844804500e6245c1c582bd1e2601e41b442bd805a0a2c18182bc80f31c4c03c4303805a0d9a15ec5c70b8200b48448177269603ec022891703ce1b6c039838b057a063c0128e7d1e26407c53a8a7706fa116c22e8d551d1a14b413786c113ce0c0c9fa830f0cee15da181c51f1a2618842a888870f5d0c06016908902ee011448b803103ce0704145801900e60e2c03b88e90eaa18b403c818f004a39f4789901f14ee3a34428830f0aee029433b40798c5a05dc9a580fb068635343cd82bd014a232c4768e5f15062a0420884130fca2714123805f12a601e2173c24d292101e64f3862d014a224c0b085f50cc619944b184b70aa61c4403c8281800a054a052c6b50cc101de9a580fb03ce353408d825908d64a0401287df152e0af41738077014a2a045428ce71d1a428445d40a5a3de232c35d86b9050101de9408025269603ec3f387e50686353423584430d52233490b8a8315022a1420989a7138a3a340dc824710a624fc4a988a305ca01dc1c49277055a02943e088370c59) (q (ReplayFast.packedGroup 6 0x22840e380a71e82238c0538f4102c219e48af8a831c9a38420e3c1c7177a391c5e641c7a0ee008c2dd87f91c8e226444e8751140e0e948088b8e830f0ef442941738bde3e6a06fcc6901bd059615681648217229c4154023804640041b44023804605cc19f81c70529008e011810b02e6207c05382c1081a00940e080fb1e82058474785ed150a2a947468187253e2b020c3c1610c5a1dbc40f840d01f63a3c54189a7014e3d0425581871b22312489e81550b1609f2160c17311321d7c53e4173a0ee0a2a085c023014e23a408585bb081a009407d8f4111c62a5c2248bd3145a33248a0410b82160a2a011c023067e008c0e38173052b391c6458bbc82e705cc6b941c79126366a0b9c0a7021605cc7c9410b97c2381c6134023814e008c085802506d205841458f41038217b455281878bda207c844840d1a9a006445088cd06862a0c5408a85151221e4726899b134e35541548e8d121a447c8ac844d159a23cc02a91211e1a2142085c08b0047042c7c980a7084a071c20681c102c20a2c0b682950ea21d8c96c862d1582229489e8023101a061c82542958c5a07047a085ed06d22a940128d4d1f2619e47ab86b51d5e2a0c664849328562b046aa84b5112a229407ec0fd02a9071e0858f93014e05ce44c84250ea2281c6cd92d9114a08c489e8747209505be75283f904663c42085c0a711d2226447488e50cb10366a3f92892095029e0b780a7058205bc34484410216422420680a701b21fe46cc83cd02e603ec1a283f5089219fc6fb8a8113620f6414987c70f8649dc42f81590e7213ac13f41738d12029c06c81731b3103660b7862d112605bc206840901f61124085908907ea0d141b48689088205844788d1f15062a045438d55136239fc32b83d9052a0a6406c867e82e70f340b981c6881305bc34480a710d60f340b9862c838f05bc3164173814e1da44018159038e2c3408b810b25563a9c0b9802f05a60b3444992590e2a3aa43558afe87db144c49843e18e1205c21e1c5af04fd0e8e549817085f705841a189fa814f0bec344810b0c0205bc22083a30c2e19fc00c80a68747042c0b79089081a0bec07d83f508920d143448441152e353430088f102c23df47fc8a831502266c4d886570cfe474c51481510e12216a12dc56304b50e4e467838988861e2a17dc3890d1205bc54b810b211210340b088f105f6354c33f83cd0bea49d423b8f511d4d0e46478837a861b35645e040d782c60faa053c6a7081a03ec224908907ea328c1868df915062a04544852b134e28a448680a701ae111c410438f982e1d645ec438982de0cfa1bdc8a1119d0bee33f8689021605bc206908902c2090447882fa86cf35645e2430d881a0d446bd899685471dd4126874e82df042c045c0191139005e151830d0e2a005a00dc01b209605bc0458f2f0e290d96671915f17f50d6e4498ffc8217042c1ad889c82171a241b38365079a042a1b3c36502160d9c753869311860bf4316882d25060b3428443678d121104206815500fe0daa1b2c689081a113c7948241088219fc75392070d4e2a044e2833f02c201fc2fa91d302aa199425580eb02921c021aec79511310d6e1cb80eb035a3a9c21a823486230e64188422991e20e641144359881a0c465e38e07177906b61ca9437081906a60d681a8861300bc75340d78156035a180c0fb095648ca0e6c62d1d4a202c34688db039a1da46b241cda33e18b433c86891d4a202c46d83011e8217bc255879b048225644cb896314822a5c07d80251a9a0d4c184801920a6073440e917f03320dfa0e6c80b11b621f4928833503990c263a887750607332c56043019a86422216cc4ab12c50a6e217921884bf0a2c9e88b1a84b7136c25f402d805a226a10fc67f0d4e4f6a0c7c41906ea0dc41da8510827b00941b481c1152e3d044728a3509e5048e7b282ad083a41ea08ac4770f85043e2ad87c6819b056c6334073867201663ba858510fd011620c8275007b1744354825a806320740b681ef0c5900660168073122e00c400c8045007a00b401880cd00b2038e416862c80b3033440e802d00b2048c4788073122e00c419c908900320114012862d0eea45fc4658a8119ce038c46e8177269622e407d83f30279038e19c88850b0a49e2066c02d019a016409180310032011408d8073122e0b640c7862d004a11040b0833921120d0c2358775143621fc0bb85bd20b63d040878a9701c6097a087c161068611046a6829b12c617e447881c11aaa0c44518821f099e0c0431184f90a361ca4087821315020f4c795811486030df40838d1f0dfe2a1c20884131cfe1e2216cc031005a006403982d9122d03360168031003201140398917007a00c403983010f020334180c031005a006403989171282090423b82d98c5a0a1e69987c0819b221c01681230882033402c816100e6245c01883390032011408d846b0e721cec85e84c1045e49e403688dd0d0205dc49e822192023842091c0cd00b200b40b0803121120d0c00c804500e6245c1c58abf09d20fcc8d08177124619ec33a82d9059e24f42f681231c22361c7268a75117a00943e38c830afa11dc44f8a968247130444f88e4819b01cc48b8031005a0064022838b019a05dc46e8273024646842744123805a18b4016891700e6006401880cd14d605da066c059122e) (ReplayFast.packedGroup 6 0x540b783cd00f603540cacf570cc1002e0b78a9705160054412800b14a20654541816f0c5a42240538f410516224c0cec9a702c217b471882d8832b00540b78a5102de0dea06bcf5101be10a406b400b80f605bc14580150c5a2094411881d152e029c7a08441081a0f3406a85ef0d4e06745418a81150e39346aa89c51cfe324c331891b038215240aa87c10f9231a43ff81950322002c9f193c9112605840d681f4833b481c06a41718ff2330c0cb87c30f820b3c193416f80f600541e68111068223e448b8e6e825733d455540d58d0a1a0c8538f3480f701ec316889302562a1c73f8a851d1a2a0c6aa899b1c9a2a040b78713002a01ec1b4816d004a029c7a0828b088210346a6816111e217b4886918f231a18740b8819d0bda28fc6a6807f020a0aa452d87af11121c3421b83d30c9a0f1c51d81bf0c1224cc3b38b1701a906765438e7f150a3a342e58aa510a2067437241719a9a2bb43c8884d0d5e15a200dce3f003505be00a807b06d205b401280a71e820a2c2208241152e14e40958a831502355451f87af0f62224c7a084411a9a058447885ed221a18744f480b103fe296a095c07b02da09f203dc111189a2f347238899113a2ef43a88761122e0ec44db8b7280af1094463401b82561a144064015802a006c03d862d0fe620b402b87c280f7006c00a81cd06d1015e46d88410ef1008e3ba85008037022c6a28015802a067c316401580f600544498171276a008c00d805702dd05c6011801b00f605bc28a87510f0e50e20b7c07b14aa005400d8713112605bc12c8171003243ac80388cd15062a044cd89b117362f245d98cbf1b6a0fd458341718046006c4db887680f709c40cf81d300f605c2138c02300361e1c1388afb0e7509c645f8f9283a730bc0cfc893002905be0b78bcd02e33f945b9416f985e01ee5c087611915015e3c385b6802b006c011801500320e5c4db81ac802b006c38980230db6029c44e840d05163d040b088a100ae03ec255807b06d219e48af801515062a044cd89b1023a42241fa865f1d260ae41ec411d8a2a1db4316407b8bda35348a0807b15062a045449089134e418c154890d1bd63734083810502aa0f1c4db895b188a2b0202bc11d00ae18b208ec3d11142029c7a0828b081a353400d80230db622d4012836902da45045418a811512269c6aa89c5147e243403d90890cf21ad42d68f5502aa26dc560831f224611e423e841705761ec43d988890a9a00540cf811c80f74504544890d0bda2a041548a83134e266c1a1844d159a48747708879207604141e3851312b625dc16081d31c56092202bc01b0ff205bc011876d20e223ac27392ab0b6e299c1fb401b8036015c316401b803601ec4498bc880f70e6403d409190d21b3a03dc35b0035015e449801b8036008c03d811102e20e2c20680a700320e5c1ca82950c9e012c634862d0ef602443e187c7087a150c93b8056812302441478291045a09a20b8c111051601ec15b8161014e3d042f68a970046145c36d840d01f63a3c544890d150a3a3454189a712fa11246a684ab197e258c6e28d9103fa1c2408286cf1226257402382c102e21d5c18f8e150e3a09c2160c3170896448ca5642b78222058454b828b00f6006c011881d1046209431682b715060b0436690890716269c0538f410bda03ec20684ab072e0e5414a896300961dec941870b0e12024402a828f047e4922160c161014e3d042f68a9703eb269c25589631b8a1c2c0fa42b7881a03ec224915f0cf10a561cb9499072907d63848054824f07f412440fd9e8205842f680fc80f704440b081f5056e0b045418cc92112029c7a08a97081a008c36d86790d9a01eca8388890e2e228414a407b9e8205842f68a811b261b3435a8a83134e0a2c093807b05b317b42068d4d11422b348c888f724ea04141f041279506269c0b0840d089a145c6a6840d05162a147468a89121a0b640b08a83134e2a047a085ed024d0b6622883172246213c3f18186824f364c20683a700fa049c4bb821904924872160cf570cf1061e40a8186856f006c27f88bf02dd07d600d881d1ea23a920e3c8a122bd049e6a68a2f1332364c43486cf0e56014a00dc0a70036071c15b840d051605b454b824101f6049c84484bd0cf1049e05380230036071c15b840d01f6090454b816d1e820a2c1b480250a2e1b6c1a9812708923a3c14f8f5315062a045428a31147e3a346e981f50e510ade093889883eb32944268aed0b2207d44b641c78036029c088840d1e8205b4120816101f617b474782d91505044683b88990ea6388a00dc01b1126044444c862c8037006c05381c706d23d0412081612112541c541828b114245020e3ccb11c8a3d6200dc425014e19e475282b700360da41458f4102da2a5c120816122d21ad454089c5147e16b465282930771006e0e38425045a311c44e4017884a3a9433c8d3d002e006c06e80d8838f23f444c4023838e008c316427d914223320b7c4250581008e449802304fa071c20680a711423d040e08161051605bc7ea876f0a0a19e48af8a831c9a38442608b411d4905be33c915f0a6e2a0c5428e4d1d1a05bc70887f90982146c28c90cd1d0a299c56087c3063e538213ec1c704fa18b2160c43b1d4909f6449827c852b1c2438585ef13ee26ec4cb860902e64564107427d838e))) (q (q (ReplayFast.packedGroup 6 0x354342868300da0a9c95e83ef091605720d8c5ed19923cac13341a38006319c95e92890f05067e10c903f18d63aea0ced2291fce0d2c22a81f8831b4f849d14065865201948a7417380061a143418c6900da0a9c1964115a7d21a9c08a41718bf210da0afc0030263107c3c541278d9e1c9a08acf91175d0426171800281cb000c46f8dca81c7000c2179220816b0f0405a40df8ba6000a06bc7a90f5902e632f8127245102c61648002815f17bc79c40a7820a458a00bc68f00060b2446f801700ad024e5318002807338946f84033a6c61ec2010c4f50a79006e21280571a2241640c58206802b1a3c0fd400f8a9218ba005c5ef0d4e002c2248df71d3a22640af8a810ae614844e28663095a16442a98c6d0b9d002e35385ef00162a0c5408a871c9a271473f8fd70c0e18143318ac302621b7c25689e309dd002e35385ef1a4a338c17a88cb08e2042c2ce80928007000c00a80a700361c4c0058019001e353420684411e82422435392070bde0d0c7b0852b24ea2a047c681b103fa27143318ac3096e02bc0d1848912860422007c08b0017003c001800b002a029c010840d08823d0435392070bde2a044e286630a92038c88140218016003c00d8d3f0e65006e001800b001e1fcc00a80a70066006c01c840d08823d0454b86a71bee17bc7d88021150100e622a889d26fe17bc1cc8bc5178e1a9c0af88990e2e3ec2019c08b081a11047a08a972112481c35385ef150249d4010c9c508ee437c331401b800600540538353003610342208f41114203ec35385ef240e10945418a81150e39344e28e7f0cca246c0a48cf7222a119c0cc860700420304a5d40219506269c7268a810bde124c303816f01563fa200dceeb0016003c3f98057084a000c00a80a7113a0e2c0d68397188e0dc417b82230aca03742bf82df01ca095c43292611421000e007801b0016005405380390066008484480fb00061e04475822f09c901ee36c8289022500ce1a085150efe2bdc2ad857d168200ca00dc021152e029c7a0840d0016003c3f9879b1142006c8448019068601ec01c80fb07ea233c3258a8315022a24149899b1362243408a8e572076456475b8993191100e6341800f0072002a03dc021002a294201cc7f305b64aaca4684e48037008400d862c80671a140364021a706006c627400d91160034019401b8016003c3f98015105a09d488181890f86156c85386850cda19c406f8205054a0b34150846306ea004406e80b9031a070a007c0b1002a11040538f41001e002c00d8803081a134401c400f81621034005801b10061c4c00a81711506266c00780fb09560084844801920160fd41af820d058900860588369014e3d040b88a83001e12ac83180fb0036002c544890d1aaa269c72688a1002a10346a6880306a6352456081ad0c5a4a9c6f58e33112613040b088f1223e30742f6810501ad003e00d800b016205c45418e4d1502029c7a0800f21120d0c316807b10de27a2007c01b001602c40b881c9150e39fc00a8441081a003c0aa85931c860f3c350802082e302c400a8441081a356c1b5416f8bde33340b7415f8bde38dc671400f8d0a1a0c03682330bd2003a058c01b2706002c4018d490e6501ee44388031c66130430240219006057a00dc01b00420904053801508823d0454b85ef0d4e10346a688a1119e3ec45418a81150e39341eb89c51cfe181c4a88ac3026213ba010c01b0c5a006c0538f4110de05c400d824106d200540108893152e029c7a08015088205cc0b08a97014e3d042068d5915062a045188d5512c628fc5a184f5002a11040538f41204602c46a6800b09563d541a6842502aa01ec56084f30382296c3b987b50f5e0a4c40e91bb0e2a4c343a74173a11210344508019068627a44ac89bd150227dc4cb91591f3617ea0b8c01b02e101ee21283bb27320dbc0738683292d006e0058845002a029c00d807b189a2a845df8bc517962f1c2f788991c0e1c1c5e4889d0716245c0ce8ce315062a0454384931c9a258c4e28a3f1cfe18140b992dd1586198c36f86e10e4210942a685cf03362e944f6876b06fd067644e837d06f2224c4078bc082df271430384ef158501ee03d8c4e81af0f1c9c9860880f731345e38bcb0e0e029c5df801b00160d646f18877113a1dcc5b988930716245c0258bc114ba4c042f6807b1f622e9203dc42507ce1a0c41d83708037313c449801504522272005c16f0c5a002c0b7828b002a1104206807b079a035c1a088f921121db43b781c11582172c8ad8a5714b239fc486801b1fb203ea06bc1dd02de2a5c00580a705160054206807b0f3606fc44981d303ba2a244868a871cfe2a0c6aa89a7133605bc0cf8a97014e3d0414580150882103403d8161231a463c06b88a1241a06642f690891a9a00641a1927522b210e206bc07b02de10340ce84430892035c07d419d80f605bc0538f41033e00640e981dd151224345419089152e0a2c206819d062e11e41fa80fb1ea21a1406f4171802a292a005c07b002a0f3440e81710015077600588cb03a700540b78a4a833f002c0b78a97014e0a2c00a840d00f61e6c1e680d5033e06fe4498f410bde11043538a81138a198c5618a831c9a324c5438e7f1aaa2a146a68161092605cc0988e3f1e461b8430285b1214a2254487853b14b6258c22881dc833f) (ReplayFast.packedGroup 6 0x1414038868503a618b2038c5ed0686040c258849502623c82013c08b152e3d04844844100262b046a6801906d2090403a807101f6037c22a83430bde1a9c6c3896512c62a341f88cd704860ffc1fe908f004d01d61b48241004a2b0454b8219068611046a6828b11fa05b41228a8b1b7638248188f2b119617cc2f88a37149e1ac402989a11e7a45bc069862880e3022c54b83690482009422080df07a23d048448013158218b41a185ef0d4e32146c389650996335c4c4898b0c0e198c332854d1126058417d86af09fa13bc4aa89d280733c1400140138006004c53180030126004c4018781233a237419c828f1a522c52009c09300e2467c0498071000626ac6a28019002601d401c8bfd1d162f5201cc1090d6a17d40b78093000601c400980bb06722374875815f0eea00e44fd80e509ea08fc3a78167103a2ea40ef92312592110c2f08cd9094500e6875801900724e6c5d8403982e61c1c01c8b6282e700e45b340e5a1d600642fa802d13d203949ce415fa66e539c8bb40bb8006237405d40e5934a48a2038c09302be000c19c88dd085e0ed467083af032212140d98d1101ca01c20b7c00301261ddc0afc08b00e9042606f809281cb000c19c88dd0f1a34a41398cd9115d037e00188dd04fd01d6001809311ba004c0b08871152e090406f8f410bda01d44d580e511ca42241a1896519ae33c40aa80bba34215b203ac62d002605847a080930006237447880bb103a194c03a8cdf02aa387c84440bb802623c431681611e8217b4049800310e20da401288dd0602006c05d8075028229aa06fc0930163369400140938162004c0718003012604241b4862d01be422453181298686038c0b08f410e260a2c22088f11f1a2c6a084c0e301263d040588713002605841458003116a1ba43fc844111e218b43b78e851d2e04248118f5501ee055424681c111b2040c0b940938162004c0718129088a0da433f809302bd00e622a803882bf058435a81c1051611048808b1a8163038c058862c8177422400c809c8163038c54b80b10176057c0128369048205bc3bd844100260584145800316362a0c5188d55039e0f0402586910c9211fc74a806d09820ccc772872c839f004c220816102aa19bc33f416f81c6004c0b080031e8217b4220828b221a097c07f9089007605520afc0bb0ef6038c058800302de057c1e0804b0d22192423f8c6900da529c146874d0a89057e009816102aa03fc33f801302c244c4221845502be03ea0b7c0b101c602ec28b801311e2110454b81611a9a000c7a085ed0212408c7aa861d020a055401d908900320d0c098817301f6359c22a8fb115062a0438587090d9e269c4d883d312e648a44a880b905d60742098c0e31a9a0a2c001813112c63ec45098a8301f6107c50c4131921e1b3c33191a501d1042600980e31e8223c42208161051628146aa8a831ace03ec0b781728177038c00980b111e2110454b828b11d2070405d8e9106d102ee05880030262046c084869103ba336400c867f01c6046c08481dd21120d0c220828b0382004c47881610bea02ec4f48a1f1c8102ee071828b0026058447484410382172c08d810903ba42241a180bb0bea2a9454b870b0e12073c07d8055071244c205dc45b104a02ec1728cbe839f359c1ea8a83150a01544d38e8d104a4492084c0e308820a2c0e085cb002623a44788a9702c2353412c8f4111ca04242f68103020a05cc07d8d671f622a0c3c789d7122251ca098c0b101c60704220801302c2055407f81090262038c145800302760bb410f41318006038c0e0801302c2055407f810911e2422433f866b226203ec22181308213038c220801302c20a2c7a08103204605cc6aa91f301f502c608480b083532a5c7a088e51b7902c607180e50032422454b8013016200941b4824102da1a2404ec16102aa03fc1a18f4101a217b44f4888d23ae00cc50289a1035211542cf916f06c20aec0e7402d8d6a203a009c00304e2237419c8013005a200c3c088f9233a0a24147827311260272147c00311ba200c5264289800623743c088f910061a945ab828e8027004c001402d84e2000c6d2800304e22374016807504e60cfc4498a10805b09c44498291005a0a5404e880b0512139204ec00306721e3446e8d2919b21d2c744809d061635fa144c271005a0a544498bef112617bc99b8b9b05122d9214ac00306721e3446e8d2910b900b6449802c8523224c1388003135600b63168dd900590a3e001833911ba2ea4744919d0616178466c886685130d0c179427f9456202c27242678d52128a0ffc50503fe040c0e082670c5909c6071833e83fb0edc0f080e7028d076600183b70d063c02071c1fd0006022c01b81d901c6095a136c70f07b9016e26386df0dc2120c02d85b283ff1fe400184e50d0607fa133c7f90eda09b483888eb106e139c26e8a6704fe1f1a12bca07113108de001842f20fa135c24583eb25123ba4272422f89ca08cc3f641ff857a158434d41fd8daa0764071808a82531fe40018fab061204a20fdc4f51f7501ae9f180dd046e01ac3e385650ac507e614d800283bb000c17e8fc883b3022c90281c90005074e634800304ea1a0c15e806c839300dc2dd416f9e5603a44a7816e838717bc87741bfa282207c22181d91949068e001841f1dc6068a0aec003083e)) (q (ReplayFast.packedGroup 6 0x284400b8021113a245c1d493cd1ad62a4419e8cf88043005c0048d40802f2e6c004c89300110056001803302ed0026001808b1e8205842f69089152e05dc00a80210012070447280190686005c5608039081a08ec4cf93b119563934718870904363e6c107403980061dd48448343105a05dc47381e706720f0467c856d23661b442bb88830d5201bc2de80fb008242644d289d50702148c11f84f50bfd005e00188e503823d042f68a9702ee1d747ee80170e161c2401c820f0fd228cc7cd403984321fac2088e52802f070454b8f410bda2792004c0210116422454b8015002e00640048ac0802f178c00b4009800605847a081771a9a0024019cd090819002600182190686178c32787730a2e20b43cd811b11ce4f340098ecd23661a8424a830f0d2e05d4013870b0e121e3c00484891222279c4a98047006625ec502826b063a3c8a019c5ed199a271484c8f9b180637fa013c5ed259e02846c34021811609040128f4102c217b48448a97002a008447283431b0d008600181610bda05dc3278021009610fc9d8803f0819008600185e30ee605842f68177158208641a193b112ae103464b93cd0e5a1a84260802113f5005e3278773105a012c6b585470a0610f476584f0802b224c0018019011605dc54b90891e8205540b091f1081a239c00a882d002e2b0419c87750ca6282c4418f3711ca176c0f2801b212a03ea00dc41d04cd005e1a18219121500561a18f4102c217b40aa8a97004a0da4120809d13d2475c46491d48027239c416877315b6248a007c16920c2248a001c003001e298c0078689004e00e4001800f11be006c00a816d002623f433c83690482009454b8d4d002e3d0407d85ef09560c044ac89631efe00cc35d86b913ee29042658299052e0dfc02980c90c0d00e60078d450035009e007801b1a8a038a00dc00f0d12000c00782c90036038c54b8f412112004c47e824101c6009400780270bde19e2013c0130605006e001800f0592006c1b481cd001d006e06f8003001e237c009801900362dfc5c18b6f16ee1c1c1a185ef153e2dd42f1803916a2079c327802723421a3c75285791a220cdc801884325d2128a01cc0d10e45006e00c801b0071015e354801103be128201cc00f0026308c0bf80278006237c2f187731d4a2ea4857401b80323d7a007c003001e006c6d280e303f205540f6800f0036000c0138da501c604ec07d8b0b1506269c009862d08aa2b04255839b192a1982013c01b0cfe009c1b484410036000c007842f0d4e00e41458e0d24322a0c0aa8d550cde0daa01cc0b10035009e00d80031b4a038a00dc003001e10bc00d8039045e000c007801b0072009c438828b1e82110408181c1023a009c7a08441001e006c001803910e20a2c08181c10bde10bc3fc90ef13ee181426090710c5900e6013800f00363d0422080131582000c0128369007203ec02b80df051640e45428e8d13ba18b40e0876d25660854449806902c223c464785ed25be055202bc0271e8217bc220803901f60da40098ac11a9a1a9c02b828b022a01ac7d88a81151205440a7870d0e1e271433180990a9a24bc02940578036000c565800e8073009c1b4801b1e821104007907d00720a2c02b814900d6076411b406b8d4e2b0c8d28e0c80af000c2178cf7040e122c69c401b804e18b444988f1001e009c7a08003003603ec00983ad0c5a2c2c5418e4d00ae0edc09b860680af2b040aa889325be058200dc01b001e004c001805701aa057445f84e50d0a0edc6c6822700d635da02bc00f004e000c00d842f1e8211042f781c313ee327400186a71e82063c6bb8149076e2b0c0d189c508863e5a00dc02704820da40128a971e8211040098ac11a9a003c00d828b11fa05b403a8057095603ec22a90bb20720a7c2e185c915062a047049063132608442854057802623f4001842f012608346c6836f06ea4a2467b848b1a16036402b40939c121ca451e81be80eb009c00d828b1e8211040098ac10006003c21786a71c1a50ac8dc8a810636134c51f92390771006e0138f410882004c5608d4d001e037c00d85ef0d4e12ac07d830112c6255c4148827142616b487380990cc619942a78151029e014c10b82430405009e00180e3001e2b2c001800f01c6006c3bb80df00263f0c5bf8b7d17062ddc5b886a70e0e17bc7d8401b80061ddc46e801a801f009c04584410026000c03a809310e21fe433f82710d4e05842fa800f0a09024e03a808b004e11040098ac1004a0da4058828b01263834353867e81272a1474689dd058d01d604580270c0242241a18013158200640018a9700ea21c414588fd04e214140b088f10cfe17d41228093001e1f2c384870b11e205842208d4d0176145c072400f8cfe000c20f83931d4e2a040078f4881cb1c2438580e501d2272436780a7140a35545178a21033d03965418a871462355473f80a70862067a05dc1610bea23c422081c1154a01548b18d5514423902049c003083e0d0c4b18a83072501d6045908900262b0454b8219004e11040128369048202c414588fd1c122c6c1b54027804e022c7a084410026000c03a887103fe0a2a03ac08b002601d480580fa80eb022c1b48027211200e4094807181160cfa01cc00311ba200c01c402781162a5c7a090890882004c001802710e209c4145816111e2) (ReplayFast.packedGroup 6 0x2c407d8031114200541a18529003a267c6558a31134e084c05580c3004a0da4120872721c24ec44de84af0745030e416875a8107020c0aa40bb88e6201a058c345213211244de8a81119e45144668cab0342168c174821904360c8a020c89d02a2422484c89a505fe05540008009008202b61a187750672054484c8455134a0e041c18c95047e03dc0aa810d0c8a1a1ca38837325a1028644e8001152e0544004818f02c202841b490e1150202b414591690ce902b644e90891a9a2a5c0a8836921c22a044d280250072090404c86b50bea3d5c40e862d039a03ec0568ac104324f0c7078603145a104c1a38349136a046433140ad8002239c44e90890012040c19c87750ca6055478b81371dc24ab4168844322322c42050c89d031e05840009089152e054400480a105161f7c33a83430265028e0d580d4814322740b08001001200c441680990d6a0734050401b905a239c19c87750ca6220c00d8f3681431d6c07d4099800219d4004405f8d76233a000c001113a05442069089031e0e448a98a80804720b42e887c10142433c0114031913a18b2000c89d2112063c4788001033e03ec1a1817f02a22a5c14587df02c223c402f8d61119e232c221803080bf054454b828b0fbe04ca018d24f00610006000889d031e05844789089152e05446a680090c0218b40e680fb02b604241b4824101322a0c5408a311336355467381451c322ad4796805f048e03bc4e5893901761cb41a189e910f20d8c05684d50a363daa04cc89d001205440c788f102c2422431681cd01f6056c084824106d22a5c6a6860105ea232c413809914ea29dc518899b0a5a0d0c75889631cf606cc194826f00fa17dc2fc893313ce261c1e9821322de1cb41af8e6d0822104c3da80ad20ba186a04cc8f1119600240a88161039a03ec844815b02120da46a68eb10145000644e818f21122a5c00480b102a20a2c3ef816111e211ac2208d4d0c0205c453a8a7714de29e4518899b134e355404c8e8d199239fc17a8cfd068603a475880010432126c39483630826221c3678569018616a2000ccfd1d620ca44ba8307131e0d0c3ef8325075621541c285c901fe041400086cf07a617dc827417182a20a2c3ef846b1a9a180470c8ab51e5a03bc0dc805f12e2272c0b88a8315022a1451889a71aaa3a341a18191043240fc12287291d7618fc443870b036e015430f4191932206444278f0d0641064641281cb075611741c0417182a20a2c70c8d4d156a3cb40dc80e8816322740c7816111e211048448a9702a23534004862d039a03ec0ad810906d209040588a7514de28c466491df05ea232c109882706863ac44ac83a70bee05c2058ca9721120544004816102b604241b48c59048235340a28ab51e5a03bc0c88a83150228c48ef8213016106460a88a97156a4224004816102b604241b48c591a9a3cb40d180ee821321143cd88b714de33244678443021217d40c8415b82a21f2c0128017105a17d40ad87c10a92198c4e2898b150229e44678dc9117507360cf908883671dac8f6830683473cac05188cb119a1ac41ed419f99ca05420c8c9b50de20694332418f913a0cfa001c003074105fe001840e8267000c09940db8006036a0bbc00305e1027e001809e82eb000c3614145800605120b9c0030a1d05be00194b682d7000c26f4167800643120afc0030505057600181f082a3000c0bb414f80062f420a0c00316d904ee0018be4826f000c40c41318006206a094c003185504760018b88822b339c0c24109804219f4482410391ce15b434392ac806b190401a409181fe00b201ac7730bc6024493d82dd05ae220c8bf81df0069039613a85b48143028443d40e3889e102a06fc7cb023e20b43e187c101be1dcc867948b0a01037e3e18adb10fa0be419d40d9905a1f0c3b985e300de21fc0b5923c81ab11549148d05082a121a064c5630f91005e3e58017023d02ee109871901630d5447789e88143433c3e040939a9e33242fa86b51eae33fc6e382f50215024647387730bc642bc93d401b8bb6079400d406f8bc61dcc43d4009811618b400c8009011601bc7a09089152e0a2c0508a81012629d44cd89a51a9a224c0b085ed19fa0d0c0d591ef12c60e9c38c80908127000c0bb8d4d1e5a024c44981611d6233f48f783a68143000c0bb8d4d19ce26647968e19217e03bc44981610bda0d0c4f4878f0e3221a204ec8b1034201d2037c00300de2a0452789a501162a5c0bb800905161f7c7a090891a9a027453a8a311c9a02641a181ab23de00fc03a81b90992134c2f980cb0c15027600181771a9a3cb40498343035647bc03a40998822086c7c340939c3242fc0dc4075874e072c2cb899c80df000c0458a9702ee00247f5828a808f072c42740098032011c045862d0006022c004817700d720c4206889300d3000c0bb88f111c1011e045862d0012022c7a0804711ca11ac8448893000605dc220816100c217b4110404781163d04004862d2112011c560804102aa224c030c8f11c3e0582020c0410281011e001846b02ee2a5c10c8343007e32b4208889300060d0c0bb84411a9a23c40b085ed0f8a24048888f9b143e2a0412588ce802f20b40f740098012005c316404186720f04030403f8826034c1b640398822086c70740338826034c668402182c63cdc16d40178012)))) (q (q (q (ReplayFast.packedGroup 6 0x582004c009015b19d4000408788363cca033c07d074e2654024832114ee3a340c34061a11202b40a84001811611040a880cb1e820004389801b051642246a6846b00e20584478834300c2049401f8f8d08b6117403380871cb610442b440cb815e0004045844100360a2c08b81c100e2058447880d7011611040698ac102a2006c1458001015e045c0e0807102c2348c1b488f10a0a172c0af90891a9a207407180cb058639040438a1d038a1b9c67d40e3883a4ab464190dd09d62b4a069c08b0882006c1458001015e045c0e0889302c223c406980d7a20237ba069c08b2112006c00080af112623c42208161022e1dbc0e0828b0196055407f8e41144228744d38d5519f63bf458f40cb8116422400d81510516172c6a6846b023639040438a1f143a339c6648f2d00cd02be045862c815b4d2c07d405f88b2017a017d27b0ffa00ba04ec1b9039502360f98248810734ec55340819d7e01ee153892280932aa485f8f2d0371010612a832912be24540ea804880671afc22c88ce806322dc53789b50cc9006e00c801b031e01ec44e8151211210340b088a1228d006e041818f00f6006c44e908902aa3d046f98160803700cc03d818f010602bc01880410036020404e889d21123d04012836902a20d0c0b086b508ca45243d48e5e8067020c0c7807b011a00cc52a889d02a24224206914702c1023644e808d02a100ce00d8041006201ac03d818f010602b487580af019622740a88d4d2112070456080fb1e8205841b4840108aa1ad41f88555006639344cd906321ae1a52065d0eb015e4f34350889d02a2353484480fb1e8200941b484012132115445e8a810d3229bc46989b501ad02b6020803100f6063c67c8443003601ac44e815102c20094298408d81f642240aa8b3b1e81020e0c7801b0062010404680d3060a020c08b80510159020e43b815101064222056c0f5161a1da48bf8645238e078c4098ca900da0b4c1c681ae811b00c400d8b0d0082239c06581df01f202b40a58461011902b600d804100f600c40c780cb01f202b444e80e2815b006c0208031031e239c08b889d015a422207cc8e7161a03d42b6819712dd03d632281170ed20144377927b02b2289c38240e9a4fa0582065c01b0062032c02040e39582055407d86f702c103560ed816081a7006c0188041161a1a2c4b740ad81f602b40b040cba2fe239c3b4927b0dde365204ac7c1136a4b9a046d2ad01f101ee020801b006222740a8908900f6224c04a808d01070584041840c80f722748448151003600c402086db01f60d1484c8401137a2a04071819900f6070433a8f41112605844ff863b0bda032c06980e9081a05cc224914501aa3df2074c15101f610041a28d4d00d600941b488bd14ea29bc726906312c626bc86b826c81c722740a8908901f6426454089bd08020d1400d80310ed2010436d86750cf63d0440986cb081a05cc01f8449034245147be8ddb01ab4bac2d191e280f7054407d9099137a2694389889302c2115417f815500f605da050c24f2025023604a87690cea02843638169011a19cc33d82e0811b05a4363808d0ed2178c32787030cf6204c33b892301aa1cf42b3867281431da48bf80a1002219ec4918813065621f437e887e81431da42ed80a081ab0b5416540a1835e248a04ac095001f1184007409591ce1da48bf867b102621ec43e85e11b1502064738095255a15b203dc5e311ce4f34363867b124645fc34f406b8ed21b643f88f1b02263b9a02dc4ad0c990106018889d02a201ac02d889d00823d042f784410d4e054484480310036020404e8369004a01ec45b926314e211941a3834914de209c4148a810a9e014c4da88cf034a2b0a040c89d00823d0402d8441211235340a8801b00621da419c834300f61fc4040407b8bde1a9c0a88369004a498c8a487a908c9010644e805b02a2422400d80310e2601ec22086a702a24224020809d06d20094931889302c20d0c73d4041822e1104353908902a20ce41a1889302c201041b480251cf6498a02dc89d2112054400d871300b601ee2068dab14ea29ec4cd890d01c5016e44e8151088202847a09089003600c4422846b00f60274449802502c223c445b85ed1bae29d45378a791c9a35546648e7f1c2236bc6e382f52036016a03dc15108823d04844801b0e2601ec01288b714ea29e47268e7f112605841a1905b1bae271c70040a1913a42240a8801b00621da4050840d068632ac10686811951028600d889d0062035480580a101f5035600d8b0d0d0225ba058c0f5116d028644982250d02204a04ec6d914ce411a03dc82d0fe207bc03d904680831da44168040810321140408a831502393484d800681031a9c4658081103a007c50f4099804219cc2b0840681231a0403640418fe21e1201cc6810cfa01b200dc031002a2274000908902a2002400d883102a22a5c2068845016203ec45083430186267c012824112c62cdc37f86190cc1006e000889d21122a5c004801d068600e407d801b0206224c120809902aa02440b04039913a000447380410cc100764738ac1006a1d740e04015913a422454b815101421034418801505161f7c631803914ea29dc5378a7b1462266c4d38e8d1992243404e88a106a202ac975817d09910056050889d02a220c4206800121122a5c6a68009108a) (ReplayFast.packedGroup 6 0xe2c0248f69008201443b4809b011f023c41990bd0002079c6d8806d125a039c36b408f8ed2239c04785e1100a21ea047c0010ed22cf2028c001113a01247b4803706b901060008049113a3da401b8051023a022c1c58119008211d40fe88990ea21e5404d94f5102601b47198d9d09c203741d9814709c64c42020c001113a0e2c1ae8769013653d40488b0d00824b1c0368a6f0766078466481590abe110c1b2405987e6033a024c001011622741c58775067201244738059011e013c0968883110a1634083408f8002018455f858d258d016600088e706721dd42749211258d012604580d5113a0464056812500b203e40398049030a22dc3e580b08093012444e407381aa02bc08f8073103a498c044c67d01a501ce00091fb00e6022202cc08b01aa02b409283390252047c02c881d22fe407c221886307e622ec5378cc91132319405c4059811e1634047833900b2022a047c00101160354056889d071604a408a8775258e023c9bd8136811f0004963833910fe17940479365056a34dc0f0944300d904a600083390eea02c42bd8f37258e52ba092c1291c0e04ea056c0010116035408c889d071600dc09280f9025e0f2c09f882d015904fe44e8125030a012653a8a6f1aaa33240c6839f009102b600083390eea15ec963813f015a140c3a7827706dd02b619c87750af6045406a8001258e02b41b7413f80020ce43ba857b258e035498480a114ba10fc134801100da075c670813f0a061f0c278886d0a8d04fe2a2886d1ec504ce7a28000825f000419c80d50eea47ec37d811f0112177c43f881d24c619f208ec39d023904ae41985d510fd04961cf81408233224c045411580020934612408b8116313a089c399029d040e44880008117000404581031139043619b89228117227448e800115be022a083c001258e51dca3a936506163aca081cf69006e006e00d889881f30e7c5b0408b806e2842038c071011500d6473803481eb057495781ba81c7323c00040e1884e000206bc001076e191424040d580021da4a3e4091961a1da404d809081a7022400040d1977a1d645e340cfa432000205ccba70eb22ec205bc82d0eea1f043e185a50bfe09a419a8adb0dfa1cf205ac0b50d023cda05ac001112620b43e087c30312169415185ff010a093c5a58268816320b41434097800219f43e1818927c64eac0768097010902be000882d23f60a1a056c22d01c1026e8c98000811b00042f1864f136e0eec0258a5d0a8e162c09b40778002178c3b9864f0776012c6b59301087e140c03b80dd027d022e3458f3701b101de8bf925b002101c600085e30ee6190491f8071010a49eca778d3d0e7901c6000824d0446082c152927a80cf1dcc8bf86cb1d9a059c198833700da00442c585b880c30004505832f28e901265b08d6716b9010600094f5116e22ec3e583f302b20eca01fc0010f02283a01ec037000100ce4dc8000805f04ac553401b97ba1d945c04019800a060a00ac005117606048934009800203ac340867d025d00161a9800180320014389808b0002103484481511142267c4cd915508150016045807102c2006c1458001081a42240a88a97002a12646318a7514de266c664896119fa22c419489750a5202348e440018032006c045828b211235340a880af00121c4c019803d07a201c40b086b500023d0413d83690686001401f8030800300cc045807102c21ad40178ac1007a0024057800100360a2c8448d4d02a2045c0e0876300823d5c5418a81134e339c796804913ea0da40db942b01620c541838343020e11741c14049811605847ab8a81138a1ad42fa86630a921a6c93d40418012022c01e800100362074129816c80631e6c2f78e5f11961f943f38a83150207ac1238963138a007c4a98ac30cc6483425b8199050224c2002c343007e17bc4118825103e207400f89a5150206ac0e5807d129e012453a8a6f12c626d4561866302a612dc0028930805f00f401980090e2602bc000801b01160a2c844815100e205842fa86b5008207040188f5715062a046aa8ce710ea05540308f41005e39f41b44061878217d41a18f571506258c6aa8e4d0d6a054472f8b431c221f2c4e3851b00ed00c60b086b50bea0f4400d828b02a220740b6809b0f9600bc7a080310a62033c0d286510395010608b80b51e8237cc0aa403d806602bc045908902a203ec44980d48067022c0568f4100822b040388161003600cc0b6803d07a20da4145908902a2019c35f86bd0686091401f806080cf022c00d803306d20a2c78981508083022c0388161000202bc004801b006605b401e83d106d205444fa828b21120d0c33a8f410bda00fc02081c1154a3c4c35f806108b6407a030c5ed068635340a883a7129e01240ab8a7514f6418c4b1870f00aa02da020c15106863d0401f825902c21c4c36d846b0a2e02d40aa80d101fe41342088f130d7e1af40308a83128e269c2f5804080c335340a891ef0366019c51c8766807b022c0304033801202bc00080330cee4ab405c8285007902e63fe89228067022c038816100360a2c84481510a0a03ec12c834521322694540803308ae33f403e825512ee254c6728fe70172067430c938a801302bc00d808b02a20024069816d022a2a040ca40d38012022c0a8801b051602bc8448a9706861f7c44980cb8266)) (q (ReplayFast.packedGroup 6 0x8c07d800902aa054402c840d089202bc0b08dcd134a269c6738a830dba457c03880b480b305443ba833902e2239c92e88850bc2041a011c00b00462b0422080fb001205541cd80af1cd20582011c0410016110407d800902aa0544011840d0de61982011c00b00820544220812f00e500260058041001210340118675015e058411c8a8119ce061402c80230186054202cc00b0082008c33a8009081a054407d889302c21ad48e8402380160104004815d004610340a8889301be23c49214023806601040058077001205440c1815d00b204fc08188a107e623c437f87cb004602a202cc00b0082002420680fb07f63984005840d01f6112424784408013002c020814f01f6063c2208151001201643538b0b1502339c53888bb030a1f2c1f9882d017e050a02cc00b008200240a780fb08aa063c04b80af11e2016437f40af9126054204bc00b02a21f2c054882d012d0026005804102a2053c25580af004a0904004889303d10546005862c803f356400f8a80803319bc6aa8018826f002c020812b152e41b420180ee819f033c33e81448257002c6a6404180160542010c81d0639002e010800b02e90086010800b0da900860058041004204ec43b40218042002c90240218082008409d8152804300840a940f992c21daa015c34d0f750086010889d073e056a010c041025600ac13c80d100c200842f7800b00820f4444e80f903861a9c4fb8a6f143a1b847eb91271176240c45b4021808204ac041802b002e22dc5378cc900420104068800b026e08f408a415b9132002c5b1875916b100ae0158153801621da015c02b025504ce0de81328257002c13140a18142059c0a990dc81c3038436c87690fe220b41048d7d008a1f043a78f4318ae0f0a089c14107d60fa40b191e8806f248c089803681db01149278923011a1aa2043c08724f502ee23980bb032a03b479b408b81160b9a069c68701a504a60b8804480570104068800b0eea034c19c81710256064c35488e700560faa05dc473019a3c7c354819501da02ea057c197015d04460c393e302310266068817708c20592010c04101a2008404c811f0d422b42024c45f0556061a015cebd0251006e35d845d119d002e024802b0036002c03b8191022100e60ad8038800306fc0004045808a0002066c0cd000106760fb8000825b04b400041978df600020cac7830001064e37c8000800b001429941918dda00020c7c581000104d60028134831b2d040004189846a00020c3d12b0001050e0a18000830711ec0004181900200020bfc5dd000105f634e800082ef2a540004173924a0002042c0850001037606e800082e347ec0004167a27a000201dc03b0001057e369800082b71c04000415994ba00020abd4990001054e82c8000829f507c000414b8a1200020a3d301000105169638000828346bc000413fa196000209dcec7000104de69c8000825334dc000412599c20002076c0ed000103ae075800081cf039c000411f98ce000208ec005043904661ba8000822b0dc4000411388420002087c4230001034620c8000817310ac00040b184660002056c22b0001028611880008117088c0004083876a000203bc3bb000100fe1db80008017002c01f804980361cca01ec7cb01b2047a01bc02100f60fba005c01b00161cca017c00101d6192430a86810cfa136c03693c9044e03cc380400b805e00dc00580510057006c627400b806e00ac00d8517108a046c01e85ef189e224c02486a70016047c44e8a7108ca25ac5028a810a9e0d5c186400b908a20b4005404995662f145fd80070d6a2a046ac400b8f361a9c44e801f001628145408535178100ae015802f8036044c44e402b806e000401583bb00961e3452e89228057006c015802e806f006c017c89900ee2272015c0010f1a0eec0258a5d003611ec0ae8041007a00ac627889301424c041588cbd07e622ec44e8a7514de08a47268cc9061a0d9ca23802f036100ae0008041004200dc020802100560fbc88a83eb1a0e119c33981bd0f7e158c3de8133040900f6000801b08f64dfa01bc2ad056646bc3fa810e8057000402083f3235e177c02080210fea156c43d8673103a1a84293401b8002006c020841900923cfc01b401b8002012402084191e7e00f41db8f0106e200ac06e84e1100a38cc00d404980020724024803d06b90126000803b024a00040208419076e13a4a0f803b04f222641c78dd9009217bc041818521de29ba041c0010bde010420c80b121de1f2c0c940498002010420c803b283e0edc27488991bb20e3c13c8017116e29d45378a791c9a355473f8083112601249928bdb144a06d2024c75928f206c45ea4041913a0124a1b8049113a0e5c000889d0716022c376889d0092010444c89850ea6392a045c0010082022c4db8dbe8093012444e8f69000201240208037806e095a046c8370ac229a2024c04901c201042dd8001008200dc9024049913a012448e408b80821f82024c001008200ec6df4041800222741c5808b008250dc376889d0082022c0249437072e0144188407787320342028c0010eea526403b8f3701190126000889d0082044ca1b808b0092224c11483111946080489e404980022274a1b877502260e5c1c58893136e012c11480a12602297465182af1502339c45b83e30f963d8a020c08b113a) (ReplayFast.packedGroup 6 0x20944118019134e35544b1924901fa03c493f4019800a01040958a7515063ac4202400f800a01040a8800b0f961f7c0b38a968013002c0208005152e23948ec4007800a01047d08f150cdd0016001800b0515000e0058041000a103400181510ed200247a080af02c217b400386b51bcd001e0078041001600142068009013e009445b8a791cfe29bc664801d02a10016020800b000e00941b480091e8202bc0b085ed02a2000c06a8ac100321ad400f81c1000a05540218f5501fe4b7c1cd8595139e281450480fb018203146668ce7138a0aa448480d10232384486b88bd0cca198c351820d095a066c2a682bf260a014a002c00502a2000c06a8769013600fc047401f801602bc0b080190d6a00247a0800706d217b4001871302a2145c0be81551eaa281466689c5128a0aa44c98e110b5a016c3314019800a003e0a880030ed2026c4914007800a000c0a880e100d50016005812b008200247a0844108d605440018769108a02bc0b088f10bda35a400291eb140a287c72682f51b8e2d0c7008fd70d8a120a001c00b008204ac001840d001e00247a08845114202bc0b0823922622a0407f8006802b2224393400d8016010400f8f40800701040058019015e058400a80091e82003c2f78a970d6a000c0e088e51a0600a44fb8e4d09ee353c4da8a7510ea415c0538665117a055407b83f302f600fc0f38021262a1b5c56083370182039c3ae837700da15ac10b4003801604ac00780af02c21ad400c80091e8217bc54b815100460904001815511523d5407f8c9101a228140168061199a27144c9804d224e0034332806702f2254409c40038016008c12080190bc605443b9800f015e058435a88e700123d0401f864f000618ac0138d970956278406880568047002c0a88773001e02bc0b086b5003200247a085ef105a282c7668ac10662008c0aa8f550dee281407d89c502461994128814925421aa408f402391ce0544416806f0fee1dcc8d980e28043239c0a8877501060ce42748125009e077c096917f11050056005846b00123d0400785ef02a21f2c054882d002a239c03788e5015e058435a8d03012a27da00ac00b008204ac54b87e90fd61f540048f41001e17bc0a8884508821a9c09a8e4d1126058400b809307a229bc00a400f80162a5c004800f081a01640288155015e0584450802111ca01c400581c102c21b6c01b806300462b02010c00b025602bc0b0805102aa03fc00783971142103400481511e8217b48148059152e1dcc01e809101f600dc1b4824123ae0d3c1a6802100e601a43b583c7150609942598a168043002c4508a7514de269c6aa8cc9070e1884010827c8123010417f8edd198d00f6005804100b2178c0a88773001e1f2c054803d0e7a0cd44914073808204ac9f791f91ff603ba028c00b00820164007840d152e00247a08151108a02bc0b085ed00a22284039879b105a00dc03180fb158206b404882930f861f2c97891e5246e069c35e82ef02150246020800b081a03ec1fd84ab21b60f6418989b3136207d45408d0480e7002c450840d00e300940384063801601040b088450f3600dc07d84ab07f6018c3e592f1198e479491b81a714de1af408589af05de0f62031c037016e0542028c04100160024057816100b2003c206815100a200f4450806300e3002c020812b04820da47a085ed152e061480f924314ea20a441386bf07ae0ca2034c00b081a03e413e406382a2014406c867b1e6d0166020800b02a20024007840d013e061401aca6f199229e473f801d9126004e005844102c223c4034846f1a3d003e0058a970012006436d80af02c200740aa800f0382239402780131582008c01b813c8047002c095804100123d041cd804300c61d742f6884501f612ac22a82ff23ae26944d4878f145e33344ec89ed0b7e1492009c1510eea020c0ac8922801f002c00e815500123d0405781610bda00640a880130482008c560804d0736019c00780fb095611548eb4023803205440098061157e02e46cb401d803204340c08677028900660058041025600247a0844108d62a5c00c8155015e05844788f551aaa001200cc00b008205440048f41088211ac08d803f112605842f689011bfe030400b80d10229005e00580410bda03ec2558d6722222a02004c00902a21da404d927b0016010400b8441081a00240a887690136045c00c9207150229c43e5816701e900660a880910011005e005815100121da45868145013601b406a8ac10122038c0aa80af02c203fc37b913101f6062c84e40098016005c45080190012055405780e8802f01040058017004600240aa8a9702a2239c01a80d10382006405781610d6a17d407f8df1140a2834517894b00b22b0400e839b008604840608119041a477c1b4882d024602ea02cc15102e2064a00cc675002f002c004815502a2110400b840d00fe198200bc00b008204ac220800902aa11ac05781610032002c020800902aa02bc0b080ff11e211040118a9702a2005c084836901122b0402c81c10eba01c453a8a791462355473f80c717a501c645b804080b3002c004815502a202bc0448ac10736058407f88f108821dcc02c8a7514de186c6aa8cc9047e188c0fd8dee80b301040a88023002e22da011c00b00b22b0401180fb0012055405781610dee19d202cc00b0082))) (q (q (ReplayFast.packedGroup 6 0x2bc0b0800f029e055407f913113d6110c40e924f019900460a8800b008202bc0078009008a03b43e587fb11e2044c2218f9c801f0014020812b001603ec0038ac109561154007840d035a36044df89bd1376269c6738cc91a0a06ac202400f801603ec22a84ab000e003c00880131e8217bc00a81c1002e39346aa89630032079c01f80af02c2458c89380f70c610066005812b08aa005c4d38e4d0bde0024389800715821e6c0aa839b224e181491480ab0986090c1f64017800a01040958a751506341402f8404802b002c02081511e8217bc004876d015e05848f5915e8027002c0a88009000e2b0406b81550dee1982008c151000a002c00780fb0012001c560889302c200440e086751e8217b45528019134e420c0aa80130ff61ff407140138026054400487430f82156c2be818d01c5004e68080088023002c0a88009000e2b043b681170cee05cc7a080e30bda05541cd92df05fe1af44d38018801f002c002844101f600440e080af001e0582008c15100160104004876d022e224c7a0816123fe359a004c12b02a2002c0208005152e001c5608013001200547a0400982a2002c002804100262a5c3ef889302c21ad400e8151001600244498161002600440e08007158203440a78155008603fc1cd8595226203042218110802705440058005008200440e08a970026224c0b08675248e3d02009c15100160014020801103822a5c3ef84410b96224c1df8160802300140958041001605440098f4100222a5c0038ac1002b029405e4013800a0104005815100222a5c4498161002640340e3401380060104002800b02a20044004889302c21ad400984410c822a5c3ef800711fa2b040a78155009a0e6c04384430d52457c67d85070bae2a0c516853f134e130400a8c948027002c002804100122a5c3ef8fa114e229bc54081510016224c0b085f522be43bc06888a08023002c002804100122a5c0038ac10022004c20680170036110c0d683c507e6007c010c07b1979007e0a8883902a2000c2e882ab222a03243e480f30ab61ee4098401b8006002c0a880050082001c560831f11fa2a5c040881d241a31c41f98100802f01040a8800b000a0044009840d152e1f7c01a88b680270544001800901da05bc022401182a20014020800b00122a5c0038ac11126096c017816102aa0e6c008840d004222841e7807f078a0ab422083f314be1f0c343815e8023054400180090092011404c8011011a05aa004c00b0012004c057816100820014001800b01f6001c47e8a970fbe2b041e481c1036e3d042558455003206a451889a70e121c2c8348055249209741c140138006002c020812b000a145c0048f4101f62a5c3ef800711fa2b043cd80af02c217b41e484ab08aa004c36d801715062a0454289a712c6339c4d88e8d0e121c2c85f813720da100c4c083c703720a7408283df24920e0c0a68261008d005e00180410256002c0028455000e23f454b87df15820f242f68eb119fa0c1c202801913da29dc5378a31134e258c74684970e120154924838304c2097442a872f09a61732009c00b02c23d0400b8440801f23c48808d6680130014001800b0082002454b87df095602bc065400982a2002c02080fb112600240aa80cf0cea103447891d080130544005889302c2001c56080ff07360f54011400782a20284001800b000a04ac020800f04b21e6c54b8013000e3d042f788b714ea29dc5378a311c9a3a3466489b523de006c00f81c111d22394834800900ea182c385896913be049c08e805d1d3d007e020800b02a2004c00780071e8222dc5378cc9003e103411c8660803f01040a8800b001e22dc53a8d550076055444981610d6a3d52003c00302a2002c009800f1126058400380db0066034c0aa88a124f9001e0a8800b0082224c0b086b5152e003c0bf8155000e1104069801da4861032009c00b0026070400e8f41008200140058b4f152d0076005815100820074007812911424d0c0a8800b003a224c0b08129081a007c0aa807f004719d4220401f81d6067401c810f07ca320a00ec00b002603ec255801d003e010422a800f203d007e0a8800b0cc2000c002800b104620947a088e9152e003c12c85ed03520064384870b1462269c6aa80550c3e492435f8064803b000c0208005001612ac07d88e9152e003c12c8089081a3b5c91b91e514ea29bc4128a31134e33240518675072e040c47840138082002c007801d1142407c0a8800500160074450801f01160084206889302c22a5c12c88251046008c4d38d55002603f40aa839700fa03fc6c8802b070d004e0a8800b081a224c3bd804b00ee00945378a79199239fc009864f0cee248c089828d27724c32012c041001e22da011c0410256001453a8a8323f24fbc85f8eb1013900860a8825b010a03cc01c401f800a0104005815100060074206889302c21dec54b800f01f612ac76b83fb246e479453a8a6f103a23c44d389af1b220f640aa8293009601dc0ab87c90192320c3e181470ab603740c48130803b0544005804111260584007803b02aa03fc00e80ed011211047a088b71e2a408a00ec00b02a2224c0b0803b02aa03fc28b8a9704b203ec04484ab1e8217b400e8c6515062a047268d5512c6339c2cf86211fe627347cd8136803b001400581611e8217b40aa80ff152e) (ReplayFast.packedGroup 4 0x5c53a8a7714de35542968cc923de33f475888cd04de110c4e983e905261ec4386870f1fe6015431040178082001473e800c802b000c0038151001200140058011000204ec560811703821d8c449816102da294c01140118006001c0058041001205b400880fa8003002c0038003008200240b680010027228480f400180160034002801301f62a5c00a8a7714de14b46648000802b002c00680411cce2a5a009c00700820024005800302da004622a901e801f45a4330400d800e002c1b44009800e0104001800b13e9001e005804102a204ac002800f07a20024389800715820044206831f015e058400986b5114206b411c8a811512339c4e2890d22460c6400a8f41001a42fc40e920d1586091c018819912a602ca00ac15100160014008840d1142001c0d68ac1063e02bc0b0801304722a24486847907e62a1c73f8009022e052c0e080b124f6445c22040138022003c00480130ff643740a0811302c644541f78d070f7a19ca009c1510016003c0578011081a174400981c1002a19dc0a08020802b002c0028161088223c48808d5a8027054400780e502d200243b6907102e61cec27384dd00da02b40998112802304ac020800b001e11ac06880af02c2004435a85f500263d0409a8e4d1aaa3d540aa803f290a0452009c00b0022)) (q (ReplayFast.packedGroup 2 0x340058151001e000c00380090082002c0b680130006001c0a8800b000a0034004800102da004409d80d111262b040b080151e8200643b181b7002e29d453b8a6f1c9a3a342968cc9109a233403c844313be0fa470882930f2500660018007000a0024006800b02a200444498161002a3d042f680d102da) (ReplayFast.packedGroup 0 0x11502339c00b4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473867 : (runProg 6 (evenMask 217) (s2473867,get4 s2473867 0) p2473867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473867 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2788,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3715,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1488,Z4127,Z1488,Z1488⟩,Z2117⟩,⟨⟨(R u71 Z302 71),Z2909,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z3882,Z989,Z989⟩,Z1614,(R u110 Z2362 110)⟩,⟨⟨(R u27 Z486 27),Z3327,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1148 71),Z3969,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2479⟩,⟨⟨(R u6 Z650 6),Z3517,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4042 u51 51),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1941 70),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2810,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3760,Z872,Z872⟩,⟨Z1512,Z4145,Z1512,Z1512⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3913,Z1034,Z1034⟩,Z1636,Z2382⟩,⟨⟨(R Z551 u44 44),Z3380,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1184,Z3989,Z1184,Z1184⟩,Z1811,Z2553⟩,⟨⟨(R u7 Z695 7),Z3570,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,Z4060,Z1386,Z1386⟩,(R u7 Z1977 7),Z2704⟩⟩,⟨⟨⟨Z141,(R Z2857 u127 127),Z141,Z141⟩,⟨Z899,Z3805,Z899,Z899⟩,Z1533,Z2260⟩,⟨⟨Z421,Z3199,Z421,Z421⟩,⟨(R u6 Z1073 6),Z3930,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2404⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,⟨Z1214,Z4005,Z1214,Z1214⟩,Z1848,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3618,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1418,Z4092,Z1418,Z1418⟩,Z2017,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2891,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z956,Z3839,Z956,Z956⟩,Z1563,Z2294⟩,⟨⟨Z453,Z3307,Z453,Z453⟩,⟨Z1110,Z3953,Z1110,Z1110⟩,Z1725,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z613,Z3475,Z613,Z613⟩,⟨(R Z1292 u58 58),Z4024,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,Z2665⟩,⟨⟨Z777,Z3665,Z777,Z777⟩,⟨Z1456,Z4109,Z1456,Z1456⟩,Z2051,Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2793,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3721,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1493,Z4132,Z1493,Z1493⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2927 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3886,Z999,Z999⟩,Z1619,(R u110 Z2367 110)⟩,⟨⟨Z496,Z3335,Z496,Z496⟩,⟨(R u71 Z1155 71),Z3973,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z667 70),Z3534,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4046,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u110 (R u70 Z1949 70) 110),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2821 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3773,Z878,Z878⟩,⟨Z1517,Z4150,Z1517,Z1517⟩,(R u123 Z2215 123)⟩,⟨⟨(R u1 Z373 1),(R u123 Z3086 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3918,Z1041,Z1041⟩,Z1640,Z2386⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,⟨Z1191,Z3993,Z1191,Z1191⟩,Z1826,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3577,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4079,Z1390,Z1390⟩,(R u71 Z1991 71),Z2712⟩⟩,⟨⟨⟨Z164,Z2862,Z164,Z164⟩,⟨(R Z921 u51 51),Z3824,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u63 Z1538 63),Z2264⟩,⟨⟨Z428,(R u63 Z3231 63),Z428,Z428⟩,⟨Z1079,Z3934,Z1079,Z1079⟩,Z1699,Z2413⟩,⟨⟨Z580,Z3437,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4009,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,(R u123 Z2638 123)⟩,⟨⟨Z749,Z3633,Z749,Z749⟩,⟨(R Z1422 u91 91),(R Z4096 u51 51),(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2025,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2897,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z969,Z3861,Z969,Z969⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z460,(R Z3311 u127 127),Z460,Z460⟩,⟨(R u7 Z1120 7),Z3957,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,(R u110 Z2462 110)⟩,⟨⟨Z622,Z3489,Z622,Z622⟩,⟨Z1307,Z4028,Z1307,Z1307⟩,(R Z1903 u69 69),Z2674⟩,⟨⟨Z786,Z3671,Z786,Z786⟩,⟨(R (R Z1476 u89 89) u125 125),Z4114,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2061,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3735,Z849,Z849⟩,⟨Z1499,Z4136,Z1499,Z1499⟩,(R u110 Z2156 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3903,Z1003,Z1003⟩,Z1626,(R u110 Z2372 110)⟩,⟨⟨Z513,Z3351,Z513,Z513⟩,⟨Z1164,Z3979,Z1164,Z1164⟩,Z1796,(R Z2511 u51 51)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3546,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R u27 Z1378 27),Z4052,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1962 7),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2836,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3778,Z886,Z886⟩,⟨Z1522,(R Z4155 u51 51),Z1522,Z1522⟩,Z2251⟩,⟨⟨(R u1 Z382 1),Z3098,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z3922,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),(R u63 Z2390 63)⟩,⟨⟨Z561,Z3410,Z561,Z561⟩,⟨Z1198,Z3997,Z1198,Z1198⟩,Z1836,Z2579⟩,⟨⟨(R u71 Z717 71),Z3591,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1394,Z4083,Z1394,Z1394⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z190,(R Z2883 u64 64),Z190,Z190⟩,⟨(R Z945 u91 91),Z3828,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u63 Z1543 63),Z2268⟩,⟨⟨Z437,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3943,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,(R Z2429 u127 127)⟩,⟨⟨Z599,Z3445,Z599,Z599⟩,⟨(R u57 Z1234 57),Z4015,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨Z760,Z3645,Z760,Z760⟩,⟨Z1428,Z4100,Z1428,Z1428⟩,Z2035,Z2756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2901,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,Z3874,Z977,Z977⟩,Z1593,(R u110 Z2311 110)⟩,⟨⟨Z469,(R Z3315 u127 127),Z469,Z469⟩,⟨(R u7 Z1127 7),Z3961,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1744,Z2466⟩,⟨⟨(R Z630 u69 69),Z3498,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4034,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2678⟩,⟨⟨Z792,Z3691,Z792,Z792⟩,⟨(R (R Z1480 u89 89) u125 125),Z4118,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2072 57),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2804,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3756,Z860,Z860⟩,⟨Z1508,(R Z4141 u51 51),Z1508,Z1508⟩,Z2183⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3907,Z1022,Z1022⟩,Z1631,(R u110 Z2378 110)⟩,⟨⟨(R Z526 u91 91),Z3373,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1174,Z3983,Z1174,Z1174⟩,Z1800,Z2545⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨(R u27 Z1382 27),Z4056,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1971 7),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2845,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3793,Z895,Z895⟩,⟨Z1528,Z4160,Z1528,Z1528⟩,Z2256⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3926,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),(R u63 Z2396 63)⟩,⟨⟨Z569,Z3417,Z569,Z569⟩,⟨Z1207,Z4001,Z1207,Z1207⟩,Z1841,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1414,Z4087,Z1414,Z1414⟩,(R u71 Z2004 71),Z2729⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2887,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3832,Z951,Z951⟩,(R u63 Z1550 63),Z2272⟩,⟨⟨Z446,Z3303,Z446,Z446⟩,⟨(R u70 Z1100 70),Z3947,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,(R Z2434 u127 127)⟩,⟨⟨(R Z606 u5 5),Z3458,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1280,Z4020,Z1280,Z1280⟩,Z1884,Z2661⟩,⟨⟨Z769,Z3656,Z769,Z769⟩,⟨(R Z1450 u61 61),Z4105,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2043,Z2760⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2905,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3878,Z982,Z982⟩,(R Z1609 u64 64),(R u110 Z2358 110)⟩,⟨⟨(R u27 Z477 27),Z3320,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1139 71),Z3965,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,(R u110 Z2472 110)⟩,⟨⟨(R u6 Z638 6),Z3508,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1323 27),Z4038,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R Z1926 u46 46),Z2682⟩,⟨⟨(R u1 Z804 1),Z3708,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1484,Z4123,Z1484,Z1484⟩,(R u57 Z2080 57),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2790,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3716,Z814,Z814⟩,⟨Z1490,Z4128,Z1490,Z1490⟩,Z2126⟩,⟨⟨(R u71 Z303 71),Z2910,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z3883,Z994,Z994⟩,Z1615,(R u110 Z2363 110)⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨(R u71 Z1150 71),Z3970,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2481⟩,⟨⟨(R Z656 u46 46),Z3519,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4043,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1944 70),Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2814 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3761,Z873,Z873⟩,⟨Z1513,(R Z4147 u51 51),Z1513,Z1513⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 Z3083 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3914,Z1035,Z1035⟩,Z1637,Z2383⟩,⟨⟨(R Z552 u44 44),Z3382,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1186,Z3990,Z1186,Z1186⟩,(R Z1821 u44 44),Z2557⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,Z4061,Z1387,Z1387⟩,(R u7 Z1978 7),Z2706⟩⟩,⟨⟨⟨Z161,(R Z2858 u127 127),Z161,Z161⟩,⟨(R u27 Z900 27),Z3806,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1534,Z2261⟩,⟨⟨Z424,(R u110 Z3200 110),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3931,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1695,Z2409⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4006,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1849,(R u123 Z2625 123)⟩,⟨⟨Z735,Z3619,Z735,Z735⟩,⟨Z1419,Z4093,Z1419,Z1419⟩,Z2019,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2892,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z962,Z3840,Z962,Z962⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z454,Z3308,Z454,Z454⟩,⟨(R u7 Z1113 7),Z3954,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z616,Z3483,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4025,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,Z2666⟩,⟨⟨Z778,Z3666,Z778,Z778⟩,⟨Z1457,Z4110,Z1457,Z1457⟩,Z2054,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3722,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1494,Z4133,Z1494,Z1494⟩,(R (R Z2142 u46 46) u58 58)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2928 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3897,Z1000,Z1000⟩,Z1620,(R u110 Z2368 110)⟩,⟨⟨Z501,Z3337,Z501,Z501⟩,⟨(R u71 Z1156 71),Z3974,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3540,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1375,Z4049,Z1375,Z1375⟩,(R u70 Z1950 70),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2829 u51 51),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3774,Z880,Z880⟩,⟨Z1518,Z4151,Z1518,Z1518⟩,(R u123 Z2216 123)⟩,⟨⟨(R u1 Z376 1),(R u123 Z3087 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z3919,Z1045,Z1045⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨Z1193,Z3994,Z1193,Z1193⟩,Z1828,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3578,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4080,Z1391,Z1391⟩,(R u71 Z1993 71),Z2713⟩⟩,⟨⟨⟨Z187,Z2865,Z187,Z187⟩,⟨Z925,Z3825,Z925,Z925⟩,(R u27 Z1539 27),Z2265⟩,⟨⟨Z431,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z431,Z431⟩,⟨(R u70 Z1086 70),Z3936,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2415⟩,⟨⟨Z590,Z3439,Z590,Z590⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4010,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1860,Z2639⟩,⟨⟨Z752,Z3641,Z752,Z752⟩,⟨(R Z1423 u91 91),Z4097,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2028,Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2898,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3866,Z972,Z972⟩,Z1587,(R Z2302 u61 61)⟩,⟨⟨Z463,(R Z3312 u127 127),Z463,Z463⟩,⟨(R u7 Z1122 7),Z3958,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R u110 Z2463 110)⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨Z1309,Z4029,Z1309,Z1309⟩,Z1905,Z2675⟩,⟨⟨Z787,Z3684,Z787,Z787⟩,⟨(R (R Z1477 u89 89) u125 125),Z4115,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2063,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3737,Z854,Z854⟩,⟨Z1500,Z4137,Z1500,Z1500⟩,(R u110 Z2161 110)⟩,⟨⟨Z315,(R u123 (R u121 Z3039 121) 123),Z315,Z315⟩,⟨Z1004,Z3904,Z1004,Z1004⟩,Z1627,(R u110 Z2374 110)⟩,⟨⟨(R Z521 u91 91),Z3352,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1168,Z3980,Z1168,Z1168⟩,Z1797,Z2541⟩,⟨⟨(R u70 Z676 70),Z3547,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1379 27),Z4053,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1965 7),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2838,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3780,Z889,Z889⟩,⟨Z1523,(R Z4156 u51 51),Z1523,Z1523⟩,Z2253⟩,⟨⟨(R u1 Z385 1),(R Z3104 u122 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z3923,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),(R u63 Z2392 63)⟩,⟨⟨Z565,Z3412,Z565,Z565⟩,⟨Z1200,Z3998,Z1200,Z1200⟩,Z1837,Z2580⟩,⟨⟨(R u71 Z720 71),Z3593,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1395,(R Z4084 u51 51),Z1395,Z1395⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2884 u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u91 91),Z3829,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u63 Z1544 63),Z2269⟩,⟨⟨Z440,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3944,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,(R Z2431 u127 127)⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4016,Z1269,Z1269⟩,(R Z1875 u5 5),Z2658⟩,⟨⟨Z761,Z3651,Z761,Z761⟩,⟨Z1430,Z4102,Z1430,Z1430⟩,Z2038,Z2757⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2902,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,Z3875,Z978,Z978⟩,Z1595,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z472,Z3317,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3962,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1745,Z2468⟩,⟨⟨(R Z631 u69 69),Z3500,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4035,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2679⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,Z4119,Z1481,Z1481⟩,(R u57 Z2074 57),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3757,Z863,Z863⟩,⟨Z1509,Z4142,Z1509,Z1509⟩,Z2185⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3908,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1633,(R u110 Z2379 110)⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨Z1176,Z3984,Z1176,Z1176⟩,Z1802,Z2547⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1383 27),(R Z4057 u51 51),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1973 7),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2853 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3794,Z896,Z896⟩,⟨Z1529,Z4162,Z1529,Z1529⟩,Z2257⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),(R Z3927 u51 51),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),(R u63 Z2398 63)⟩,⟨⟨Z570,Z3418,Z570,Z570⟩,⟨Z1210,Z4002,Z1210,Z1210⟩,Z1843,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3614,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,Z2005,Z2730⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3833,Z952,Z952⟩,(R u63 (R u27 Z1552 27) 63),Z2274⟩,⟨⟨Z448,Z3304,Z448,Z448⟩,⟨(R u70 Z1102 70),Z3948,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1721,Z2435⟩,⟨⟨Z609,Z3469,Z609,Z609⟩,⟨Z1281,Z4021,Z1281,Z1281⟩,Z1886,Z2662⟩,⟨⟨Z771,Z3658,Z771,Z771⟩,⟨(R Z1451 u61 61),Z4106,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2045,Z2761⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2906,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z3879,Z983,Z983⟩,(R Z1610 u64 64),(R u110 Z2359 110)⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,⟨(R u71 Z1142 71),Z3966,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1757,(R u110 Z2473 110)⟩,⟨⟨(R u6 Z641 6),Z3509,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1325 27),Z4039,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u70 Z1935 70),Z2683⟩,⟨⟨(R u1 Z806 1),Z3710,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,Z4124,Z1485,Z1485⟩,(R u57 Z2081 57),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2791,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3718,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1491,Z4129,Z1491,Z1491⟩,(R (R (R Z2138 u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 Z308 71),Z2911,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z996,Z3884,Z996,Z996⟩,Z1617,(R u110 Z2365 110)⟩,⟨⟨(R u27 Z490 27),Z3331,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1152 71),Z3971,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2486⟩,⟨⟨(R u70 Z661 70),Z3522,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4044,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u110 (R u70 Z1946 70) 110),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2815 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3762,Z875,Z875⟩,⟨Z1514,Z4148,Z1514,Z1514⟩,(R Z2196 u59 59)⟩,⟨⟨Z368,(R u123 Z3084 123),Z368,Z368⟩,⟨Z1037,Z3916,Z1037,Z1037⟩,Z1638,Z2384⟩,⟨⟨(R Z553 u44 44),Z3384,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1189,Z3991,Z1189,Z1189⟩,(R Z1823 u44 44),Z2560⟩,⟨⟨(R u7 Z700 7),Z3574,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1388,Z4077,Z1388,Z1388⟩,Z1979,Z2707⟩⟩,⟨⟨⟨Z162,Z2859,Z162,Z162⟩,⟨(R u27 Z903 27),Z3817,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1535 27),Z2262⟩,⟨⟨Z425,(R u110 Z3204 110),Z425,Z425⟩,⟨(R u6 Z1076 6),Z3932,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1696,Z2410⟩,⟨⟨Z578,Z3432,Z578,Z578⟩,⟨(R u57 Z1223 57),Z4007,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1850,(R u123 Z2629 123)⟩,⟨⟨Z739,Z3620,Z739,Z739⟩,⟨Z1420,Z4094,Z1420,Z1420⟩,Z2022,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2894,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z3841,Z964,Z964⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z457,Z3309,Z457,Z457⟩,⟨(R u7 Z1116 7),Z3955,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z618,Z3486,Z618,Z618⟩,⟨(R Z1294 u58 58),(R Z4026 u51 51),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),Z2667⟩,⟨⟨Z781,Z3668,Z781,Z781⟩,⟨Z1462,Z4111,Z1462,Z1462⟩,Z2059,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3724,Z845,Z845⟩,⟨Z1496,(R Z4134 u51 51),Z1496,Z1496⟩,(R (R (R Z2143 u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3901,Z1001,Z1001⟩,Z1622,(R u110 Z2369 110)⟩,⟨⟨Z504,Z3339,Z504,Z504⟩,⟨Z1158,Z3975,Z1158,Z1158⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3543,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1376 27),Z4050,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u110 (R u70 Z1951 70) 110),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2833,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3775,Z882,Z882⟩,⟨Z1519,(R Z4153 u51 51),Z1519,Z1519⟩,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z377 1),(R u123 Z3088 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z3920,Z1048,Z1048⟩,(R u1 Z1647 1),(R u63 Z2388 63)⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨Z1194,Z3995,Z1194,Z1194⟩,Z1832,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3579,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,Z4081,Z1392,Z1392⟩,(R u71 Z1994 71),Z2719⟩⟩,⟨⟨⟨Z188,(R Z2880 u64 64),Z188,Z188⟩,⟨Z928,Z3826,Z928,Z928⟩,(R u27 Z1540 27),Z2266⟩,⟨⟨Z433,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z433,Z433⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,Z2419⟩,⟨⟨Z592,Z3441,Z592,Z592⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4011,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1866,(R u123 Z2640 123)⟩,⟨⟨Z755,Z3642,Z755,Z755⟩,⟨(R Z1425 u91 91),Z4098,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2033,Z2754⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2899,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3868,Z973,Z973⟩,Z1588,(R u110 Z2304 110)⟩,⟨⟨Z466,(R Z3313 u127 127),Z466,Z466⟩,⟨(R u7 Z1124 7),Z3959,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,(R u110 Z2464 110)⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4030,Z1312,Z1312⟩,(R u6 Z1909 6),Z2676⟩,⟨⟨Z789,Z3689,Z789,Z789⟩,⟨(R Z1478 u125 125),Z4116,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2067 57),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2802,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3739,Z856,Z856⟩,⟨Z1502,Z4138,Z1502,Z1502⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u123 (R Z3050 u91 91) 123) u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3905,Z1013,Z1013⟩,Z1628,(R u110 Z2376 110)⟩,⟨⟨(R Z524 u91 91),Z3353,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1170,Z3981,Z1170,Z1170⟩,Z1798,Z2542⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3550,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R u27 Z1380 27),Z4054,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1967 7),Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3782,Z892,Z892⟩,⟨Z1525,Z4158,Z1525,Z1525⟩,Z2254⟩,⟨⟨(R u1 Z386 1),Z3158,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z3924,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1656 1),(R u63 Z2394 63)⟩,⟨⟨Z567,Z3413,Z567,Z567⟩,⟨Z1202,Z3999,Z1202,Z1202⟩,Z1838,Z2583⟩,⟨⟨(R u71 Z721 71),Z3596,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1412,Z4085,Z1412,Z1412⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2885 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z3830,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u63 (R u27 Z1547 27) 63),Z2270⟩,⟨⟨Z442,Z3301,Z442,Z442⟩,⟨(R u70 Z1097 70),Z3945,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1715,(R Z2432 u127 127)⟩,⟨⟨(R Z602 u5 5),Z3449,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4018,Z1274,Z1274⟩,Z1879,Z2659⟩,⟨⟨Z763,Z3653,Z763,Z763⟩,⟨Z1431,Z4103,Z1431,Z1431⟩,Z2040,Z2758⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2903,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z979,Z3876,Z979,Z979⟩,Z1599,(R u110 Z2356 110)⟩,⟨⟨Z473,Z3318,Z473,Z473⟩,⟨(R u7 Z1130 7),Z3963,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2470⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z4036,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2680⟩,⟨⟨(R u1 Z798 1),Z3701,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1482,Z4120,Z1482,Z1482⟩,(R u57 Z2076 57),Z2782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3758,Z866,Z866⟩,⟨Z1510,Z4143,Z1510,Z1510⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3911,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,(R u110 Z2380 110)⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,⟨Z1178,Z3987,Z1178,Z1178⟩,Z1803,Z2548⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1384 27),Z4058,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1974 7),Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2854 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3801,Z897,Z897⟩,⟨Z1530,Z4163,Z1530,Z1530⟩,Z2258⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),(R Z3928 u51 51),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u63 Z2399 63)⟩,⟨⟨Z574,Z3420,Z574,Z574⟩,⟨Z1212,(R Z4003 u51 51),Z1212,Z1212⟩,Z1846,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z729 71),Z3615,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1416,Z4090,Z1416,Z1416⟩,Z2011,Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2889,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3835,Z953,Z953⟩,(R u63 (R u27 Z1553 27) 63),Z2276⟩,⟨⟨Z450,Z3305,Z450,Z450⟩,⟨(R u70 Z1103 70),Z3951,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,Z2444⟩,⟨⟨Z610,Z3470,Z610,Z610⟩,⟨Z1283,Z4022,Z1283,Z1283⟩,Z1889,Z2663⟩,⟨⟨Z772,Z3661,Z772,Z772⟩,⟨(R Z1453 u61 61),(R Z4107 u51 51),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2048,Z2762⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2907,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3880,Z985,Z985⟩,(R Z1612 u64 64),(R u110 Z2360 110)⟩,⟨⟨Z481,Z3323,Z481,Z481⟩,⟨(R u71 Z1144 71),(R Z3967 u51 51),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1769 u51 51),(R u110 Z2475 110)⟩,⟨⟨(R u6 Z644 6),Z3510,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1328 27),Z4040,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨(R u1 Z808 1),Z3712,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1486,Z4125,Z1486,Z1486⟩,(R u57 Z2083 57),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3719,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1492,Z4130,Z1492,Z1492⟩,(R (R (R Z2140 u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2926 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3885,Z998,Z998⟩,Z1618,(R u110 Z2366 110)⟩,⟨⟨(R u27 Z493 27),Z3333,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1153 71),Z3972,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4045,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1947 70),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2820 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3763,Z876,Z876⟩,⟨Z1516,Z4149,Z1516,Z1516⟩,(R u123 Z2206 123)⟩,⟨⟨(R u1 Z370 1),(R u123 Z3085 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3917,Z1039,Z1039⟩,Z1639,(R u63 Z2385 63)⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1190,Z3992,Z1190,Z1190⟩,(R Z1825 u44 44),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3575,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4078,Z1389,Z1389⟩,(R u71 Z1988 71),Z2710⟩⟩,⟨⟨⟨Z163,Z2860,Z163,Z163⟩,⟨(R u27 Z909 27),Z3823,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1537,Z2263⟩,⟨⟨Z427,(R (R Z3206 u122 122) u125 125),Z427,Z427⟩,⟨(R u6 Z1077 6),Z3933,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2412⟩,⟨⟨Z579,Z3434,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4008,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1851,(R u123 Z2637 123)⟩,⟨⟨Z746,Z3632,Z746,Z746⟩,⟨Z1421,Z4095,Z1421,Z1421⟩,Z2023,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2896,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z966,Z3854,Z966,Z966⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z459,Z3310,Z459,Z459⟩,⟨(R u7 Z1118 7),Z3956,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z619,Z3488,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4027,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),(R Z2671 u51 51)⟩,⟨⟨Z784,Z3670,Z784,Z784⟩,⟨Z1468,Z4113,Z1468,Z1468⟩,Z2060,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3733,Z847,Z847⟩,⟨Z1497,Z4135,Z1497,Z1497⟩,(R u110 Z2154 110)⟩,⟨⟨(R u71 Z313 71),(R u123 (R u121 Z3027 121) 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3902,Z1002,Z1002⟩,Z1623,(R u110 Z2371 110)⟩,⟨⟨Z507,Z3341,Z507,Z507⟩,⟨Z1163,Z3976,Z1163,Z1163⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3545,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1377 27),Z4051,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z1958,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2835,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3776,Z884,Z884⟩,⟨Z1520,(R Z4154 u51 51),Z1520,Z1520⟩,Z2250⟩,⟨⟨(R u1 Z379 1),Z3096,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z3921,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),Z2389⟩,⟨⟨Z560,Z3401,Z560,Z560⟩,⟨Z1196,Z3996,Z1196,Z1196⟩,Z1835,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3589,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1393,Z4082,Z1393,Z1393⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z189,(R Z2881 u64 64),Z189,Z189⟩,⟨Z931,Z3827,Z931,Z931⟩,(R u63 (R u27 Z1541 27) 63),Z2267⟩,⟨⟨Z434,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3942,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2421⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4012,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1869,(R Z2643 u113 113)⟩,⟨⟨Z758,Z3644,Z758,Z758⟩,⟨(R Z1426 u91 91),Z4099,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2034,Z2755⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2900,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3873,Z975,Z975⟩,Z1590,(R u110 Z2306 110)⟩,⟨⟨Z468,(R Z3314 u127 127),Z468,Z468⟩,⟨(R u7 Z1126 7),Z3960,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,(R u110 Z2465 110)⟩,⟨⟨(R Z628 u69 69),Z3496,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4032,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨Z791,Z3690,Z791,Z791⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4117 u51 51),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2070 57),Z2779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3754,Z858,Z858⟩,⟨Z1506,Z4140,Z1506,Z1506⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3052,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3906,Z1019,Z1019⟩,Z1629,(R u110 Z2377 110)⟩,⟨⟨(R Z525 u91 91),Z3372,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1172,Z3982,Z1172,Z1172⟩,Z1799,Z2544⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3563,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R u27 Z1381 27),Z4055,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1968 7),Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2844,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3783,Z894,Z894⟩,⟨Z1526,Z4159,Z1526,Z1526⟩,Z2255⟩,⟨⟨Z391,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z391,Z391⟩,⟨Z1057,Z3925,Z1057,Z1057⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z568,Z3415,Z568,Z568⟩,⟨Z1204,Z4000,Z1204,Z1204⟩,Z1839,Z2586⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1413,Z4086,Z1413,Z1413⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2886,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),Z3831,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 Z1549 63),Z2271⟩,⟨⟨Z443,Z3302,Z443,Z443⟩,⟨(R u70 Z1099 70),Z3946,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1716,(R Z2433 u127 127)⟩,⟨⟨(R Z604 u5 5),Z3452,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1275,Z4019,Z1275,Z1275⟩,Z1881,Z2660⟩,⟨⟨Z768,Z3654,Z768,Z768⟩,⟨Z1440,Z4104,Z1440,Z1440⟩,Z2042,Z2759⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2904,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3877,Z980,Z980⟩,Z1601,(R u110 Z2357 110)⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨Z1132,Z3964,Z1132,Z1132⟩,Z1748,Z2471⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4037,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),Z2681⟩,⟨⟨(R u1 Z802 1),Z3707,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1483,Z4121,Z1483,Z1483⟩,(R u57 Z2078 57),Z2783⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 Z2808 63),Z35,Z35⟩,⟨Z868,Z3759,Z868,Z868⟩,⟨Z1511,Z4144,Z1511,Z1511⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3912,Z1032,Z1032⟩,Z1635,(R u110 Z2381 110)⟩,⟨⟨Z533,Z3378,Z533,Z533⟩,⟨Z1181,Z3988,Z1181,Z1181⟩,Z1805,Z2551⟩,⟨⟨(R u7 Z694 7),Z3569,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1385 27),Z4059,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u7 Z1976 7),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2856 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3803,Z898,Z898⟩,⟨Z1531,Z4165,Z1531,Z1531⟩,Z2259⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u110 Z3198 110),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z3929,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2401 63)⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,⟨Z1213,(R Z4004 u51 51),Z1213,Z1213⟩,Z1847,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3616,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1417,Z4091,Z1417,Z1417⟩,Z2016,Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2890,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z955,Z3837,Z955,Z955⟩,Z1562,Z2289⟩,⟨⟨Z451,Z3306,Z451,Z451⟩,⟨Z1105,Z3952,Z1105,Z1105⟩,Z1724,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4023,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1890,Z2664⟩,⟨⟨Z775,Z3663,Z775,Z775⟩,⟨(R Z1454 u61 61),Z4108,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2049,Z2764⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2908,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3881,Z988,Z988⟩,(R Z1613 u64 64),(R u110 Z2361 110)⟩,⟨⟨(R u27 Z484 27),Z3325,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1146 71),(R Z3968 u51 51),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,(R u110 Z2476 110)⟩,⟨⟨(R u6 Z647 6),Z3512,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1334 27),Z4041,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u110 (R u70 Z1940 70) 110),Z2685⟩,⟨⟨(R u1 Z809 1),Z3713,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1487,(R Z4126 u51 51),Z1487,Z1487⟩,Z2086,Z2787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473867 ok2473867)
