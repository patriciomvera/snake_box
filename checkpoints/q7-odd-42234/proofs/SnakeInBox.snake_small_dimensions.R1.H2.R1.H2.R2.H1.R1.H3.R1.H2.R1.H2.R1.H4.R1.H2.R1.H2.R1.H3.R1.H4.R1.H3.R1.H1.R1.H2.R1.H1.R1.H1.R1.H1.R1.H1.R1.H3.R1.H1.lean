import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104396091565) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3424599) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280873) (lf 15034171482) (lf 136901614280873) (lf 136901614280873)) (lf 5704933443)) (node (node (lf 1695879) (lf 132507057856689) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 10200743941) (lf 128104447402149) (lf 128104447402149)) (lf 7084401006900703232156) (lf 52232909905995)) (node (node (lf 118207768879251) (lf 115457101795695841518534718) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 2064391) (lf 11879702699) (lf 11879702699)) (lf 869299194305118384) (lf 140202699579551)) (node (node (lf 2214830107) (lf 3211559) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447603) (lf 139649252048936) (lf 103916265447603) (lf 103916265447603)) (lf 120410282221763) (lf 131407143526567))) (node (node (node (lf 73733) (lf 61030076833839) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3424613) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 67623924883483) (lf 16913317990) (lf 67623924883483) (lf 67623924883483)) (lf 51132995510293)) (node (node (lf 3422724115) (lf 974931) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 69823216705583) (lf 122610245066907)) (node (node (lf 18143619768329) (lf 3293443) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 688145) (lf 62126769446957) (lf 62126769446957)) (lf 14161633475) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 3211569) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307680279) (lf 12214501430) (lf 34638307680279) (lf 34638307680279)) (lf 7315529805) (lf 860201))) (node (node (node (lf 1630343) (lf 131407411994799) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3375473) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 102816351084699) (lf 103367511432038939215052822)) (node (node (lf 29138736029715) (lf 8523800679) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 139271) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 119309428007063) (lf 3211535) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 2064401) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5839052867) (lf 7181459491)) (node (node (lf 14966579355) (lf 3506491) (lf 14966579355) (lf 14966579355)) (node (lf 105015642841239) (lf 128655343566906) (lf 105015642841239) (lf 105015642841239)) (lf 6376005711) (lf 61030076801067))) (node (node (node (lf 1286277) (lf 70926084202545) (lf 1286277) (lf 1286277)) (node (lf 8486322024707362447494) (lf 3416479) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557187765) (lf 1777753)) (node (node (lf 810733704834072708) (lf 8255266875) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685025453) (lf 688135) (lf 12685025453) (lf 12685025453)) (lf 96716463925156082222497824) (lf 12913148743045081579550)) (node (node (lf 50031738707987) (lf 3490073) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388643) (lf 16644243480) (lf 12282388643) (lf 12282388643)) (lf 1035945575865442438) (lf 13134604257418180853796)) (node (node (lf 123708011454621) (lf 3424585) (lf 123708011454621) (lf 123708011454621)) (node (lf 31339638497305) (lf 14630469716) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 1071985919098699946)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135037413930401964) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 3359067) (lf 15235080355) (lf 15235080355)) (node (lf 136902151184537) (lf 16644784218) (lf 136902151184537) (lf 136902151184537)) (lf 5839151123)) (node (node (lf 927837191354318982) (lf 1085498367919587504) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402121) (lf 12080021509) (lf 128104447402121) (lf 128104447402121)) (lf 35738356244535) (lf 104576584825608357357961290)) (node (node (lf 100615985488019) (lf 17114579134) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 10200743953) (lf 11745452199) (lf 11745452199)) (lf 869298094524989600) (lf 9371954918371161129118)) (node (node (lf 4093878293) (lf 3375401) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447573) (lf 12080283700) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 1044962122311188646))) (node (node (node (lf 1122437) (lf 69826438291503) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 3359079) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 94905178124558541550600218) (lf 16913350762) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 102762974708232082422267924)) (node (node (lf 82814444134824463330082835) (lf 1007667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994520702001000833058) (lf 15435874309) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405495) (lf 999920078253867162)) (node (node (lf 18143619751945) (lf 3482023) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 14630469649) (lf 97318524526761) (lf 97318524526761)) (lf 5704818755) (lf 1013431976714698912)) (node (node (lf 2080595991) (lf 3473717) (lf 2080595991) (lf 2080595991)) (node (lf 93696104730989123407855654) (lf 126456051843126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13758980293) (lf 136904835915945))) (node (node (node (lf 756683911430455428) (lf 140203773452463) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100616656707747) (lf 3482023) (lf 100616656707747) (lf 100616656707747)) (lf 846779546229620890) (lf 122610110881991)) (node (node (lf 29139004497941) (lf 7986798647) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 10200743943) (lf 3288703019) (lf 3288703019)) (lf 7084410014100092207262) (lf 1008927827197264028)) (node (node (lf 119307280490633) (lf 3490067) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 92369177608216) (lf 3557187619) (lf 3557187619)) (lf 6912925767) (lf 15772442819)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989319) (lf 131407546245347))) (node (node (node (lf 1679517) (lf 111225898279995991999184976) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 3441023) (lf 22542605918217) (lf 22542605918217)) (lf 103916399665325) (lf 5973385241)) (node (node (lf 47830433718291) (lf 16980476092) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 14630469639) (lf 15906349229) (lf 15906349229)) (lf 96718788228420168508112928) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 100066832859176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12101532535098593296452) (lf 61029808365607)) (node (node (lf 8265006124671624773776) (lf 3195211) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101717107974297) (lf 16107044948) (lf 101717107974297) (lf 101717107974297)) (lf 7583965261) (lf 62129722712109)))) (node (node (node (node (lf 1204359) (lf 69826572574827) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3539291) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 15705309290) (lf 1531963) (lf 1531963)) (lf 14430134467)) (node (node (lf 401425) (lf 1085497268139327664) (lf 401425) (lf 401425)) (node (lf 128105521160357) (lf 12482723845) (lf 128105521160357) (lf 128105521160357)) (lf 35738356211759) (lf 104576584825607806998102042)) (node (node (lf 6715326495144419672198) (lf 3162371) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 12080021521) (lf 16040452263) (lf 16040452263)) (lf 5570617411) (lf 123710025212113)) (node (node (lf 12684861595) (lf 3506473) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 126455917625396) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 7584161895))) (node (node (node (lf 1105927) (lf 132507192090799) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 3506535) (lf 1368103) (lf 1368103)) (node (lf 105016045559979) (lf 139654083887216) (lf 105016045559979) (lf 105016045559979)) (lf 52232775721031)) (node (node (lf 14161191059) (lf 111830139851395718072385586) (lf 14161191059) (lf 14161191059)) (node (lf 129204361732267) (lf 16107044869) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372719) (lf 1810525)) (node (node (lf 84628054252196339615170568) (lf 3211529) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 15435874321) (lf 132503030849705) (lf 132503030849705)) (lf 5704884293) (lf 843875)) (node (node (lf 6375858207) (lf 3408183) (lf 6375858207) (lf 6375858207)) (node (lf 93696104730988573316399126) (lf 16912924726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14832771277) (lf 136355080093864))) (node (node (node (lf 237573) (lf 9372026984762365821102) (lf 237573) (lf 237573)) (node (lf 127005875314855) (lf 3424627) (lf 127005875314855) (lf 127005875314855)) (lf 35738222026797) (lf 122609976631447)) (node (node (lf 83417800140907063963435012) (lf 16712007864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315267629) (lf 12080021511) (lf 7315267629) (lf 7315267629)) (lf 9371810785588483047582) (lf 1826911)) (node (node (lf 7969714099905612644488) (lf 3162391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 105563317338136) (lf 3691405331) (lf 3691405331)) (lf 98531217821735768159698950) (lf 7315677221)) (node (node (lf 10625473221738958618640) (lf 3473729) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 35737953558581) (lf 15033958464) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 130307900137643))) (node (node (node (lf 385041) (lf 111225898279995991730552880) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 57349) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100906021021) (lf 136904298930329)) (node (node (lf 30238650327059) (lf 2089087) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719399) (lf 15435874311) (lf 3288719399) (lf 3288719399)) (lf 106115691389105) (lf 140202833862863)) (node (node (lf 102815008776339) (lf 3522847) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 117659019165736) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 108203214782563847118569510)) (node (node (lf 2885984291) (lf 3375445) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184567) (lf 119861129461846) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353741) (lf 7584194605)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3342687) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064422427) (lf 17047486590) (lf 33539064422427) (lf 33539064422427)) (lf 981902380672499858)) (node (node (lf 1450129) (lf 958547) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 688133) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956063) (lf 121510733439179)) (node (node (lf 7896026205551422750854) (lf 3227907) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622121) (lf 12482723857) (lf 35737416622121) (lf 35737416622121)) (lf 15235326147) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3244331) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 16912908340) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 62129454243881))) (node (node (node (lf 581639) (lf 140203907735759) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3441003) (lf 56628003282983) (lf 56628003282983)) (lf 103916399583387) (lf 65426780905495)) (node (node (lf 12013756563) (lf 15168323762) (lf 12013756563) (lf 12013756563)) (node (lf 102816082649251) (lf 2064389) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117023) (lf 123709890977997)) (node (node (lf 119307280507029) (lf 3244301) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 16107044881) (lf 132504104607917) (lf 132504104607917)) (lf 13222035588) (lf 7181492323)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 61030211084331))) (node (node (node (lf 9887797121271134814212) (lf 70926084202605) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 35738221977645) (lf 999917878962176150)) (node (node (lf 99516071190675) (lf 8523833451) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 12482723847) (lf 11611234469) (lf 11611234469)) (lf 35738356260897) (lf 69825364451407)) (node (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 15033630744) (lf 12550840499) (lf 12550840499)) (lf 127008023109831) (lf 13134604257418583752772)) (node (node (lf 123705863954585) (lf 3490115) (lf 123705863954585) (lf 123705863954585)) (node (lf 35737953558553) (lf 16644571200) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 1071986469458690250))) (node (node (node (lf 1433745) (lf 132507192107185) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 139269) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139101174472877) (lf 52233044189267)) (node (node (lf 84023517438318590189256710) (lf 115457138711704186634747966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 16107044871) (lf 7449468971) (lf 7449468971)) (lf 106115557171361) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3391779) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337364) (lf 128654135607336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12175256455500821782594) (lf 128108608643239)) (node (node (lf 6644097059) (lf 3490133) (lf 6644097059) (lf 6644097059)) (node (lf 106115288703145) (lf 131955757547606) (lf 106115288703145) (lf 106115288703145)) (lf 1080987069898653840) (lf 132507057873069))))) (node (node (node (node (node (lf 286725) (lf 1135039063399416012) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3473751) (lf 15235063971) (lf 15235063971)) (node (lf 136901614280857) (lf 126458467762266) (lf 136901614280857) (lf 136901614280857)) (lf 5704933395)) (node (node (lf 1433759) (lf 132507057660081) (lf 1433759) (lf 1433759)) (node (lf 101716705222823) (lf 10201636888) (lf 101716705222823) (lf 101716705222823)) (lf 9298023808194401632412) (lf 52232909905947)) (node (node (lf 100615985504407) (lf 140203773386943) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 2064519) (lf 11879702695) (lf 11879702695)) (lf 869299194305118368) (lf 9371954918371161194702)) (node (node (lf 1946378261) (lf 3227943) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (lf 129206375243971) (lf 131407143297191))) (node (node (node (lf 172037) (lf 69826438324303) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3457381) (lf 99517145063587) (lf 99517145063587)) (node (lf 94902964506261946789871642) (lf 139653412798566) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 102762974726248130400632900)) (node (node (lf 1812127763) (lf 974899) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 14630821978) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 31338296188951) (lf 3350935) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 1187924) (lf 62126769446953) (lf 62126769446953)) (lf 15235375299) (lf 1013431976714764496)) (node (node (lf 1302559) (lf 3375413) (lf 1302559) (lf 1302559)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (lf 6241755205) (lf 7584161833))) (node (node (node (lf 2751668233) (lf 140203773485263) (lf 2751668233) (lf 2751668233)) (node (lf 88859811084653856798556166) (lf 3408241) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 855787295844221098) (lf 122610110882003)) (node (node (lf 46730922074131) (lf 8523800663) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 1187847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 88520954912905) (lf 3244303) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466419) (lf 2064529) (lf 1466419) (lf 1466419)) (lf 6912794691) (lf 15772475619)) (node (node (lf 12819095703) (lf 3522875) (lf 12819095703) (lf 12819095703)) (node (lf 105015642742935) (lf 131953878499386) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 61030076604459))) (node (node (node (lf 1417349) (lf 62129856716849) (lf 1417349) (lf 1417349)) (node (lf 8486322024707295297670) (lf 3359103) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557187757) (lf 5973401685)) (node (node (lf 810733705035423876) (lf 8255135803) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 15906250925) (lf 1106004) (lf 15906250925) (lf 15906250925)) (lf 96718788228421268288241712) (lf 123710025195735)) (node (node (lf 10404224882845128286226) (lf 3522841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388627) (lf 16912678936) (lf 12282388627) (lf 12282388627)) (lf 5436399685) (lf 13134604257418583506980)) (node (node (lf 123708011454617) (lf 3457353) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737953443865) (lf 1835092) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 1941613)))) (node (node (node (node (lf 1204357) (lf 1135039063399170220) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 3391835) (lf 12013887651) (lf 12013887651)) (node (lf 136901614182553) (lf 16913219674) (lf 136901614182553) (lf 136901614182553)) (lf 6107586627)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 101716705222821) (lf 12080685108) (lf 101716705222821) (lf 101716705222821)) (lf 35738356244527) (lf 104576584825608357357961242)) (node (node (lf 118208171532435) (lf 140203706269886) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 10201735192) (lf 12819226795) (lf 12819226795)) (lf 1597507) (lf 9371954918370892693662)) (node (node (lf 6241361941) (lf 3408169) (lf 6241361941) (lf 6241361941)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (lf 129207314800843) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 132507192090855) (lf 1220741) (lf 1220741)) (node (lf 810740302977712260) (lf 3408231) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 94905178115550791936065562) (lf 139653681234026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 102762974726246480931749908)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 15436128358) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405487) (lf 999920078253801626)) (node (node (lf 48930482233365) (lf 3514795) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751783085) (lf 14630920282) (lf 106114751783085) (lf 106114751783085)) (lf 565315) (lf 1013431976446263456)) (node (node (lf 6375596059) (lf 3506485) (lf 6375596059) (lf 6375596059)) (node (lf 93696104730989123407855638) (lf 128655075131446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832738507) (lf 136905372803241))) (node (node (node (lf 237585) (lf 9372026984762366017742) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 3539313) (lf 127004935774371) (lf 127004935774371)) (lf 855786745484361882) (lf 122610110881943)) (node (node (lf 46731190542357) (lf 7986667575) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 10201653272) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751548590) (lf 1135030266232520860)) (node (node (lf 119309428007061) (lf 3522835) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 98966247473176) (lf 3557187603) (lf 3557187603)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (node (lf 855785096552431766) (lf 12885590080) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 131407546245323))) (node (node (node (lf 1679533) (lf 111225898279995991999184944) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 3473791) (lf 57727649128487) (lf 57727649128487)) (lf 103916399665309) (lf 136904298930391)) (node (node (lf 30238650343447) (lf 16980345020) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 14630838362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691421881) (lf 123710025162959)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 102265856147496) (lf 1482805) (lf 1482805)) (lf 12101532535097922191368) (lf 108203214782563847118798918)) (node (node (lf 8265006124671490523280) (lf 3244363) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614297269) (lf 2031700) (lf 136901614297269) (lf 136901614297269)) (lf 12396716465226540220432) (lf 7315742797)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3342685) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399019) (lf 16107962480) (lf 34638710399019) (lf 34638710399019)) (lf 14430134419)) (node (node (lf 663569) (lf 974965) (lf 663569) (lf 663569)) (node (lf 128104447385737) (lf 12483338298) (lf 128104447385737) (lf 128104447385737)) (lf 35738356211743) (lf 122610379350227)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 12080783412) (lf 16040583343) (lf 16040583343)) (lf 6644392003) (lf 123710025212065)) (node (node (lf 14832345243) (lf 3522857) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 128654940913716) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398221003) (lf 860263))) (node (node (node (lf 73735) (lf 140203907735783) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 3539303) (lf 30239321546787) (lf 30239321546787)) (node (lf 105016045559963) (lf 2064632) (lf 105016045559963) (lf 105016045559963)) (lf 52232775720983)) (node (node (lf 10403111059) (lf 1859795) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 16107217008) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372703) (lf 51133398294605)) (node (node (lf 84628054252200188107210760) (lf 3227913) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 15436226662) (lf 132504104607919) (lf 132504104607919)) (lf 630853) (lf 876643)) (node (node (lf 86441664369572614550798358) (lf 3424567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015777091763) (lf 139650191573046) (lf 105015777091763) (lf 105015777091763)) (lf 15906513101) (lf 136355549880488))) (node (node (node (lf 368645) (lf 9372026984762097385646) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 3473779) (lf 100617059360931) (lf 100617059360931)) (lf 35738222026781) (lf 118211661586583)) (node (node (lf 83418980732527781374738436) (lf 16711876792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 12080701492) (lf 7315234853) (lf 7315234853)) (lf 9371806279240076607646) (lf 52232909938767)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 10201235480) (lf 3959840803) (lf 3959840803)) (lf 118211393151171) (lf 7315726405)) (node (node (lf 10625612834976808796176) (lf 3506497) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 31339772813353) (lf 126456722931776) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 131407411962027))) (node (node (node (lf 647185) (lf 111225898279994892218925104) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 1105925) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557138605) (lf 123159866687640)) (node (node (lf 47832446984211) (lf 70927023726687) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (lf 106115691389089) (lf 140202833862815)) (node (node (lf 120409073901723) (lf 3178785) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 119858042454056) (lf 31339638464533) (lf 31339638464533)) (lf 58829979623499) (lf 108203214782563297027211302)) (node (node (lf 3422855203) (lf 3391829) (lf 3422855203) (lf 3422855203)) (node (lf 101717107875993) (lf 15034138710) (lf 101717107875993) (lf 101717107875993)) (lf 1008921229322190992) (lf 13429734148749316948012)))) (node (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 3514795) (lf 3020234789) (lf 3020234789)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (lf 46734814781461)) (node (node (lf 1712273) (lf 958515) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 1089620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 34638576148527) (lf 121510733439131)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 12483436602) (lf 62125695688745) (lf 62125695688745)) (lf 13624729795) (lf 123709890961617)) (node (node (lf 12684861589) (lf 3260715) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930775) (lf 139650057355316) (lf 34638441930775) (lf 34638441930775)) (lf 6241755211) (lf 7047274537))) (node (node (node (lf 1122439) (lf 140203907735727) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 3457387) (lf 56628540153895) (lf 56628540153895)) (lf 105015911276715) (lf 103367511432038939215151174)) (node (node (lf 14161240211) (lf 958549) (lf 14161240211) (lf 14161240211)) (node (lf 129204361715875) (lf 2064517) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309487) (lf 139103322218715)) (node (node (lf 101715631349911) (lf 3260685) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 16107315312) (lf 132504104607913) (lf 132504104607913)) (lf 112163408068740) (lf 6913024067)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (lf 8707854109071898132676) (lf 59930565173323))) (node (node (node (lf 1286289) (lf 62129856946257) (lf 1286289) (lf 1286289)) (node (lf 6715398561535624495238) (lf 3449251) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738221977629) (lf 972895731106496662)) (node (node (lf 99516339626131) (lf 8523833435) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 12483354682) (lf 12684992683) (lf 12684992683)) (lf 35738356162593) (lf 69825364451359)) (node (node (lf 32437539397651) (lf 3408153) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170915) (lf 126454038577176) (lf 12148170915) (lf 12148170915)) (lf 963883583311200390) (lf 13134604257418583752740)) (node (node (lf 123708011454623) (lf 3227975) (lf 123708011454623) (lf 123708011454623)) (node (lf 31339772715033) (lf 16913006656) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 1071986469458690218))) (node (node (node (lf 1695889) (lf 132507192074449) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 1187845) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139101174472861) (lf 52233044189259)) (node (node (lf 84023517546408279781031942) (lf 115457138711704186634616894) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 16107233392) (lf 4228243495) (lf 4228243495)) (lf 106115557105825) (lf 140202699612367)) (node (node (lf 981886983818403986) (lf 3178789) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568007182266614972436) (lf 131952670539816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 6644129827) (lf 3539285) (lf 6644129827) (lf 6644129827)) (node (lf 106115288703129) (lf 16644751446) (lf 106115288703129) (lf 106115288703129)) (lf 1728595) (lf 139104127639757))))) (node (node (node (node (node (lf 548869) (lf 1135039063399415980) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 3490135) (lf 11476983971) (lf 11476983971)) (node (lf 106115288604825) (lf 128657491050586) (lf 106115288604825) (lf 106115288604825)) (lf 6107619411)) (node (node (lf 1695903) (lf 132506789224625) (lf 1695903) (lf 1695903)) (node (lf 128104984289447) (lf 11274616837) (lf 128104984289447) (lf 128104984289447)) (lf 9298023808193998979228) (lf 52232909840411)) (node (node (lf 118208171548823) (lf 17114710238) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 17046683655) (lf 12819243183) (lf 12819243183)) (lf 869299194305052832) (lf 8265145767599913156766)) (node (node (lf 4093911069) (lf 3260711) (lf 4093911069) (lf 4093911069)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (lf 129207314784459) (lf 1071984270166999238))) (node (node (node (lf 303109) (lf 69826438324271) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3506533) (lf 99517413499043) (lf 99517413499043)) (node (lf 94905178124558541550665770) (lf 131957099724906) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 102762089264516544363790356)) (node (node (lf 3422773267) (lf 1007715) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 1835013) (lf 58827831894059) (lf 58827831894059)) (lf 69823216672815) (lf 120410684874907)) (node (node (lf 48930482233367) (lf 3416479) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494582086001678942224) (lf 14362001425) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8338874188302428700867) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 3391797) (lf 2214846491) (lf 2214846491)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (lf 7315628109) (lf 136905372803303))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 3441009) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 855787295844221082) (lf 119311441748167)) (node (node (lf 46731190509587) (lf 8523800631) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 1105937) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551833775) (lf 139103322218653)) (node (node (lf 101715631349909) (lf 3260687) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691421747) (lf 17046683665) (lf 3691421747) (lf 3691421747)) (lf 5839118407) (lf 15504007363)) (node (node (lf 14966579351) (lf 3178813) (lf 14966579351) (lf 14966579351)) (node (lf 855785096552530086) (lf 16644522042) (lf 855785096552530086) (lf 855785096552530086)) (lf 6375989323) (lf 109412288176133265261609034))) (node (node (node (lf 1679493) (lf 70926084186161) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 106115557187741) (lf 48934106603545)) (node (node (lf 1237015) (lf 139104127525053) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 14362001415) (lf 12684992677) (lf 12684992677)) (lf 96718788228421268288241696) (lf 123710025195727)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 139648178307096) (lf 12550824099) (lf 12550824099)) (lf 4765294601) (lf 1892455)) (node (node (lf 7084274890716363292816) (lf 3490121) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719541) (lf 15435874388) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 7584194667)))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 3440987) (lf 15235113123) (lf 15235113123)) (node (lf 7084382990303170461848) (lf 139652607492186) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6107586579)) (node (node (lf 139273) (lf 1085498367919390896) (lf 139273) (lf 139273)) (node (lf 97318121808009) (lf 12214255621) (lf 97318121808009) (lf 97318121808009)) (lf 35738356244511) (lf 104576584825608357357895706)) (node (node (lf 118209782145171) (lf 140203706269886) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 11274616849) (lf 16040452267) (lf 16040452267)) (lf 5033730115) (lf 9371950412022486253726)) (node (node (lf 10805813403) (lf 3424553) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 119858847760436) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 1071983720075411622))) (node (node (node (lf 1351813) (lf 140203907735787) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 3424615) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 94905178124557991190806554) (lf 16644964464) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 102762974726248130400518164)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 15704342533) (lf 96218878664867) (lf 96218878664867)) (lf 106115691405471) (lf 990912328639266970)) (node (node (lf 48930482233353) (lf 3547567) (lf 48930482233353) (lf 48930482233353)) (node (lf 132503030849709) (lf 1835025) (lf 132503030849709) (lf 132503030849709)) (lf 5167947843) (lf 1013430876934635680)) (node (node (lf 4228112407) (lf 3522869) (lf 4228112407) (lf 4228112407)) (node (lf 93696104703966975552176150) (lf 131953610063926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15906480331) (lf 136355549880550))) (node (node (node (lf 368657) (lf 9372026984762366017710) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 3359091) (lf 100617059377319) (lf 100617059377319)) (lf 1548349) (lf 119311441649815)) (node (node (lf 46732801155093) (lf 136904835801273) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 11274616839) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548574) (lf 1135028616763637916)) (node (node (lf 119307817394313) (lf 3227925) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959873587) (lf 100065759117336) (lf 3959873587) (lf 3959873587)) (lf 56630687883331) (lf 1053968771877191842)) (node (node (lf 35736342749209) (lf 3408193) (lf 35736342749209) (lf 35736342749209)) (node (lf 855784546461073558) (lf 117660629778496) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449862223) (lf 131407546245291))) (node (node (node (lf 918828892453732484) (lf 111225344864161882050265136) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727112241161) (lf 3506559) (lf 57727112241161) (lf 57727112241161)) (lf 139100906021045) (lf 123709622509721)) (node (node (lf 47830836387863) (lf 139104060407996) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 1835015) (lf 1433647) (lf 1433647)) (lf 106115691421873) (lf 140202833862871)) (node (node (lf 120407060603027) (lf 3408159) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579237) (lf 105564391079976) (lf 31339638579237) (lf 31339638579237)) (lf 12101532535098593296392) (lf 108203214782563847118798886)) (node (node (lf 1335331) (lf 3178833) (lf 1335331) (lf 1335331)) (node (lf 106115288719529) (lf 2064468) (lf 106115288719529) (lf 106115288719529)) (lf 123709085573325) (lf 7315742765)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 2751766563) (lf 3277151) (lf 2751766563) (lf 2751766563)) (node (lf 34638710399003) (lf 2031840) (lf 34638710399003) (lf 34638710399003)) (lf 14698569923)) (node (node (lf 1187977) (lf 1007733) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 12885426181) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956087) (lf 122610379350219)) (node (node (lf 7896026202252887867526) (lf 3195139) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 12214255633) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97322144410151951708749891) (lf 123710025179345)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 131953475846196) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053962173263995074) (lf 7047274537))) (node (node (node (lf 188423) (lf 132507192058063) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3359083) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399648939) (lf 17047683198) (lf 103916399648939) (lf 103916399648939)) (lf 52232641470487)) (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 129204227498147) (lf 2031621) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117047) (lf 51133398294557)) (node (node (lf 84628054252200188107194376) (lf 3178765) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 15704342545) (lf 106114751766697) (lf 106114751766697)) (lf 696389) (lf 811075)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 101717107957927) (lf 105565599039546) (lf 101717107957927) (lf 101717107957927)) (lf 14832738501) (lf 1925227))) (node (node (node (lf 630789) (lf 9372022478413690945710) (lf 630789) (lf 630789)) (node (lf 127005338427555) (lf 3506547) (lf 127005338427555) (lf 127005338427555)) (lf 33539064504365) (lf 122609976533143)) (node (node (lf 83418980840616371454885892) (lf 136904768684216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315365933) (lf 12214255623) (lf 7315365933) (lf 7315365933)) (lf 1581121) (lf 69825364451415)) (node (node (lf 7969822190145161576584) (lf 3227927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 117657945423896) (lf 3959840787) (lf 3959840787)) (lf 127007486173379) (lf 7315726373)) (node (node (lf 123705863954589) (lf 3522881) (lf 123705863954589) (lf 123705863954589)) (node (lf 31339772813337) (lf 128655746220096) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 131407411765419))) (node (node (node (lf 9961593105864873607174) (lf 132507192107241) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347790445215167578120) (lf 1089543) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557138589) (lf 136354006220952)) (node (node (lf 47832447049751) (lf 69827243532351) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 15704342535) (lf 3154468903) (lf 3154468903)) (lf 106115691323553) (lf 122610245099727)) (node (node (lf 120409073868947) (lf 3211553) (lf 120409073868947) (lf 120409073868947)) (node (lf 93089501971846011145191444) (lf 15033761832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 58829979639883) (lf 131407277777123)) (node (node (lf 2886000675) (lf 3424597) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297257) (lf 126458199326806) (lf 136901614297257) (lf 136901614297257)) (lf 1080978823360118928) (lf 139104396091627)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557105701) (lf 3375461) (lf 3557105701) (lf 3557105701)) (node (lf 67624193450011) (lf 131956831289446) (lf 67624193450011) (lf 67624193450011)) (lf 51133264076869)) (node (node (lf 1543675923) (lf 1007735) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 14362001413) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638576148511) (lf 121510733373595)) (node (node (lf 18143619768341) (lf 3260675) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 12885426193) (lf 62126769446959) (lf 62126769446959)) (lf 14161600707) (lf 123709890961569)) (node (node (lf 14832345237) (lf 3309867) (lf 14832345237) (lf 14832345237)) (node (lf 31339772698647) (lf 102266795671606) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 925801))) (node (node (node (lf 1237127) (lf 140203773485287) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 3342701) (lf 56628540137507) (lf 56628540137507)) (lf 105015911276699) (lf 103367511432038939215151126)) (node (node (lf 7748434236364146507923) (lf 958517) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167055019) (lf 17046683653) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309471) (lf 123709890977949)) (node (node (lf 119307817394327) (lf 3326221) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 2031633) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13691822212) (lf 6913024035)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 101717107859607) (lf 15033909306) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 59930565173291))) (node (node (node (lf 1417361) (lf 62129856946225) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 3187075) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11658630518499585654812) (lf 999917878962077846)) (node (node (lf 99516339658901) (lf 8523833403) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 12885426183) (lf 15906218155) (lf 15906218155)) (lf 35738221944865) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 3424537) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 128653061865496) (lf 12148170899) (lf 12148170899)) (lf 1035941177349128326) (lf 13134568226422138634276)) (node (node (lf 106113677893785) (lf 3375433) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953542185) (lf 139650862661696) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 1071986469458493610))) (node (node (node (lf 1302663) (lf 132507192074417) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 1089553) (lf 97318121824421) (lf 97318121824421)) (lf 139100905971885) (lf 52233044189211)) (node (node (lf 87421443301523) (lf 115457138711704186097745982) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 2031623) (lf 7449468967) (lf 7449468967)) (lf 106115288670369) (lf 140202699612319)) (node (node (lf 981886983952621714) (lf 3227941) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568025196665124454420) (lf 16644374568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 87650737709102135901454371) (lf 3359063) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184565) (lf 16913186902) (lf 136902151184565) (lf 136902151184565)) (lf 5839167571) (lf 139104127639725))))) (node (node (node (node (node (lf 548883) (lf 1080994218401956012) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3539287) (lf 12013854883) (lf 12013854883)) (node (lf 136902151184553) (lf 131956025983066) (lf 136902151184553) (lf 136902151184553)) (lf 5839151171)) (node (node (lf 1695919) (lf 1085498367919587536) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 11275378728) (lf 128105521160359) (lf 128105521160359)) (lf 1564735) (lf 50033349713947)) (node (node (lf 118209782161559) (lf 17114710206) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 17046757502) (lf 16040468655) (lf 16040468655)) (lf 869299194036617376) (lf 9371954918371161194654)) (node (node (lf 6241394717) (lf 3309863) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (lf 120410416439491) (lf 1071984270166999206))) (node (node (node (lf 565253) (lf 69826438291535) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 3539301) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558541550665754) (lf 16644915306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 102762974726248130400632852)) (node (node (lf 5570256915) (lf 1007699) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 1835141) (lf 58827831861283) (lf 58827831861283)) (lf 69823216672799) (lf 999920078253867210)) (node (node (lf 48932092846103) (lf 3449251) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645491191824) (lf 14362484822) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1613893) (lf 1013431976714764448)) (node (node (lf 2214846487) (lf 3424565) (lf 2214846487) (lf 2214846487)) (node (lf 65424633159703) (lf 15033876534) (lf 65424633159703) (lf 65424633159703)) (lf 14027432139) (lf 132506789404841))) (node (node (node (lf 684626317392527492) (lf 140203773452495) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218610196643) (lf 3457393) (lf 96218610196643) (lf 96218610196643)) (lf 855787295844155546) (lf 119311441748119)) (node (node (lf 46732801122323) (lf 7986798679) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 1187975) (lf 1417261) (lf 1417261)) (lf 140200551833759) (lf 1135030266232520908)) (node (node (lf 119307817394325) (lf 3326223) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 17046839422) (lf 3959857203) (lf 3959857203)) (lf 6912860231) (lf 15504007331)) (node (node (lf 14966841503) (lf 3277117) (lf 14966841503) (lf 14966841503)) (node (lf 855785096552530070) (lf 16912957498) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449731147) (lf 109412288176133265261609002))) (node (node (node (lf 1417373) (lf 62129722499121) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 3408255) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472891) (lf 5973401625)) (node (node (lf 30238247673875) (lf 16980476124) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 14362402902) (lf 15906218149) (lf 15906218149)) (lf 96718788228421268019740704) (lf 140202833862875)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 98967321215016) (lf 12550824083) (lf 12550824083)) (lf 5973352457) (lf 61029942616103)) (node (node (lf 8264866511433774596240) (lf 3539273) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 101717107974313) (lf 15704342612) (lf 101717107974313) (lf 101717107974313)) (lf 7583965263) (lf 62129722712141)))) (node (node (node (node (lf 1597573) (lf 62129856929895) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3490139) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9150449853405299277976) (lf 15436873830) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14698602707)) (node (node (lf 270353) (lf 1085498367650955440) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 12214902838) (lf 128104984289445) (lf 128104984289445)) (lf 69823350956091) (lf 104576584816600607743361050)) (node (node (lf 118209782210711) (lf 70927023743041) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 11275477032) (lf 12819226791) (lf 12819226791)) (lf 6644342851) (lf 123710025212121)) (node (node (lf 10537361557) (lf 3457321) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 15033860148) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 1908841))) (node (node (node (lf 1613957) (lf 132507192090831) (lf 1613957) (lf 1613957)) (node (lf 810742502202318980) (lf 3457383) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 105016045559987) (lf 16913399920) (lf 105016045559987) (lf 105016045559987)) (lf 1761367)) (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 15704563818) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117051) (lf 999919527894007962)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 1835153) (lf 106114751783081) (lf 106114751783081)) (lf 5704818755) (lf 1859683)) (node (node (lf 6375596055) (lf 3359031) (lf 6375596055) (lf 6375596055)) (node (lf 93696104730989123407757334) (lf 16644489270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14027432133) (lf 131957033582760))) (node (node (node (lf 630801) (lf 8855513644349823500462) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 3391859) (lf 127005338443943) (lf 127005338443943)) (lf 35738222026805) (lf 122609976631495)) (node (node (lf 46732801187861) (lf 16712007896) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 11275395112) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751483038) (lf 1135030266232406172)) (node (node (lf 6789122479188201341064) (lf 3277077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 102264782405656) (lf 3691405347) (lf 3691405347)) (lf 56630687948871) (lf 7315677253)) (node (node (lf 35736342732825) (lf 3440961) (lf 35736342732825) (lf 35736342732825)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 130307900334251))) (node (node (node (lf 253969) (lf 111225898279995991998988336) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 3539327) (lf 26940786647049) (lf 26940786647049)) (lf 139100906021037) (lf 136903762043033)) (node (node (lf 47832447000599) (lf 139104060407996) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719403) (lf 1835143) (lf 3288719403) (lf 3288719403)) (lf 106115691421857) (lf 123710025162911)) (node (node (lf 120409073885339) (lf 3440927) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 11274977320) (lf 33538661834789) (lf 33538661834789)) (lf 12101532535098593280008) (lf 108203214755541699262988326)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719513) (lf 17046683732) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353743) (lf 7584194637)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 3557072931) (lf 3318163) (lf 3557072931) (lf 3557072931)) (node (lf 33539064487963) (lf 2064608) (lf 33539064487963) (lf 33539064487963)) (lf 14698569875)) (node (node (lf 1319057) (lf 958563) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 12885991488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956079) (lf 122610379350171)) (node (node (lf 7896026205551489900678) (lf 3219847) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 12215001142) (lf 1450033) (lf 1450033)) (lf 13624713411) (lf 123710025179297)) (node (node (lf 12684894365) (lf 3195179) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 16644472884) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 7584161895))) (node (node (node (lf 319495) (lf 132507192058031) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 3391851) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399648923) (lf 17047715966) (lf 103916399648923) (lf 103916399648923)) (lf 52232641372183)) (node (node (lf 14161207443) (lf 1728691) (lf 14161207443) (lf 14161207443)) (node (lf 129205167038635) (lf 2031749) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117039) (lf 1567303803656044572)) (node (node (lf 88520954929301) (lf 3195149) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 15704662122) (lf 132503030833321) (lf 132503030833321)) (lf 5704884293) (lf 811043)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 101717107957911) (lf 12482936890) (lf 101717107957911) (lf 101717107957911)) (lf 15906480325) (lf 61030211084363))) (node (node (node (lf 630829) (lf 1974385) (lf 630829) (lf 630829)) (node (lf 127005875298467) (lf 3539315) (lf 127005875298467) (lf 127005875298467)) (lf 33539064504349) (lf 999917878962176198)) (node (node (lf 86321931657363) (lf 136904768684216) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 12214919222) (lf 11879686315) (lf 11879686315)) (lf 35738356260913) (lf 52232909938719)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282405043) (lf 119856968712216) (lf 12282405043) (lf 12282405043)) (lf 127008023044291) (lf 7315431461)) (node (node (lf 106113677910169) (lf 3547567) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 129207851638955))) (node (node (node (lf 1302673) (lf 132507192107217) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 1106053) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139101174472885) (lf 1794139)) (node (node (lf 84022336846697872777953286) (lf 115457138711704186634747998) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 15704580202) (lf 4228243499) (lf 4228243499)) (lf 106115557171377) (lf 140202699612375)) (node (node (lf 837756402579759250) (lf 3277089) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025198314593337380) (lf 126455112319016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 58829979607107) (lf 128108608643271)) (node (node (lf 3422871587) (lf 3473749) (lf 3422871587) (lf 3422871587)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 1080987069898670224) (lf 132507057873101)))) (node (node (node (node (lf 1089541) (lf 61030076833871) (lf 1089541) (lf 1089541)) (node (lf 3557138469) (lf 3391845) (lf 3557138469) (lf 3557138469)) (node (lf 32439015923739) (lf 16644882534) (lf 32439015923739) (lf 32439015923739)) (lf 51133264076821)) (node (node (lf 1812111379) (lf 974947) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 14362386518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216705591) (lf 122610245066955)) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 12886089792) (lf 35737416605737) (lf 35737416605737)) (lf 15235342531) (lf 123709890896033)) (node (node (lf 14832607389) (lf 3178801) (lf 14832607389) (lf 14832607389)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (lf 6241787981) (lf 7584161833))) (node (node (node (lf 1368199) (lf 131407411994831) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3285391) (lf 56628540203047) (lf 56628540203047)) (lf 105015911211163) (lf 103367511405016791359471638)) (node (node (lf 1220629) (lf 7852433461) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 17046741118) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866551) (lf 139103053766861)) (node (node (lf 119307280507017) (lf 3162383) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855234388183685070992) (lf 2031761) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1630279) (lf 7181459523)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 105015642841255) (lf 126456320278586) (lf 105015642841255) (lf 105015642841255)) (lf 5436465223) (lf 61030076801099))) (node (node (node (lf 1679505) (lf 70926084202577) (lf 1679505) (lf 1679505)) (node (lf 8486322021408760414342) (lf 3219847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11658617006051033448476) (lf 999917328870719638)) (node (node (lf 702645114753925252) (lf 8255266907) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686309) (lf 12886007872) (lf 11879686309) (lf 11879686309)) (lf 70922862567457) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 3473689) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 131951596797976) (lf 12550856883) (lf 12550856883)) (lf 1035945575395639430) (lf 13134604255219157598244)) (node (node (lf 123705863938201) (lf 3408201) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953542169) (lf 14362001492) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 1062978719843958954))) (node (node (node (lf 1433735) (lf 132507057856721) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 1187973) (lf 101716168335525) (lf 101716168335525)) (lf 139100905971869) (lf 51133398212635)) (node (node (lf 100615582834835) (lf 115457138711701987074490430) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 2031751) (lf 7449600047) (lf 7449600047)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 1286173) (lf 3162407) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593222676) (lf 16912810024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 11208532131) (lf 3408215) (lf 11208532131) (lf 11208532131)) (node (lf 101716973658265) (lf 139652339056726) (lf 101716973658265) (lf 101716973658265)) (lf 6107603027) (lf 139104396091597))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d62ef8cb4997b0afc3f04cbb8e661f943e34cb984961ea43c44cb794ca28d265ac313011132ce2c682bf003932c62d68c4785ba01b23e9cc17188e1f4c4754c758462083a3e9ccb118ea311c3e98c1111b2306460b88df18022cbc5778aa708e211bc0368cb30d5615f462d890c99671f4c6088cb118ea236460c8433121932c63e98c1111be300446c8c1915de2cbc63984c118ea241a650c80f181d31f62d686ac98eb1f4c60888d918322bbc59788df180231d46398849181e20ec6098c17188e239c3c887e30dee2fcc368880d182a3284497854918f932866508be2995f0f443c888a5113a0c8c11d821d0eda32b61398a29195729944c44c75988e1f4c60888d91832305c46f8c01165e2bbc63a8c5b0bb61aac21988ea995316b44734ca5916e10dc3544c758fa6304446c8c74988f1f4c60888d91832305c46f8c01165e2bbc55386bf0d8201b42378c4718b62424639869718db0abc2234c5b898613040444c47988e0d9c5778aa706ca007445b87d31822237c60088d918321bec2c386af087a2422623c7d31822305c46f8c010d7e2cbc55386c100da11bc623844305ba23a2623cc5b0fa6304460b88df18021afc5978aa70d8201b423788d918322bbc25784c3097e13045e88089174e31cc63684490d3605d42438aef154e329400e8c47181e329e3a388b8988f236460c8c9d18261e4446c8c19193a304c3f28c46993b20e44824c478b7a305c46f8c010d7e2cbc55386c100da2f8c46c8c191152229444e8895120a20342ef8839182623a464e82e70a5e311c3ac8a1d125e26bc51483ab0ed603942a6865f17e532962de8487182e237c60086bf165e2a9c360806d17c6236460c850b120a203442385df1072303c6098c9d91d21f8c1738791193a311e1e783d1188d3276454889d165a2bb45528c9d194224bc4d783ab01ca197c5f98ca381ea03cc6374ca1914a225450e8c8a993f2d640668b8e993b22a4452889d19370ea43b68c99936a32065248a2e98df08f411f8c45988a0022636c2b3087e31bc3574c5b8fa6304460b88df18021afc5978aa70d8201b423788d918322bbc34a869d0892111415784c30112176c48247d38fa6326460c47d3982e1f4c62d82bd057e0adc5978aef154e236c6368c010b1a162c2c28c6f003a0224036817506ce1b046404c9998b61f4c3ea82bd165e2bbc64c84c3011217644824c9998b61f4c3ea8906990311140e386a898e305d435447d398b60afc452889515de2a9c3e98c71116631045f98c1719021f643f187f518262f8c29a879d0eb2288c49489f71922325e35888ea992b24a45114c9381de0eaa648c8a7112a14d43318622991f08ec1d44c8b8a6a1d62644cc7f13f931c660b87d311d631c45978aa7032631443e988e89903316c3e98c8b182d31c63e98c5b057e0adc6388c0111b6306460b8c8919163202646c90719171f344744c898f9e23a2640c907087622e2638cb2f15de2a9c3568c1718e21b0403647d38fa6305a639c6fd0df602223e9cc731832316c2188435057e2cbc5538c79190222e43e98906990f1d0c45c4c85922a0022640caef154e22cc62087d917e6203441e8c0f11ce242435886d117c6320460a4c83924a27cc3134c81914e22542a485350cc631f43118c7f925e27c263ec8a7114a22744fe8a290c761dac3308c7b8f1e233a62bc009043e315a639cc5b08720afc15b8b2f15de2a9c46d8c17180211c40368c718d7e1ab4637c6170c2a007262dcb2f154e316c63788b3116a11246388c731832236c60b8c0108e211bc3568c778d7e01b2639cc7118b631bc45a844908962cbc5778aa7098631a463d87dc98e3316c63788b50892112c5978aef154e31b460c84c3098202242bf8c7298df316c5978aef154e31bc60c8c7718d21f8463e8449088e0d941b38c71003931f65778b2f18de306463b8c690fb62a9c63d4c7798de306462d8b2f15de2a9c261844708960d941b3801d18ee1f7c63dcc1718f311c46284c77965e2a9c2c18c73982e11c4237806c98df316c5978aef154e236c60b8c0118de1634636844906ca0d9c00e4c6d982e11c46364c6f8fbe314423886c1089222dc3564c638fb61f8417485ad00d9316e62d8191165e2a9c6318c6e98b72cbc5538c5b02d6305c635cc5111d1316e5538aef18b60d9421e801d18d6300463988db038231d64848c1898d72cbc553816f18c6317262dcaa715de316c5978443037e31ac3ed87e10b5a31c400e8c7302de162c036808905ce0c3c1074c7382f2064c4758c1698e32cbc577858d0b12300404488db09823062635c1bf165e2bbc55383130112210c2ed8c1918d6236c60b8c0102de3142637cc1718d62cbc553819108de01b42d588e7182d31b65978aa711b6305c600846f0b0a01b2635cb2f15de2a9c3ef87dd0e921d2c00e817502e2300446d8c1918d32114421808898cf2504632c059126f245c49b4c6398a2305a630c80f0ed9317e48980c7122324440044c5d8e9216343ef4c5b8e921d2c00e4c598012315e02c891114ba24d262aca65135d314e514876a98a31ff43fd806c989f0d642308444987b22d461e4c4d918a127c47c4c4b918e1daa624c5870a49311e1c78b8e988b01d448a8a5f1281310e4a0807498831844309801c987f041c32d4c3d84a21e2261dc223072530e660f87911859) (ReplayFast.packedGroup 6 0x3bc001878f151a2a1455a84df87ea2342001ca8d0c5e2a1411881cb02b2046c53d8a73004a008c55a83f519ba0f241e58a89068622dc1af84df090e2a4448d8375134a24944ef89831552000c46e88e111c62af45568aa1098a31cc2c686ae9307009c01087a9187a14fc2b5491b94f6007c226844f15722a5446988e911d614242dc833500da1b14339400380a229e40128023000600045388375134624bc4dd89fd084a0bd412089811306245c48d8967128605946778074935b24b44d643a7874e2a7467b8ab49a6b101c19d829c99ef1e3c67b49858e0220ec044491f88f201b21d3c005150a08c409181a901ca014453c8003000229c41d38a8d01f625444a989571226245c48f897312ce26140b181650482238c17d82f51a5e2a241a38d09134624bc4dd8425089e074a697c35707ce0f221d3ca9d000a2a1409280e5004e009401183a3074e2ad467b87a915521cc45528d2f112a229c6934d338c5234c649589f89a5f19ac69588bd151234b620088d29a57009c01280210ebe287450f892f124a29344ef88b10ad617ec694c53f0cb5349e54c8d258ebe348e3148d21944629244fb4d1f8c520dec68ec9f91a37286c4d54d19880e234268bc9df1a2b29844f94d139a162772688c40111a9343e64a89a89a1b19ac4674d0b94ca298a67eca5b148933b637b865e99d3151c3b54c478e621d7a4edc8eb089223a436285b9188d137e539801f06c60d8400e44dd94b2260a002c7a100090dfe1f888d084d7337c468400584d608c40928123035203940288a79004a008c010800114e200140778a8d156a337454484dd04f626244c5892f124a298c4d289db1522058c1af8d0b12ce0f241e685bd122e0fc424384bf12822a5455e807505fa0dd446184df11f22254454837a86eb0dd444d837e93b733746848a8889bb2a34118805114f2000c0008a7105e2276c44e8cfd048a137403a8941122e259c0b188e302c9276e1188a8d19d20bc466e8a8900a200940118003000229c467688931146231c1bd82451346260449789171376259c0b189db084933b61188a8d19d20bc466e8a8900a229e4001800114e233f412284dd00ea250448b896702c60d1c4ed8ced084a339e49789ba89bb337454485bd1a1a2a5426e8d0b15220d1c6738ced114a229c49789fd145233aa685c35f1a160f32673c5bd1a1a2a5426e84db19ba2a241a38ced14ca339a67ec0510002260448b896702c605944718cfc9a1b29ec53983f1079612cc25880889a1729ec53984bd09760222002c26b0462048c0d480e500a20094010800114e2001454680fb12a6245c4b3816302ca238c55a8cdd151234244d28925131633f413d4d09868e0094011837b117e2a62683c3f111a533f61188cdd15120d1c4ed8ced125e339c674c48709b60f2c1f88a9493b70c5c0e589da99cf0c5c0e589bb084a276e22684dd152a0fc4284400584d6049409181a914f2009c010800514e20e8c1d2823b046e33a455a89db112a229467e892513be339a67ec027004a333e50f875e93b70c5c54e8aa90396014453c8027004a008c0108005000229c466780751282250c48b891b12ce276c0b185510ad627744ef892f124a26ec4d28cfd0849333e18b81cb004a008c66789dd13be24bc49289bb134a341c212837515222a2466d8a9508c20ff42844d07862e072c012802319fb113426e8a950a12337e1fe8ccd9512108645e837a883f15ac20cc92b13c909ae11882f504d6108411d879b151a06a46668419083e048c0728cde99d7153c31d85cd0ed5108613581a905ea33342108419083e08c4092812301ca014453c8027004a008c001800114e22aa467e8a8d048a26044c18985122e246c48f89671286255c0b2807501f61b4c3028cdf0f1e2ad466e8a8906ea268c4d5892f125627f452689f919d6224c682c6291531340e31d8d01920233fe5008a5b14d1337e0128023004209ec4c58925134a337a67ec125024603bc3d08ce899f72a5467cc3fd11a133de4678cf58cd62a92679c6ef0e5533a653c8027004a00840028a7104f6264449589e519cf333c2b580750aa2250c66aca5913b509ae0d482f5199a106420f8231024a048c0728027004a008c010826b19aa2a346748a9d19ce2ad466e8a8906ea269449289df19e315242b54cef918e1814369854f0c7533b601280231346337e1ba8cdf1511339e54682f5046229e40128023000629c41228ce7130533ae31d853f0f121cbc45e88b099d32a3417a823101ca29e40128023000229c431780fb12aa339e48d894300ea2ad466e8a8906ea269449289df199d33560d482f504d6049409180ef0476335455a4ce58bfe18a2671c833111d335654e8aa9062e333420c841f039629e40138025004600840028a7119c601d44a1891b13b6154466a856a99c70c5c0e580250046333c66ac9df124a26941ba8cd51511333e0138021199d335666d8cd499c311dc2844cdf956a33761ab83eb0791336e1918aa5156233663358cd78f4a233a66aca9507fa1424669c4771571334623b88e8999f15ac2df856e999b014c02880030002058c154896b92d6266e51f899a999729945144cc99176331e29a875e998b1cc43ad4cc38ce2234a660c8df0bfe22c2654c5ab195104761a28a6314d224bc49389a3139626cc1bc84e5023a0eaa65fc2ef0551)) (q (ReplayFast.packedGroup 6 0x33741f5823111a21e3c67b49db82b22ae455289db152229c4544844f00a529c666e82311a9e33ea4edc35f13b611342368053151126166b9898a92cf177c44743a38dfe03ee423890480a700940118021026a0dd41ce895a80a3241c4c2890880032ad402881a9000229c4029839901f6254c48b896702c62a740018d05074627161e78d4292cb0c3c04443a598fe298a1d1c023004204d44ad8925134a34245448cf51a990e6e3cd875e84d722fc6604127873a2732029ca9d000606a45468ccd152a049c1cd83a507422ad454a802500460084029813512b6257c4928929134a263c135878f04ee2a142038d4280a72a5401280230cc20e7c54483a3131624944d28375082a014c028800102c62594489845d938a11721d1c661004a00845528d0d11a61e3c2038d56873f0ff4469439d94c22692093c003004600841cf8127073a0e8c682813512b624944d28cde84d70094011826a99bf337c55a4d4b8c52352c2fd8aa11af31b8c32c4cdf99ea00940118cdf11a5351e68588f8873f009c0118021112622841cf8d051a8304d46a3895a824f000c0938d41079e350c55a4d7793be35ce5308a1e9a83009c0118021026a25644ad892f124a26bc4f98d40824f19840938d73156935d6400806c9ae7009401088d3119e0ff4203878f15122a141a28277075235c662a898892c3286c4b04d6f935e359653289ca999b2a746668d058cd22a62666ca8d07b2000c0118021026a25644ad892f124a26bc4f98d65199a2a3401380231ade224c4508d049adf121c01380231a830ea444d8d409adb23ec2e688f89ad71ac4316c44d11d5189631288990c5935964ac892f135e333455c81591aca2af4462849507520d0c1a2834d151204945484ccd87462ad467a8ccc9ad3297c4b34ccd92be24a44c7895b124a2694012802311a6233c6b38a85080233326b3c78f004a008411d827b15520c8c3d28ab09acb24243768aa49ac715ac2a48d55155135861f888d1003e11dc1ab8cdd071e14240ff828105be08a26afc58d0d5935763d2825c9ab7206447b4cdb88ee0f9428142718676141a092c46d0889048e1af83c68007353c552827101de2a3400181250246056455a8cdb157135666a28a989aaf09dc5424d45804e008c6594cdb81ca00940118cdb19f62a241bd837506860d1c2268a9113b729ec00f89da99f7009c0128023004233741f588d10f1e2a642fe862913e624944c589df19ef09dc2b58a850a9209445544cdb804e008c4d5892b13f22a64659c5fd0c5131ee1ab83eb078d31a64d48277128324a44c7441d9162268c5328a4c84e3072c0d4815901ca29ec539805114f2007c0008a71153a09c463d8487083a2a440b18967122e25044a980fb19b62a546348abd11b623642528ab915422ab403a84670c1e16f4222844706ce0af465980890df21aba66dcc7b19ee2ad263dc271000604940918c7b1549323637a858b0d5d31a66348aa111c6237c5488ab9155a119c646844698f722a4453889d112a2a740d4815900a2009c011800114e231ec55e899f153218a44f8892f135e0ea454680fb097e254c548891711c6259c0b24c7b91b62ae4550860f0d761b8c354499f8dda2422138c1cb18f6121c1388ab519ee2a5466d83fd19a6140a138cc7b090e2a740928123035203940288025004600045388ab519ee2a541388a8d01f60fc44c18953078e2a2448b834306f6259c4d58d5702c909c654a84870006049409181a902b20394029805114f20094011802100020e8467d8aa91a8a2af424f84a51522058c62789651512244c1bd899f134a24944c58d55150a09c413b87a3064d35160e58025004631a45508d55150a3514544837b1356355e49589f91a962a626a2cd451316249454c89f31a9535563d48d1899f7014453c800119f62af424f816312ca244c4b981d299f71d9467d4cf7953a072c0728a7b14e62a946aa8abd19ee34da6aac1a900a20004538848f092a058c07d896714be254a6a9c833120d35462ab865e98d329ec539860f0dee1aa4357865f0392243428d85ab0bae31a42c84c7b98f6353e45d8a989a93342c4d14cdb917a2a2263dca9d156a000c092812303520394028800114e2336c54680fb12a6245c4b381631a922a145528025004600843358d4d15120d1c1bd89a5124a262c63d82769a9b0fac4694cab9956298a6a5c027004633926a4c3f51a872a9469ec66b11a533ee0e58a731a6e2a9266dc1cb14f6336c46288c9157a2aa45528cf78cd61bb4395865d0e4e17442d888cf0f4a17d266dcd3d151233dc5428d43155233ec1d488ad115e336c54a83fd1a921e3c4684d49804e00940108277131624946674cdb804e0094011802119b609c44c58d47924a27cc6824cfb804a00844d7892f131233ea6a2c025004233ee138827719b61e3c67d4d438f36009c0128023004209dc4c4898b125e24944d789f3075235064578d0499ef34f45448cf7155234fe3d48d2a9a7b0094011834506f60ea469dcc55134534ae20088d099ef2a943b281cb14e6009c012866b1a6e2af469588ad068a2a246888cf70f562ac43af8813143e1db469cc925145534ae67b87311a5534de33586ed0e56196432e85d10c2215724ddc6d10cb1260e1ab83e5078d246e3768658874f0cec2844005901a1e1a001c0e50352048c0928005074e) (ReplayFast.packedGroup 6 0x2646718d9f111e22445a3880d0fc6236446284950f8a22c41d485710bf626cc4938a6912021b443408b2b165e1aec3534df18c7e15940984c85839e0324097491594be245248bc9170a5e3212633cc6700e9379e07783ac9bcb2cdc3998de716761f946f28def91762c8a6f2c791143e37926f6c3450755379e1088de70132025445e8b3f16261eac200829e9bcf026c04c87931bce1f8c44887ab167d37ae1a18345068e2c5c58d84bf079a192c4844de981920de2659c0cd1965379e50f8b370e6637963ac8de38a6a2c8a6f0c44f09c9377e5618a7b01160ea41d781f306a203ac6224ddd818231ba671c09b0132338a6edc251079924d649a80589bb31b443944dd7843a33226eac5fd019a189a6e9c0cd1227348c3ac4911922624426e8c5490c75373e4488b3a9b9b03341bc4dcb8a6a1d646908622991b183c6464dc9917214846d9869911cd371e15182a70d161a240ae81610aee15cc62c4dc5913e224c10e8dbf1b87343c3ad4dc1921e123c47e4dbf9146224c6dec0cd043a0f841bd453b8a2e16a429d4dbb816a04426dcc2510539247e23d891e9b6f20dc12a87869b6b078436287269b6732a42c74db1920a242425c8cb49b0b15646c24daf8b7201b436288089b5b18442ab8dab0f0a197c41b8835021e02226d5c01b0aae1e143c4883704b536563ce8d949b5320dc4474da7812e026c5938b2f0cd61caa6d2c79117e9368e6d1883910660224567879b15e5368e58787a30f362cec4198b329b4300f4020865f15cd367e02e805f013620244484d9d9b3220043ff8c7700da366e23d88ea9b33239c474847918ed365e1f08043026936563d08b7a9b271e4c3d08b769b2306dc0e1850498ef1b0463b4a35925e28d452687c50d0222c26c7c4b51211363623b83909b171e9c4484d75833216e46ba4d898662223a6c3c2490791278e52489e29b0b20d43c24d8384621e326c0c257079135f639782310f0d356620188d09a871d0c3c24001956a350c0008a811ab233d26abc3cf11a1353e33788d49a872ad46ab8a89117a00045408d57151235f454e8d431a9d35663388aa49a87009401183f70812102c5468a95150a0d141bd89a513562494495898b13f2350c46786611ab135fe41689049afb0004540866f11a60004540866f1aae2a24012802307ee10242058a8d152a2a141a2837b134a24944c588cf1a870094010878f1a8535ee5328a1c9af3231424a88fa9acf33fc31d4a0194b628026b1cc890c75358653289fc9aaf000454084031a9f330c5524d4b8806234a6a1cd6704ed350620188d49a1319bc4694d05864609ea678cccb1439333e3c787a5082a2aa2000c001156929c62f685ba928f11fc23e8946931f15243b543a787f20e9a4a3c7ff00d9248e1ac8461071d1d8e50c841f80ea248c4a34001800203bc5468d0501ca29c41e7841f152a1d8c54483e1150a009c01288d1131e35543c789df1552249439888bd199d1d8e072800101de2a3453883cf1a0a107c54a8763125e234c514801f18f633741ab84b5157a34245528ab908ee35841c7871d03fe33c2669ca2914ca2772538c00101de2a340728d05004a008c54c8a71151222fc6a289f713f224a44958a2313560dd41bd844d115a2ae4013802511d21f8c3b0400181ca2a740008aa50cd6334c55e88db154227163078d7880032a744e2800099eb0f3c4694001953a33d40004003915e18a2000c0e5000234140018a9c99a729ec53986ed0cba233c4848905196a1dec0dc8d3680072a6455288cf0f1e000c45d8cd28007009c011802113e227cc49789251412256c4ef81350ad615bc0e5853f0bca197432d872d0da21b8c2fd86b10005349e460882711ed344e2b8868e99a7009c0118d4a999b05d42254c4788ee23aa4c9c92d1325263652d898c8843342c50e40038d162a82000cab51a0a00040018421114e229444a8027004a008c1e788d10f1e349a210c8a7112a009c01180211a81105e33088ce8003000455a4415804e009462340538ffe35d2000c0030002199c0778a8d01ca105c2438c7b1512108454a83f102460f2c548841511a2014c1f08763150a24bc1288a2919991086243815907be014c226841515220d7c2224417800203bc54680030cce039420b83cf08422af420f8a95096a1d8c63d83cb125e2a2451483e111a22a143d48ccd999a231c554441f879e009c01083df07c62a245428cdd04a22344554878f118e33342a4841f146110860728003000203bc5468667082e0f3c2108a950ec624bc5148cd315120f845428d09918623446aa878f0f562aa4558854919f7204c67bc7310ed5334e46180e5003e0d5c66e8c7b1a9a12c44688ccd19a62aa412b8aa51572358423b871d071e33c647782e70451334e539876504ba07fc669838e999b1e3c1188251155215244edc7310edd1d8e1e789dd0ec62a241f08a85131e23423b1ca1d13ba262401380250042337411888d10f1e263c542827513b62aa43d28ab10ade219c3aec75d112e1d8a4edc027004233c24c7c78f004e00846b1442191860f3c013802107be0f8c5448a8519ba09444688aa90f1e1eac5588549121e204c2b58d1311f1105e0108023026a257c494898f13c63334544805312b624944d2802513b62a541f881231522105c21041238952048a66fc2510f0d333601380250042))) (q (q (ReplayFast.packedGroup 6 0x238c3ef8b371b8e1d4c44d8425167e122472e475391c627fc4928a4f146e27f44978a1d13e2188c3998cc10f8e0d4c3a987ed1b3d39863328907089a17f47288b131cb6397e4658b3f1cbb0fac58b4e5b8c7a03bc58b8e599a9a2cfa728c6650bfa22fc0668dfb1a3a394272bc07700b602ec0bc4e5591a62cfa729c0ef0c79394603c805d079e0de445183470c762c6c22582c3107a393e2a48b329c9b01dc56380b70225392e04b809500ee2b1c7238e4502a2055c05b81191c930fdc59f4e479a962cfa721cb23164e17f43688e4316162cfc04b809500ee2b1c4698df507ee39140a880b70231391602d8a7f01620382721c05d00b6199459f88d31bea13ac5898481117e033425f8dfb162e39064f888cb01de24bc4fe863c9c5b38b41bc4e3f8036005c349805f00b61b2437686189beb234c275807900ee11b46a684c89b9f026c04c882d19c71fd44464639966e1ccc09086391b9e1d6c50e892f14520e8404d80991bea338c4478b33101a263a71ec32310d50e8631c8e0902422cdc39986610136025c5a388d911862cbc3388b0b164603342fe853519922c4c50e8a23125e24a44fe8a4d14c627dc45886230d620e8459d88111bb23896461863d1202039407784871c490e86461809b0132025c4478729101a1b44480863d090e0e840728e2598f62c5a31ccb431c4a2d1c4618121166e1ccc330805f00ba2c8c2fe853519922874511892f125228a44fb86390c46201c71dc6b111cd38967128b429c6f1b9c3944e2582422cdc3998e2519922c8a712c661143a24bc71b87a5166638942fe8b229c6f288c49489f70cc2017c02e880711ce1ac471b8b229c7317f43114e378bfa38d629a86229c67080c45c4e319a760eaa717c099012a0fd46dc4e2d9ac2268a715c81111ed38a630b81769c4f10843ad4e09966e19840908e09164538962a48df5166e1ccc4fe8a290c761dac710c6d11c3f20344824e1d87e22c5a707c3f50791382639985fd0a6a18a44fb892914461d84664878f1b9d37ee2fe86268c731e3c3d28639166537e612b878c9ba7095c3c44d5d9a42189263fc6bb11d527562c886ae925b1d3445c4927925a275231cc54904df20743b54121966e1ccc1088927124a256c4c589b1139a28ac59f86391bf231fc6e98b0f043a2c4c09083591bf60e3a090c7330422374c587821d16262c7c330809b01322c6c70f80bf1c3a2c9c0908b0b02722c8c45d85fd0a6a1e8431489f113ee24bc4948a4d144637943ac8b170fc61f9466e8b3b04622234468880d0efa383a090cb1f161e2c6c70f80bf1c3a2c9c108866100f22b1c02d8a7f02360f8c7128e0901ca03bc1c78b17089a33741e38231090e23443c7826f024209e419180df1676005c6ae426f87c604d413784e09c3f084404b809507260d0c1ab8b1707ae12241d580e5029e2c2c7048e1e98ff37e458f8639167e249c49289b1166e0f3c63f8b1307d6100c58b8b0b1c422c6c244834d075603bc70f4e21967e2cdc4938925136218e46fc8b1f18fe2c4c2018b0b07d62c5c2008b0f079e256c10883591c422c9c0778e25017e37ec1ca4e258cc2010c0984e219c3a2cfa63fc8cd079e084439986610132025445e821d161e0fd42058299162e2c2c1188345075a0ea40778487092a2c9c5a38de31646242406686f7165617fc135862918fe29326fccb3f1bf2101c1fe8b0f043a2c4a6fccb3704221ccc493892514562cfc31c8dd3161e08745898099012e37e42844e1b869a0eaa6e9c099012a0a5414f82310f1e1eac3d48b3b18c22cca31ccb3f0422026404b80950c722c7c6e98b13043a2c3c203829f0f52141c59988c111922d1c25a8b169ba70ff46e98b270cde37f46fcc4771685374e04c80971196230c58b8b47096a141a31cce1b167e249c49289df12b6084459b87331c422cec3f28df91ba618e45874e2387d60d5c1c74dd39142224c3308099012a0a7c200840b16262c2c6f18dd3164537e631c8b0f0f522ccc4638e1e8c73086c10a8661165e19ac3388b2716462c2c29a80430ad615bc70586390bd237e41f181309c432cfc6fa8e1f964e38763358b2e9c372cfc1088099012a1e3c3ce8b3b0f421e4c5878b33053e338c1fa8b471c33231458b4e178a921dba70ac487093e14142338b1a9c2720743b64e1187ca1422707c76d1665383629987589c1714ac2a0856a9c130d0c1ab8b1701de381e24483aa9b3f38046cf86270a5e37e2493c927167d38163be83cc9c0708ec3b74e018e661fac29b87589bfb016c53f838f072e0d7406f4d9f8e661d6431286230fd63802493c927161e087458982150436293c50f89f304222cdc39986611bc637f46cf8b270cde2c2c59187a111761d643f187eb1686239c35886250c4638063008df89b3f198459b8d9f164537fe3d288d092b326bc53289589b3f1ccc45d85fd1b3e18a405f83929bfb2cdc39988cd1b9e37bc3d087589b9f026c04c87e30fca373a6fdc46d1685367e1ab8d9f11962c5a6fccac314f6022c06180cb18b137de104825c9beb230c4638b47166637ce3d28ce29bcb23841a688b09b3f0d0c1ac88b111c22c6a67eccfd12b9249e1088b370e66026404a8de516662cfc3d48299053e08c412883cf080e100458b8b1f162622f41a2892716761f946f188bd143e1e743ac4927949e28dc59b87330136) (ReplayFast.packedGroup 6 0x291e5248a469d330d6445c4e9786ba22e2712c58f0fbd27f604589fd1b4e2cfa6fec9f91a37346c1bc4a63891e23e24fecb2f0cc22cac045805d00b629fc02f86b10c0a2cfc3388b230d9a2c2c45d85350c4627c44fb8a65149227f45048a2914c6288c74b8b4711b6230c36a863b15861a2453d853f162e15c45998e091c9a2cec3ce83a10e861e143c688cd0f52095c58782290fb21f8c472875d043a37f45894e098cc22b0c58b88c31176026404b880d11ee2404712848716260334704882b1676243c73d8b1e9d2f22ec482880d1d2e2ccc4638549125633da74bc833107a2cec59b81210f3a3a563f28e889d27204c2a48d679ace23da748c0ef07b22b0c24a8e490755338604c809707fa3382747c01700361862746cc5513e13a2e22688e89d131ccc3ad4e878756328c1d44943928601d2742c7930ed53a0e406888c9d0337241d54e7f803205d44ea4441916e163462e84410d5d39f604c8097096a39ee1f885069cf322a41d44e77902623da73ac8691ce7298c738ca65148139be42987d89cdb0d642224e6b87ee0552734ca1f1989399e4078e658e721daa694c0e51a51398e3d788ce9cc30d141bb4e5f889a1f8c47449af935e28a41d4876d1cbb121c40689069cb7391445c4d7b917a087466247bf9af626ba045c05f00b6022c3df86ed0dee1b223dfc7bf165d396610e875e9caf19bc6a54e4d813602643d2888e9c572364715492f8fc61d62494c0cd06f5249611d876c8f7f2d1c726808b16461b44358870f0dc62cac2ff88db167e234c46787bf166624945898929161e102c3d5840707ea2c2c59d8b1f162e0334334890f0a6a18941d28d7892532ccc39888bf11821e3c10e853519922874511892f125229344fb88b10c560d140668b1707ee2c2a729c8570f5d38fe11d88b10eda34e669c8a4e9c33243c24a8d791bbf0ea46e4ca691367296c4d94925879e35346a5839f08022c5c5858b1f161e08ec24a88c10f1e236c2ff88bb0e6214d433480430c4627c44f98a65124a26bc5048a2913161a243b6876f04ee171c41485431bbd35965348d5d94b628b23dfc8cf0f1e234c46d85ff00f62b1c53f87a50f522cec5878d5d0fc61f9459b87430f7e0d0c45c8dc918821f7c15f8b1b068e0d345898d4d162d1efe2ff88db11a6233c3c787a516761ea45878d5d0fc623a422688bb079e1efc4d28b131a9a38646b249a5917608741bb8d0f19911efe3f188cf0f1e234c1e7889f0ea223a42268d6516260ddc4d189a5125e24943df898b121e219413d8b1f008638fa6b2cd4d073e2c5c58f8495121e0c8c2718d650f7d357645d8535079e357458f890f0646394c10e8b131a9a352c58b8b0b1af219a45368e559a62188a729c8bb0a6a1d7450f8a23124a24a44c58a4313ee09ec43985670c45357629a83fd08122c4c585821d019a19a46ae875c9ca3041c1f781548f7f236c5048a4d14c61a2445888f70ae21cbc3df880d0fb22cda727c7430fb13936045805f00b61b3c37186cc9c97053c3394e49940a286c4db408b81162cba723c14b028202f2722c01700321d32721c9ff14c2293a71fc409161536fe06683eb162529ee46385fd0a9214d431d8c890c4524ae3c787910f2a234459d8b0f1b9e102c2008e0916160334589408b8e1e2cfc469808b164e2c8c36886b1012e02541e78a7b162636fc585815107ee102c05f8b17161e0d1459188bf164e08741bd89ab125627e43318dfa9c0b358c6fd4dbf94f62c4c45f83cf0bfa19940668dfb13e227cc4fc892f124a24ac4fe898b13562b0c58b83f107ea2c7c58788cf1c0a36fc31d4e058f1e152459987a51676367e021821d1a092b0e4658e5294f717f46a68e5f08062c5c58580ef0cca18f44fe892f13e21a4e45d8e34816b0c8c13c408b967e2c8c35886d10d262c4c45f80e501162c9c2fe8077158e02d458581170226199406683631bf627c449789fd0c7a230c4638b471666233c45c88d30eea0eec48340b59626025c04a805b14fe02d407f83f701c2055a05ac0e516462c9c2fe8097012a01dc5638b170232232c1a28017015602cc05a8157079e102c2048b0f163e29ec4db892b140a198c31e4a7b80f201741d683ab0476121c24a848916662d1c58d8907089620f41614693812e025403b8ac70d262cfc6a681170806055a349c077158e02ac72c811881172c9c358807b00ee2b1c02f805b0d261c343648e3f0e1e395c0458a7b016e04647268e47012e02547228e4902ad29ee6f78b23012e025453d8665158529ee04b809514f62b0e58581511c8e391253dcb23116e395453d8dfb017e0334589839500ba29fc1148401167d29ee59188b71caa1b444f8892f13fa367c4818ac314f6033472f8b129b3f27c449789fd0bfa026404b89070a0a111458f8b1b1b3e396c589844f1ca1367e46588c7167e2c5c5998e05119d2b0e4fc892b135627c449789fd079e1b444818a7b1146232c72f8b3f162e2c4c1f884bf06f22c7c2278b1a94f722cc59185fd0c7a18ec077853f162e0ee43c68e4e81171a4c72b805f00b61b2438786cd00ee01ec3868e3f165622dc4598b23164e1b4435888e51c86392c5858e550cca241c406807b1b9239844fe892f13e2022c5898753917e3752045c9ff124a282c4de8665089a17f45618a7b011601e402e847708da397c58f8b1b0582)) (q (ReplayFast.packedGroup 6 0x288e68d8deb14463c1c77b8da3007a00fc25f8ec89e0f20ec6eec4c1120d368e45e8de51e163bda511c8bd1a3637ac7838c731b461984337866b11d623a43d586b10b7223442f983cf080e0fd47818a229a371bfc64e4a239e0a3c2c778836b0112068c3808909120a070c4068ea90bf6377451185350f26188c5df8b5b17a627e4066844f1a3537767828bb717962f845908ae115322f945d08b53089e238c4648ddd1161288e77885350eb2288c52489f70c4618942ff80cd16ad3c2e7788af315d62bdc5718ad70f263bfa781c3311076223a6d1cf070cd619bc63988e90fea1f8c6f58da310663abc3d289070c9223443c2878b0e8e00fc18783b904b5368e45e8ef11b263c0c7878909193a37947858d930972131c6d14f0390763c0c4834f0f8e021bfc6c98ef11bca3c2e0448aeb159e2bdc5718acb1b8a3b92783cc7311d21fd43f18deb19ae233c3c787ab10ea241448386f70dda1bfc3808f071e0722f425b84c51e0a368e7818bbd089e2f42639cdf7107620e44168deb0c5e31cc6d186f70c1e1afc4848da1011206fc0e186af0cbe3bee28d85909b4731cc0cf8efb1bd637dc41c883b1bca20b4419844d1b4601ac23c8f0b15e62bdc39c8f098f263c22785c0890e0224240dc81c31a6e1b22784cadf1e122b3a6d1cc73033e3bec6fb883b10720dac6f584811b461bb43808f069dfb14d476b4da39bd620e441d8de5106611344848d8f097202246d18af315ae2b3c571873107a62692639cdeb1bee20e441d8de511ce21d4467866f0cd631ca77dcdeb1bee20e441d8de506d61eac46888cf080e102c3358e7d1df623946394de586860d1c1a28efc98e731cc4198de5181d3bee4738891033e0b842404e7d90ee39f26fbcdeb120a241c37686ff0e0237dc77d88d1119e19bc78583f509920c14786c889111e1ffc2f94f0b86d610342628f0795de022277dcdeb120e241437f87011bee1bb437b844d0f1e1e943d58e9f1e0e0e642628efb01120d1c5798adf159e1cc4784c3dd134a2b8a783c44d09920c1444687e30fea22f47818f05868e0d145ce4f039de23c0478183dd07a62e7a780cf0116d13c0e77589a517c93c067788b7716e62de45b78eff91923b9629a8cc10eb232545294e9f90fe39f62f985b111cd37de25b847908f613b40448a7700a601b44738df58b6222326f5c05b00ba026404d8ec31b9e239c47587e3089a37ac58d8e9f120a241c726888f16661e3c3d58b0f1bea2c4c24088bd068e39f477583d3162d37d676188eb00f201dc5638ce11bea1324466864b0c860d5c1e48df711713a7e3f18b370e6620cc43a8b3311a2233c1e7866f1bc604845918b0b11761e4c3b08a1f14462984524898b13523b64589840107d62c3c74f8b169bd73b0c475844d11ce1f8c6e78b370e66119c2368b1f162622f4772887511a2233c1e7866f1bc604845918b0b0ec203346f58a27135a0de2772c8bd013602644838e4d111e12fc599878f0f562c5c587834507a23baa6f5c345068e228c4568343117e2034419883910763bf476188e71bd62ccc3f182310a6a1e4c772876c9dfb3bec77b803d007e3b5456b4ef78112316c77b4efb95b62e740448ef9898e3bde38089089bcb239c43a88d1079e21e43f18833105a3bc445f844d0f2614d44d28759143a288c5328a4913520de41bb80cd04222b2c5418b49008e0fd414c8b4d046223244d74c73928e31cc6f24eeb843a3bac6bd4ef58386197a6f2c833105a3bc4226836b107620e44068bdf17d62f9c5718a9b16422b8454c8be50112239c0d187010fc621d4029890911a2233c23884c703860f3c3378bb717422d4c1a388c91bba37942fd8ea99d52197a776c01900363a9a6eec7931192294c5268a4914ca288c51789a30eb21dac3b683790a56151c6ee4c73906620b47788947107620e44068beb17ce2b8c54d8b2115c22a645f28089118e239c0d187e310ea1ffc02988cf02fe11c40c88661176e0d1c4708c7317c218147764c7398e63bce35486ab0a421642778c7310e66306a721c8cb1bca390c5614eef930a09da776c8b114a6293c5248a61147627fc3e287c719de15cc15182a518cd24fe52e893e9dd7343c1bb4ee98a2e1642773c76b1dcb33c43ac4ee38056066c0294ee19162390c31d49479dba22f447588e71176251a76fc47f154e014a76ec8bb17d93b6e47388eb128f2e2454d894681ef01d407b8945147e255a734ca611cd13b661a383769daf188c690875e9dab12fc1e64ead918e3ab2769ceab0c753b4664c83a8925724ac31c4ecf868a324a766c32310e53b2e3c887589d930d7c1e64c5394ca314a4faca5b13e93b1e1af88b89443296c5104ec5880619ca761c9fd16861aec597495d94b6257275fcebf14d51f5e3eb86ae9cb31cc43ca8e5893c3296c4f04ec193660eaa4dcc9d713713afe640876a9d7b006405989d49d77236447c4eb98fae112a75bc0b902ed3ad600c85570222197a759c83d12093ac6059844493fb022c04d809700b6017c4fe872b0d913abe41989049d5b18ec3b58eab9902280a754c55d0032006c28f8ea786d222e270ec46d0991385604c8097090e385470e85069d4b026c04c880d111a39343fa8b33103a2cda70ac099012e3852751c791118233ec6b288fa9d43359447b4e9f8476010c13b4e9d890e0f1274dca6b10e2) (ReplayFast.packedGroup 6 0x26c2fa40df8056037a070c02b01c10cfe04c833e867b026419e41e5812e07920f5c09703d5011e01d804685930b2465f41e7812e079a65ac0411969044601e8110822700f40894117807a045a08ac03d0229096e01f825a823300f408c40e38056038a1a0c099068108be016822e83d3025c0f4425f807e097a131c03f04c5097601f825c8a7b00bc29e422d805a08b2114c02d045108ae016822a9da3025c7684ee980563c3a2d4c5a91dd114ee017853a9eaf22b41a782210eb53d5616b83409ea70d7c70e4f51833e1b3c7a7c06b09093d362ac878c9e971ca439181e30ce93d2673988f89e8f1fd44744f4588ce35d42844f4383ba14227a0c5e10ba6223a79fc8890baa224279ecbeb080e2c8c54d8be317da119c78988d311d6293c38e82e30a113cee2c58743107e1f62524c60f0cad28ee5248a3a9e7306643644f379a1638aa79ac7d10d59269e52d89a6946f298451b4f33831a140a798c19308893cbe0e084449e5b17c43944d7591d235d44754f2b8fee1fe40364f29856e110a793c5590bc524fe49f80749e4b0b741614e658a92399217fc2ff05fa0ea2791c6d50c0a18ea790c8ab0eb13c7e45b84449e3b1c844484f1b911216cc4474f19868a232c07783d5075a39243204f1783c2141248ac915001124de02c893713413c5615e84429e27119c4744f118fca2f9a787c0ad031e0382786c20104593c2e103820508853c26739886a9e0303bc5a94eff90262f9277ec78904620eb277dc8c9047a1cf43b64ef7903a23da76fc2bf08853ac61b38eb09db7183c45c4ed1836a06340f34e9f83b605cc0e44e719d3e1daa514ce7114513b262c485249d5318145f04e9f915618fa73ec0e50795201622584430322318a31bc6370759200e401806b1009396e05d8e5a9cf31cc446088130ed9387612883c49bef1e7c71e4deb869a127c2134de5989a23e46e9c48f173d372e6e588c511962ffa6e5cba311862eca6d1cb9d11962ee26d0cc2311862fd26bbc257079934e60348067100d133635382e9032232a403644cb899a020c2654d378dbe23ea660ce75189931ce3a38dd2945f03bc333863e945b1dc45168a2f14b6292453489b51cf223e262dcb75182630645de8323091e138a620c4bd1969293e36186c500d9288e034806b0901287e0e384ce93f30e4c1c7819b01bd0b162d985f284d71cc46e540519bd6288c13589f900a200f401f807d00fe29dc5698cdd04c20b144f988eb11d21f8c3fa880100a606745718a77002608a445d839506863c2a4f9c4771c390b16511805115e600f401f826b15a6337456b8261159e08ec3cd88c9120e20344168af70e721db45178a49136a0b1443a88e908ee11b456f8adb135f0f5c4a3c34d09120ea2162c907101a288c0288af3007a00fc1358ad319ba2b5c4648261159e1e6c4168af70e7208ec3b68a2b14c2287c6f58d1b12121bb473e807f11a20ff469c8ae30fc60b12130c7ab1a55014668d8deb00a2346c6f5826110760c1448286ed1e1a1eac130883b120a1bb45118c0f04c220ec26289050dda251c4648ba6928f098441d84c5120a1bb45d38deb1a36316c130883b120a1bb45de8deb1a36288c4fc826110760c1426289050dda3c3474f888d069a251c4d749e5949e22c24d7c7f50fc636824a3c261096e251c1e783d707b6234c3378b50928f08ec5118261060a20ec6f589050dda346c7868e9f111a1fd477887e30f1e26bc5328a1d17c60b1645d8c8a84c3346c6f580890386288c0dc8d3704d609843d588d108022e3a130cd1b1bd602243808d7f14463bc40e189e50c22157432e866f0cc2241440681b91a6e131c25c8c5b090e364c1308bb717962f945d08b5316de0f8c1a688c90476326a130cdeb144609ac4fc8d1b01121c044828d7f128e27cc6c982611de222dc2fd88b31cfa22ec660887511d2067c364806500d631041628c73041d33066c988d1081a330469cc8e9112211f419e4cc191763bc447287ff0d9206741ca8c7384223bf24a3cd931de2239c4758edb128e1f8c43a88d1081a11fc0298aab155e2a4c5478aa3069a3bfa4f9c6b111ce23ac43a88d11dbe10324f2c701120a20340e18d7f098e12e46f58d1b18b6121c4fc8a231d52196432f86610cde14fc2ae851f11720d0c6bb88e9070223443c787ab11ce1ac47788da313ca2da45b98b7916de232445d876b1a7233024f2c9f318e622ec4f24c7397962e841f18c7293cb14d402189e50ad527ce5a68b5107ae31ca4f2c9df13ca298450d89f31462188c450876a9b472f946018b5b16ee17fc45d85350086188c68bcd170ad535de40687e310ea23441e784011de2364c6d08da318e62f946bb8b5a9b472e845a68d77917614d402187591aee15aa639c8c918e536866c98b6f11763c02639c23b1da21daa4fccd1b1bd618bc37b860f121224146bf8da1107602240df81c30d521abc32f86bf1df509ae5118d1b1bd618bc1b5826b0dee183c48489051b42316c41d8089098e070c754426b944627e41354a239a3637ac4198eaf19ae1e9448387010c921e2c4b2c03f12c927e668d8deb0fea20b447489071bee10c462d87dd002a36ca135cef1117a346c6f58a230fc6239c47486b1089a31cc2338f071bca3bdc5798aeb15ee2b8c78485350bfe1eac46888cf07ea198456b8623119227e41358a1b14a9)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac00a80110026282a7ddcbe31f73198c5f94fb7889e2b6e1918ada9f6b26e41d44f8f974e0f4c1d482331f1d188635888e711d61f8c22687610c420df27c5c7310e663e2a7cecbbd1f3a30527d9c34713c93e765f18f8317e63e9c7ce4fb18d6238d27cecfb116ea3e745c74fb1971e3ec447d8c189f6317f45338f93982e2dd410e8f92960f30544848b069f5f275c65b8dc70f8d2c1e5de8fab160d3eb65f788c317bd3eae5f988c318313ea61fb88d0960f3e9c5838b8e9f4f23744718c0c960f2c1c5f14fa591ce23ac23d8c5092ab25544a14fa3846209e2583cc01160e2dd27d0c67311a53e7e1b0825c960f3e0c5838bf31f3b19843328b5918323e245e88f9b8812234a7cccf5b1e7327945334b07843a17fc7c18bf31832305c5538b2f1f122f447c989ff14ce18ec31e8f5b0a7e03945d383f1078e22d445b836106c62c1c7cb891f11d63ce42814f97995214942db85b511cd3e4e5968aa515da0d1c6b98d15073a279439a87371f1e0f3c468878f0a6a3e4a7cac7e311cd3e3e1a3837b1db2033c063844d08aa246447589390d623e3a7c9c75d0c463e463f18e3a9f1f14dc3114f8d8af624644f54f8b981e20f46084f89891e2bbc6a488fa95df113c5774f8791ba236c5dd4f8591ba374a7c1cc1918021b545f94f61869a0ea26e9cdd31ec10ac615887dc9f031bfc38080149eff3dac28f865a9efb0afc4024f7b838205e27bcc1bb03cd3dde1868311041d3dd612a878c9ee72ebc5e28f5b18693dc604385d91edf1f8456f82c09edb17742ec85249ed7010401e865a9ed3071408b4e138e7223047094f67891e127c5cf4dd391f63d6c6e94f659eb62eb47158baa9ec7203c3e24f61976a35e45ce4f5f94a23d7639987589eb7231424f88fa9eb3020c3854f57805a00ac1c947078e960d6c45c47038e0e02143814f55810201f43854f0f838a044a786c1c502313bae3a28784994332846084ee586b622e4101838e9d6b0e441cb835b0451012604a80489b7736b45b483d9169136b61f183d7169936ae005800d06d135be5ab80ef174933ee08683c6960f0da401e803f07952c0e034817695ff00b4015839695f7010401f878c95ef1f6456f880a95e70e4c1c882e504512bbe1a383dd15d708741bb4ae789120f5c2714ae38b1a149256fc7d905ba1f8256dc8c9069a12241eb823b075235bc2714ad784363312569c3451e1d2b3e45d8ee495971e54775426b917609aa563c7451b592b163a28daa9577184475a4a7b8cc629ea53bc79119f50076559801c94c32a7c5304a5f9536297a52eca9714b9296e5478a5a94b32aec52c4a57954e295a52acab714a9294e55f8a5294a32abc5284a4d9516293251fca83147d286e5558a1a942f2a1c50b4a0f9526283a505caa31415022653f8088941329fc5044a0594fa281201dc029007500c653a80309393007c4e44a73805a3c32532c3011b7501260148048808f00a40234045811a00cc022408994ee022200ac0150111004e009808880230044044401d95f60072530cae70039297e571801c94bb2b7c00e4a5b95ae007252ccb030039295e577801c94ab2bfc00e4a53960e0072528caf700392936569801c947f2b2c00e4a1b95e6007250bcacf0039283e56d801c94172bac00e4a09958e0072502cac5003901fe03f801c80fb01f400e40418082007201fc03f003900ee01d801c806300c400e49c994e60072040c081003900f601e801c80b3272402c4009942e002203aca3f00e9248651f8920923b28fc48e491994b224624beca5912f9255652c8954929b29644a6493394b224ca4f4ca5f13d1265e52f8996932b29744ca497f94ba25fa4a8ca5d12a125b652d896c93cb29844f241fd94c207f24ecca61141526f653089bc929729944a549d794ca28220d9c9d7036502a64eb80a89387275c4e1496393ae258a28aca1b0a2924ee50d893a92f3286c507497194362812458ca57116125be52a88b092db2944458494b949a22c24a4ca53116114564ec851483fb25e40fe41b392e206ca4a2c96d036524f64b781b28153252c054493b929202a203ac94500e9016649e8058927324e402c492192760162004c9210011247648e8008923324640044cbd8e9632f2704c5fd1c113a1e4648e869e1f226c7ab4dc791c2371a516c8c914593b963998ee4823b0f5408e4e71918e39c2748c8cb1d2126963d089a49c33231470c4eeb917a3baa76bc8bb1dad3b9e3988ee684d71e4c1354dad802a36b26d5c0151b5533ae4638cea994700d46514c6f806e31ba6bac0971ae9396e05c8e5a9d7b185c75e4eb5802a3ad273fc6171cfd29ee45d8a7a9b6301046d84a2f919628ba67dc8c119f532161ef8c849b8323746e04e798f2239e2620c041188135de1b08d76824b0d640924d7b8f2a35ea6dbc7471b6d380645d8e0081f300d407c432781220c9a192c0910649074e04781d283a3023c0e840d38046034a06ac02301a9313646e8c4c844300941104243806e090a120c0370481091601b82448aa300e42a84cb98e8e32e2022c021008917ae04985ea81a3008c0684f0d85b23c32717c3fd124536ee04c8f54858b026c1624cbf8f5238ba2fbc03d1b75158604d85f68ab701042ad455f8082157a2aec0410ac114e6020855c805f00bc29c4049807601222fcc09b0bf117ce04d85f28beb) (ReplayFast.packedGroup 6 0xd1c47d88f70946128440688131032310c60f90c50a7e18ec77089ff1ad2345481f408ba1b6025c04d808b0e59433e39a8737219d39460f1866d1ca1409635d9024a1bf3e946358479149d43762ff8347018e058449d50db812e026c3954db59b6a002c55186bb0c1e435435481db02ed436601c80350c7d435e39c89e4a1ab1aec3718726a1a701644f750d18d221a240b0815d0d6631621bec34708ae0df2867c34708aa40741bd8c5f98be24d2866c5370fde4042865c7330fca1d62863c5fd17d13fce8638ff31859285603a8c43142a1b842ff8c65219314c43598622a18f410461690c317b143163a187b30f09430e46e848f1fe23f5447d50c18b0a17d2820c3dd17b13fce8208afd167a2f647f9844f0357273c4e689cb134e26f468584551db2109c0d584249fe3113c7f850bf95de2f2a85ecaef179d42ee06686289fe72f642278ff2a173152474dc76b115618ea18dc81b06363a6a847c361211d3a6e74d88f8a16f0d5421350b584763d82859c73d046a1db2858d0ab0ad142be2ff8622a15b15048565093a12607420d5cd6d11f2084c0d582f9188620448454ebf87c23732693c8270a8e3afc69350ad8c0e18ea855cd6113b942a60a98155032a07a2735c1070cde39aa853c3e11bd211546324fd1891e113c7e850a58e6225b2851c48f11f542862eb8590a12b4254353509f8c2e0d8c45c509d86c2426e3a588b8a133010c2b55097838202f284ac1c10d59424e03a8976a12309643c6508f84a60f12846c9bd1399422e4cb82aa9bd30d1c22b8de8a1131094843c2a10fb5421625184a118853f2e1a68fca8be7169c2f950839626004400a8013149942062e38513188905960d480a302c90e6e398839aa0ff004c50b4e3180262952546c0011fce38c4546507d813a182431e507b903a307a83cc7bd055541de4d58961026141d61098c5886fb033c1be50738c1e19bc7fb507199022522837c731134941b62e5863a8c4318845c7506b8e861e32834c7331725419e5ca8813172141965c988111729418e0658134a0c33cfc2f950078a6a15aa48bcd6912961d7c1a989169ad31cdc39a89148c43188460b8be318322dd45968aa515da19dc8038bd115de28661ee844f091e23741a389a313560e746738d0b1a622734213842511f223ec27284e303560be42e68181063e24fc621841f12e624d46b48a1903a2059437080cd0cca18246fd85a30c51401e46e8b2f154e0d1c10e8c151b3a36645838c130fc630443cf87330eb62874513894b135a17f48038bf2a0bf304c4088c10a0bb18043018914a0b7081416049bb9362299c1d588fb01ca26ea82cc44f20af0d1c4d250558bfa2ffa829cbdd09122eca828cdfd1bf5413e4a58a1d0eb541363378f9ca097095c2ac9016a09314d43145047811a024413d50458e66309a821c8ab19910bce17982fd04e525561d582ff12aa03e2820c48f17b140fe0638628a07b1f8c3d09038a0772fdc7fd8b5ca07314d43ae5037952e014c6289032a06b204c5e9496b82ca25ac155503397aa20445eb50318e662fda815c8e911ce40ac23c86b1135631dc6988a9f151e0fc446986610cde2a0c0669000a05f19bc541502d8d82366a815c8e911ce113423c8ec306f231dc814c0cd204f2a7c7fd8a82a04b183c266445588aa086476c500f889a403a39fc6010e7e25b2811c12706f140862fe863ca03f17f44b6501d868e115c80dc0cf06f140660dd8504a02f0054008803ea02b35a44cb82ab0856027c0b25013808615ba808c21d0eb9403e10e8ed8899b23ac47384cd0d5140367448be6960f3e9435f86c1160d18865c786211829402e39d90098e7a311262dc82b0f0918865f18c010bfe305c3108fa718b540164088c4c9fd3270c5374c5b96ea40141a38411200e268c4d5839d129634c44e687310e66303c6088c5b0d6240245ac866f11a6335c2048fe8a0130334334862698b72cbc5538fa511d6239c5e8844d0fea316a803c21d200a0d1c1bd8aef019a2f447fd8b58a00b0f3c1f088d30cde2d62801cc0f1026304a30dc37b1156186c3af495f93c6257a800c5350c493ffe687837a9ffb180430189109ff719bc7cd4fbf8f42332251ec9a7131a3b6422b84551f7d183630689188fe71fcc02c8a3c83fb0a9c0fe4ff996622bc46334ff7820e19627fac239046a31127f9cb7d1fa230b27f8c32309c53fbe08383c69fdb08ec7094feb969a10245cf4fe997a2113c62d4fe7804600941bd4fe5985a20446134fe397ce38ac5f44fe191ce3f7e4748ca91fb53f764df8a0d1b8e10927edc19f0d913f6648e89569faf33fc47b4fd5924e29ba7e9c5491d593f4619183dd09c53f3e20488d69f9b0f4c6474fcb893e0eaa7e4c739103a3f1e4f28a6711ed3f162ef855a8c431c0c20886209f87128c2508c669f831ccc4f24fbf84ee3efc13d40d381a6253e48e894e9f7f0bc449b83269f73234c1f883f716a13ede48c899905553e761fb88d29f2703941e34f8f82c23162583cc51123e23a2310cb07090e3e745de8be3182a2e3c31088e311c23edc5b94621971e3ee43108bf29f17252c4f88e348c4317f41a3848715da305c5528b2d16ea3e4c482821d13623e2c4a58a1d13e2268c577862117a2188c25a852f1f1d3ede60289051afe0c4c41e8843180e300c7de84b9098e2f3c7db8ba49f7b)) (q (ReplayFast.packedGroup 6 0x127c70a837b1352268c1ce8c9518aa342c4dd83ab094235b42fd81af01ce310c48b8bec86371b7436f84d5030e2ae45a08b010da223741a38d071762127c1e9831b1346315468583ab094242e218dc79f043a2ae45a08b0111ba0d1c1bd8bed0bfa03348738b631886078c875831a830f2ae45a08b0111ba1984338866b16c62fb45fe850f019a1b7c36e8a690942310c03a8977094626ac69889611baa365c0c381d289471e8c06683e1203a429c0e985e90a62365c4af901288271b441a38d1f0c6a19c43358d950826369c5aa8bdf153e08741f080cd1fe60dec51a8bf6882718d433886610da223741a386d50946104c1f08a8316a62d5c10e8ff30bfa36645ae903d0e664392209c763082628d64d48c951d29104e2098a6914423a52209c81111ba23e410e8e951db228742098cb719751d8e55189ab1a621d8c5ae8a831fe51d8e51a8ff30ec62a6a51acbe70ec717f406690488c6b23741a38d07146a0f4c1a38d070c6a1d8c5348a21134e3e24546c79f1d291d8e1a38d0711ba28d424f8a8d0c6a022c36884a1189a35b4408821d0f3e1d8c36d8f891352268c64a894118aa411c86d83ab188603948078ff317ee40ec32c80e70bf6245c5f3500f9536409c2ff80e7122d3e26045821d219e0dec7f9902915351d8e10e8347154626a44d1894118aa411c86d83ab035e1b863b186e0946b022c3688a8f1f123fcc3cf8bab10221ccc3f28e95146a287231ac08b0da223741a386d51f12127c54690c314d2269c4d983ab0c6a25b43998aa3a01e2a8a861c49f0daa1b7436f88dd068e12846268811043a1e7c551844d1db226a44d1894118aa411c86d83ab2173310c31a80f31ad2252a551caa318fe3012551cff311d61aec5514f8981162a3c5d286bb1b3223ac39185b3123d347e1a38b3b15663fcc6128d1f0ce219ac5af8be917f20f8436a8c070d7623ac22687331349347e5598b3b1fe630946838bad07a608743998d1e9ba73ce447c4d1f9a0e2eb424f88dd068e234c2048b5f1a3e268c1ce894b0bf6431c4dd8bf89a3f0d1c1bd80cd17d128f61be8621147a347c6178f8917b5347e46e8d1f1f122a5458e8add1ba61984338866b16a22f2c5e683e1019a17f43d1850f14d223ec47b8819210a14d483c90e68a1f010c2fe80cd07c20d1c4fa895d134e25b4314813106f637a422a85310a1e03a483a503f8a36175c2ad4dd39a3e3e2454b88dd0822022c10e879f207e3ee46e98b9f14d20f4c51089a71d2a3b645ea844d18d61b14475503f9a3e3e2410e88dd068e0f8481f8a69134e0dec0668bcaa07f0f843cf821d11ee010c5e580cd0a6a0dec4d48c951282404442e827a9fc71c9c39685d30be93e261ee90c29b7b357450086672171347e46e8f8917ad28f61be83470c4228f46de821d1fc61984338866b16c62fb468f8bfc9fc7087446e83471a0e2ec41e98f5b14d2269c1bd88d308122d8c70ac0cd17d936f61a38d951c2a3f8c5348a21134e26cc81f86711d2a2d746de8be6a07f38541a3903f1d2a433e6838bab207608741e9837b019a2f9a81fd03f1d2b087474a503f9a0e0d1c5d5849f07a60eac46980ef08122d727f1c8dd068e38ac7b28d07043a1984338866b16ba3f8c68f8bf69c2b0d1c70a8a69134e433c81f8ff2a19f269c1a3821d219e19c45418a9b07c224a2867c21d14fa29d400f89a71442341c54d8a8f219a33241e990ce9c2b23741a388fb1eb638547f98a8f043a341c33086710cd62a0c54d8a9f1a3f0f8406685350bfa347a83ccd1d0c5140fe761808b0ce22c2c591862d1d7d28f626a88dd185e2ac459c8b3b15663fcc612903f17f234347fd866b0f1e2d7c46983e100860fc47b28a69144208743998a3d0a661d7a81fcab316763fcc61288dd068e431c6ca821d0e66252c50e8cc917d10df61be8b7c9fe73e9436290de9f871bbc375901688af02fc314437d86fa410446e83471fe506ae0d58ff086fb30b4619804911ba0d1c310837d0f4643845fd903f17d61ecc10e8457184e20443998cc9134a287465b8d0b1976104c47c44578a6a0d1c46e87a321c22fec59e8afd167e2adc55a86d121c6302436d85ff21d21b6487689a9134632546738d0b1296433480884a111f21cdc3f88c431f86265c22b815d20f210aa876c21d167a2bf455a88dd068e0dec87380cd188642145b0831b03c619b4875c5e50e5543a610e8b3d15fa2ad446e880d0b9a204c40d8c1f0e861e1c1188c4321ce26a464a89412022217413950e7843a0d1c22a901d06f6319406390cd1ad2439664a8948a1c71aec7d250e1967e2adc368862f0daa302435d8beb0bfa3d2c2f28fa5184e204439987e51292291c43450db806600dc10e8276a18b024c04888709ee7025c04d8ec30e51128646e84a1103623e2595c21d208d128e04b809b16561aec394437d8f460874251862100920df45fd903f043a1e8c59e8afd156a309c5f585351ee629a451089a7219a433c664503f87c20f4c5b08e51175d3dce3d1804911ba0d1c310841111ee3dcc40688131ca2307c5b090c507c2010c06686690a7e0dec2b5841913550df63d1821d06fa128e71587330fca389a1bec21d0f462cf457e8ab511ba0d1c6138beb0bfa198c29a84a314d228844fa89a712da4334808862906fa1cd439b87f118bd128e29a86630bfa2cf457e8ab511ba) (ReplayFast.packedGroup 6 0x2b0c5558a5b0f521e941ab8a17003a2934021901307c20874808886704f5446e007800d00161e3c3d287a9003a430c50b51138cc2003c006800b1586374431d8a5b155614fc88951198f42445e29a821d1dad445641e8906a22722d41da88cd0f1143f62a48ee0877f0efc3c64dab8ab61e32217c909120a0c4c0318065098610bc04488e91072210c4034aff895e12d46d590fd15fd44462578908a21f003c006800b0f4a1eac50d906f142d443629b852f18b12bfe1fe8afea21720fc5745109805600a40eb8103029d43f68828061001e00340058dab070243f48808a3ea20f06fc2645105801a002c23b846706d144066d58a93151e0d0c007800d00162bfc46984770cc22a5c24483d922021b448818a610dda2a9a881c00f001a002c46580ef075626dc4b8902114bd44065478dab15fe11dc54b83d9152612244698343120a2a9c3358a9f153617f446580ef075626c44db8971145e1524555883d155e22ec4708fc083d707ac0f287170372242287ec8d3005600a40058cc321fa19bc786814f21ff06ec0f450fd920a242418984c9038606e40a74dd1918e3742625c80f18953a2610f8e88a1f701a40338808a1f3231c31f90f79d561dba669ccd30ad9136e11d80ef118e15243cd8043145e280c503894112c626e413c813309b60eba87ac54d0a9e3112879c47d08fe01b226cc9f113f631544b183ab09b204ba878c9b9116143be2fe8665217543b62fe8665019a43a66fe8628a1cf064c22450e3888a0b6c22550e199961db286fce6d08920c2c79250dd8f3e1ccc4088759219f37dc863cd731485430e45e873321ca3a526d3c3ab1b4e124c49f50bf9442269c3ad90bd915a0dda85cc90f1b8239cc6fb50a783760792845c4bf088541de3e988e3177940f645d85350bfe40ee8728758a0531f4c5de5025965e004c0088a56a02b1cdc1a4896c98af085c62b500f8c5e231c3b78231078a0f242638112a01b230473c88f91d3b08c474e4c5b8e86316a7f8c3eb07893e264648c5512960eac1d4873b01ce03ac6374f6f87f6248a760c6ff108e243270ac1bd022137363a2874714a1369e1d582fb0759365e30385410c7d359e12883f50535347e060834b06f1318639c8c6095d322d47b74aa38026005401e4a8183c6055a51ec82b0f0d28d63f187f5201928662f8872c92bf17fc3454953867222324a8c6e32049245e212863583e20b2c155450f903215146b34021804600840008fe720ee2a021bec13303f7258c50341ab85c20cfa003c8dd068e1884208837d000e2dfc5878a8716f606ac36881fb0cc219c43358b4916de2dc406685fd0daa2dcc35d86351f4a2de429a8733094718a4209cd3112dd07ee3688acd161a23741a3841109462db4209848f089e33d45b986d90db61b545b785ff0a1e268c1ce8ce71a16252c4e68425094223e40fd84e318862044190908a8a1f2dc4227848f159a2c3446e834706f2407406680c7169241345b4850f136625541d588f901f229bc4ab892700ea1d8e18e84e28a1f123c4e78a6909ca128484944a3950e2c3c46e83471fe6341c5bc8b691022127c47c8a691366128c6838b69150e2c3c7f98b790da203943b18b710cb217ec28747638da21b540778b7316921aec0f1872683572dec46e834703562db4247844f11f629a44d387630ce22d245b787c187be37323b1cb7b03562db4227848f11ba0d1c47d8a67137a109c537892714d226cc4d38cf506f213943b18183013e06945b88b6f019a2d240e8904d12e62da44a880f907551d8e5bd81ab16da113c24788dd068e23ec53389bd084e1094537892714d2269c1bc8ed909ca138c0c181f1034a0c745b785fd019a25b45a481d10e623e744b98b6912fe090c70c41ab950e2c3c46e83471fe62de47158a69035619ac5b78b710bfa143a0d5ca87161e3fcc5bc8e2b14d226cc46e83471a0e2da424f81ab16e2234c1e783ab01ca27145b98b6f0bfe143e399896c8357341c5b48a87161e3fcc5bc8e2b14d226cc0d584a399ea0eaa0d5cd0716d203bc7cd8b48830f17f45b7400786fa23741a38621147a061c0038b01168230bc5ed848f089e0f740d540078da20d1c20884a3000e19c433586350a1e2f345ef8b55089e0f743b181271d7d18d635d88e711d6288c17484810322065c35587290b9e17d2003c4a30da223741a384110826143c67a86351352268c4d5839d192a275c68589cd09421d8c54a8b1d15ba2f3c5e686d90db6310c10e879f1d2a27a45ea8bcb0bfe433448b894b000e43740b087310af603945e9868f0cba1564358872311ce1fec2fa4763891e3fc231ac50f217a1b6436d90bf0bfe2bbc1a38fe711ba2c7456e821d0f3e439c1bd89531886421406680c701f212847dc8a691d822e7a298cd471395143e46e83470dbe1b7436a8bcf15d22ca4247844f07ba3fc44e789cd1396269c4de8d0b1db20de422a8427094223e410981831886204480a44a3868e2be45588b3917ae113c25186710cd62d7c5f48bf91d7e1b5450c44a397ae0f74227848f16722be436888dd068e10442098c070db21b6c57789a3073a339c68589cd084a109c47c84e30d060be418f894b18861f040fd908a88271aec39388e711d6065c18dc2e90901061e26a8413185e061c10e879f06362ff455c8b41160223741a38d071ff6234c5d88b63079e))) (q (q (ReplayFast.packedGroup 6 0x452c41d830d10920c440078845155e00343a6915122ae4534406914ea2af0e04007800d0016238452c9157141d453e007800b001a286c00e8a8f14be003c006800b1176453c52a5151870217ec45c513b801e003400585ff0bfa44ea64dc8c90476454464d5157895e45562338442a2a70e04015802d08ee0e528a8c381079e0f4c7ab8a8aa29b003c006800b069a45342578a0ea29702244218aaf001a211c131800f0016286c41c801d0bb617844068a8f00c601840328807156e4544484914b095e05da8a8c00f001a002c48484af15260d34470914f117a29646688a8aa29f1f943c888c90e7200a4016914912da279481d8a87148a28ac203876b052a0c5c2b1886ca29b0e04007800d00160d341a28a0f15161184221514b8bf6003c006800b0d5e282c2ff8a5e8703003c006800b070229528a4c80f0e7238fa8a3c307067d4516007800d00161ac435d8a0b228717fc313418589ce061427151418b3a167c71c513f801e003400587330e62294441e8aaaa27b10d4160513b94c21bdc5055139863a0bfc435450f8dba143a89bc6e7121144d64248088a267093425883caa2630af43ed512f892a0ea2531c8dd14c51d3e68a89e50e9e188a741c029005a3a0a896c1c70382111a890c6f11939409e0e1814e9d070cec14f43b38cd60e7a1c0c381204e0eca4bdcffd12f608821c0c3b31ad60e024e9c41913a534a63c28789106e096a1c0c381154d159e398823b11923d844d889b51ae625044f18c810eb209e42b7876d0fc60c5c2f28e828703233c3c7856715160d5c547835915260ff454b8489001e00340058401142e100c51f8381079e0ecc54d8343116e22ec33480430a6a296447586b10d76282c2ff91210c46227c4f889f718aa278c1d58d290ad544164f0856ea1c31cd439b89108acf0ecc2b38d6b119d40ae10e87a120f1159e1d98567079e409e4698d6b8cd62a9a2b3c3b3153618bc2b390270cd2033429a878f001600340078a59117e0d0c53f806100ca35ac83c821d150e1ea42038a1b11a61cc433587590fc6239c47486c9220a0e6481550798a6a22fc664837b115641e2817c00f001a002c3d287ab1436396450b456787662a6c29a878f001600340078a59117e0d0c54b902f0ace2acc028910f0f4a1eac55f844d089e286c50b88c111d2283c398821d0fea0d7c1cd8aaf151e287440e823b21c140be1d983cf07be40bc469456787662a6c29a878f001600340078a59117e0d0c2b387a914361cc48958a3f019a19a46b587590fc6239c47486b1089a37f43124d6b917e0d0c5128a271a6226b41bc8d6b0c4944ae3378e958816234a2b3c857152e0ecc54d85350f1e002c006800f14b222fc1a18a170f5e08741918e95144a289c6b98d31132626b4521827b06ee113447588e90d621f8c55386bb141617fc311856710e621b4487880d157e44a637689049d2b14d445f836b116a018c030800f001a019400590111d2a1f8c52888e711d2120421a87db0fbe20fc2c786bb154d449e39a873718b10ece007800d00160ecc52c41fb83f604c288ec5e50da21ac40e58728885f0c8c57343b3954e2a7c1a1806300c2003c006800b0766239c4758a9b0fc611342fe911d11a2234c3c786610ce228fc2178a5b06ae0d7c5268481117e033489183e1150e355450d85350e62244a891c8bf220314d48764c4b8a921ce4625442f91a61984475844d068622dc007800d00160e6446580ef220a2a5c1ec842f15160d64549910109122afc88183ab0daa237436889b1141626f435481591bd510be1cc9105152e0f642268a9b0686003c006800b06d638b41b486d1194a10bc50586d5157d447655383b311d6113447387e315362a7c1a1800f001a002c1e78381149a22fc8918a8f223a1b447168a830ce2102c4678a170f1e08741bb89a9192a14d48084e2d917e17f433280cd1c5a2b0a892c6651d2142fe10e879f064642fc4e784e2a23b002c00683b311d60e048918369001e44746528a0aa2470e04031806106be0fc4240511d879e0034005800f154e0ecc4758381149a0d0c2268a9b117e2a7c88e8a17043a0ddc4d18d0b11ce1f8c5658aab151e44141b4840d152e10bc3388abf19ae1b5446d8d79121e007288ec5fd0686003c006800b07ea102c2038a8f06d228fc54b842f0cca2afc889c6d51d212bfe46d8e1887672a9c54d8a9f0016003c00686bb14162bfc45d83cf0bfa1ac41a186630a6a188c4f88c551ac2447446786710e1e28fc88986d5157e242424383b3151e447e4658c92a227003c006800b22262b0c4618a5b157e0ecc484511d953e2a9c54d866300162bfc358802b0052233488f86d10e26447454183f71e1a054288fcaff119a1e3c3588a9f154e2a6c2fe86630016003c00686bb141622ec29a862313e2342c88f8aab19ae1ea400e8a17224222943998a511d662afc36a911d15060fdc2048a8f152e243c6bc51219176188c4fb8c950eb23b5c3f1821d11d20e04545511f8bfa198c45d85350c4627c466588c70e62152453d876b0daa20344828abe95ff2a7c5538a9b0016003c00686bb14161ac446986710e1e28fc469866111a20d0c007800d001622ec29a911d0daa2afc484842f15fe2a4c8808a9706ae29341ef844f21d944762fe88bb0a6a188c4fb89e3128232544f88d610f1e003c006800b14f6) (ReplayFast.packedGroup 6 0x29fc26c8a8322be22fc005800f001a1864530866d00ca22cc2fd860f0ca6282c46d89e50e621ccc5558a510f0a1e348878ab711a6102c09d825b0e56021c2fa510f8fea1e9c12d83090fb5338e007800d0016243c55b8ab319ae459a044ca7f1b6a2afc26c8a8322be002c007800d0c3229843368a8f068a1d3454b83d107020184015802902a2054c4e286590cba072c0ec8179116617ec29f911b011213442ac85d11436338c4878ab71566233c887844d089e45aa671c74d152e2a3c24a84d915060f44031800f001a002c8b48a17067a1e8411d8a2d102620745598ce314a145a6007800d0016102c52a511b9b6a2afc005800f001a282c46d874d152e2a3c24a88c509b22a0c8af88bf0c322984336834507a20194043858f223629528a8c4dd0485446e0438abf06d6003c006800b0816285c88d801d121e0c8c00384e7141e273c4b6873314a20af43f0511b99ae14e253fc74d152e2a3c6da8abf092a231426c8a8322be22fc005800f001a1864530866d068a0f441c08061005600a4406915102a2054c4e2865d14fe072c0ec81790bbe0224186911b089629a45378a93134e26cc493844f1db20ea42708267156e102c543515189b22a0c005800f001a1864530866d020a454404485d50e5604ec4698a54a2a31d346da84d91506002c007800d0c3229840828f0d151e0d1455f88c5152e0f4424a80e5075626cc534880d22be19b4043830d2236183c35d86a722a2239a88dc38100c2003c006800b141605e446d844b11f22a4c487844f156e2acc88788ce9e1b0c4c2684db589b22a0c005800f001a18645308a8f068a1bb44828db51e1a295253fc66d14fe00ac01481510cba076465a4f0d801e00340058cc308163c3450b461989b22a0c5478345001e0034005862f22e619c48b4840b142e45dc55f8db50c322414786d13f22f51866547834509b22a0c8b9800f001a002c317867122d2102c50b9177157e45fc4678a9b0bfa232c3a68a9707a200ac01486e71e1a18640a8911b0e26458c88787ae9b6b1d3454b8a8f07020184007800d0016121c2448909120e283c37886f30dce36d28bfc8a522fe2424243917aa2ff0e04030800f001a002c37886f30dce3dec0448a0b11be238c5288a0f22fb0af4260844aa2f719c4467878f00ca2414484880d0626326c5558cd7108e02242fa81d90e5545de007800d001629643a68a97151e1254007800d0016136454191730c5e19c48b4840b142e2a6c2fe88bf11960d141e891771416186446d911b143608ec1d489b122f31cc44f2511b8702003c006800b119e446c6438a50a2ef45cc3a68a97151e1254007800d00161364541862f0ce245a42058a17153622fc465834507a21aec8b188e70fc645dc1d4823b1556335c00e890f217d45de35d916313620e745755175858611228b9c00f001a002c52a517191960d141e8849301ea0eaa83ac21920e9406e45f845b203545be36e85450c7537861e884891bc145b64088ebaa2d711145075169805600a4005815302ae06dc08c51678e62286a8b2c7a911a91366007800d0016136452a46e191f635b4370514591be41e639c896e89b313645534db59ef60224186844a89b32a3c1a2874d152e0f446da8a9f119603bc8af8df11b6a2a7c83c915f0cca033445f8a8f01de232c1a2874d152e0f448b184d9228937c62fe8665019a22fc6f85079801e00340058a589be343b41bc89a3135635844b08df09bfb1eac2064dd5819a19946fe8dd49b6b2a6c6da86b1019a22fc54783450e9a2a5c1e8916320f20de28b1c00f001a002c22688eb14b141e63358a9b1b6a1ac445f836b001e00340058a591352325408d874d001e003400588d3119e10343c787a914361cc429a8f959f2a1d626dac00b001a003c6da8a58a00319a48004db58cd6046c54783450e9a2a5c1e8836b001e0034005915f11a6233c45f80cd081a1e3c3d48a1b0a6a19a4398862513ee27ec64a89ad0eb2397c1bc474d951e003c006800b005a1d3455f8db5156e38bc526834514b2119c47586b1154e457c63f8a81141628fc46d85ff1c82298433590789c8317fc45f86651baa1b547204959826225641d64a818ce22a02741c7ab1d05458612d878ca2b3208c49f44a7918a129c1d581af11f5271e46284a701d60eaa490c921138d36d6007800d00162954005800d001e29643a68abf151e36d4553508181ce42028a9c7311dc136d6006800b001e454c5268a9311ba127c1a688c522b2457c6da88bf20f219ac3389161153e28fc50580ef019a31fc1d5844d22b541e6006800b001e454c526915f117e45644628a81147e033483c896f129634c44d18379089a23ac3349144a0f3457c006800b001e454c5268a81147e033445f87311556355466b8a171b2a0874334837b1a1e41e28b0ca93093e0d34007800d001619843358671153e28fc36a9102950310245405101801e0034005866b0ce22a7c8808a3e9b6b457c007800d001617f42ff8a61141619ac3718db4a2bf003c006800b14bd45761d5915b9a760de2540c02b00522a028acc02b00520f3c1ea8a83156e19c4540515793720eb23a6c74d22ae241c25b84b901121bc455351578e9a24128a6c40919851d368a6874ca2a3003c03287cb0b21453e2a48a2ea29b12e448486f3154d430e3cf90c2a29712e4484474d951e)) (q (ReplayFast.packedGroup 6 0xf7c5438a8322ce286c26c806500c200ac01484c7005a0f0c0a7917702a500b60318029005a0a5414d87ab220513663c9873100ca0e041e383c501ca041c1188a9f0bfa152487c42859c7627fc1e78ab700ca0e0425a83c701ca0a148848107153e45a481088c715561364483428580ca0f3c1c084b5078a0f1c006800b001e3d5c5268061147e0f845438d57050a141c0db81131a7a079a8bdc3c3029e054c0dc91778ce207a271dc00d0016003c1e78ab71eae293471d8a1707ba0f8452e8a8322e72a045534e3b956e0f3c71d88d0a2d717f446085490c7d45a636889089eaf0e047ab4e3b801e002c006916714361cc468a8d7311760f3c1c0878f0a6a332452c87590fc63d5c52683731c7618928b3c065005200b46b3c7a91acd44fe2fe89e4a27717f431f51358d4e44762f087d8a237210c37d890ca2070c141a04fb587de041c0914f5f8106044a701c30f04b936d6188825c9ad701941c0802b005a326e1f5839289ff0fbc0f184fe951f12d448342fb85f62a3a557c1f703de0dda547c2f109c50196007800d0016019452a48679c9218fa3a6c3510c06279218cc5bf0bd504ae433856e80cb0194545874d152e2a3c007800d001604ac2448db48257003c006800b02560c646b58a6086331d3454b800f001a002c0328a8b070200ac01683930802285c557801d0646100c51f8395089a04ac3308319151e29f453a801f119603bc70183ab136a26dc4d9894112c225c44e784e1039a457c88187a10bfa010c6cb8a2f04f204c42e48233046e030c6224aaf801e002c006806515160e04015802d0726100c51f8401142e04ac1ca866106321d3454b8a8f155e2afc462849514b211b4549834d19362a7c077910307562a9c36a89b122be282c6b987a10d76239c3f187f5117614d47af4c9b9ad604aa557c00f0016003464d8aaf14c1326e007800b001a326c50d806515160e04015802d0726100c51f8401142e04ac33083190e9a2a5c5478a9b0bfa136a701c00f001600340328a8b1c062a3a64dc00f001600340328a8b070200ac0168393080628fc2008a17025623343308319151e20cc64d8a9f119603bc7da8aa715361e8445d853520ba0ebc118878b0ab6443e3788904a0bb010c4d889b5136e34544f1896112e238e48098133223a40826ecc1cb1bb13ed62438d529937003c005800d155f014452c412b80ca2a2c1c0802b005a2a3c0958ab7001e003400583930802285c2018a3f112622844658a6111922aac4628abf154e2a6c007800d00161bb44678cd71d661e3c00e8aaf008619a429a87e51ebe289469884190c46326c2b7412b80ca2a2c547800f001a002c0958e03869a36d65078a59070200ac0168ce388da0e52095c06515161d3454b8a8f070200ac007800d001600b40958489141e0e542368a589937179435887228257003c006800b14b22a9c0328a8b070200ac016831902560e542368a93001e002c0068393156e100c51f874d152e2a3c030915f193600744878abf19c6282c4718db5120a1b443768a9f0cca440a6dac31902562adc3a68a97001e0034005801d121e2afc467806515160e04015802d072610043c7800f001a002c00e913f0f5e40f441e87e5155d338e35d86e70e4e24240dc81e499372adc8af806515160e04015802d06320e542368a93001e002c0068393080628fc2008a17151e335c3d08a1b04761cc445d83a9193626c44da89b7101a32044b88ce3157e384c46e8a5113ca1fd42ff88e70d76282a671c051120a2a7c368913b15671994561431980ca2a2c1c083cf1ead04ae0328a8b0e9a2a5c1c0802b001e0034005802d1b6a26c44da89b31ae6345464089cf156e0e4c1ca84010806113450b8a3f09ca138c18c8323063e07340e78ab319c61e8466b8a1b1c061cc452f8a7d14ea007c3b7876d0b96310c632853707361d6410a85a520ba188c095862a9c0722ec54d4db5801e00340058a551b6a2a3c1d483ab01ca019454583810056003c006800b005a0e4c2008403142e28fc119823b01de2aac53087a115362a9c4e28a0b14b217fc007800d001601945458381005600b41c98401142e100c51f80430cd20e5422689cd13b226f44e7898d13ea1d3454b8a7d14ea007c2368cd7152600744718323084e109445d853504f60b2c4f286230e6a19f433f90d09b6b2a3c1d48ab719c70194545874d152e2a3c1c0802b001e0034005802d07260e54200844d142e138c11d83231556335c559406580ca2a9a10cc45904320dda53fc45906ee0b34271462d818e02a230cc2bd08950196007800d0016019452c44d9908e44d2044c09d12a901966da8abf0016003c006861914c201943718a0b11b61364541915f0bfe1d3454b8a8f092a231445f866d068a0f44044890f156e2acc469840b19ae338c50b8a1b116208ec7da40899b6a2afc005800f001a186453080650dc6282c46d86d10e9a2a5c5478495118a1364541866d068a0f4401580291af229a453789b3124e0eac072815103961c4c31684e480cb1d3454b8a8f1b6a2afc24a88c509b22a0c005800f001a1864530866d068a0f4404480e5075626d464080650cae14fc53f8a1b14aa0e04007800d0016234c20588cf1172285c3c7872f1c0529fe1c08ab7119e1ddc45c4065951e0d146da8abf118a1d3454b83d1092a022407283ab1362) (q (ReplayFast.packedGroup 6 0x2e745e48fed178146ae537892709c5380e1e48e03078d46a64608ebaa34f006406f508d89120d34573908d0849469615f87dea3430e4c1c7819b2341468e234846b00d94686174806ca33f0d941b38a5aa33b1ea46884e9b9996358474d47538cca1d4a8cdc6671fa5322e3f28c8aa33316e40cf806c8c1b182c3065197a3261b145278053232b11bc474519391d6239c2388052a323314423f88ea8fcf225c44a87e70ae61f128c7ca21134e42f43af518d8f4e462e1278786a313212425b89069f5f237c7d75187962e004c008801514b5316623f839306ae3164628807700f22d1c4f9911498b30d741ad847d08da1d0c62c883d10822d1c52982c10016160c3ef4c5986ba0d6c3a187d90fb62bec2c18c5900f2002a8c2c027004a1d726c1c49f189a0ea44068d82a30702dc78751819616004c00a8011147d454e1a288cb117a454a8bfc34507a20ea28bdc8b7078a0f240e18112a17b225c85e5177972a2e2c3cb85491d5a203c5c95173a16a232c1d483ab047603bc5ad50b597ea2ee446490b480b7017402d84b5097e12028b5c39322d302c44fc5167813202548b1c299119a0a52879c32118cd002e00590f29f87002c7e14aa380162a8a635c00b18d525460058950899b002c2664b0780162c1a6ccc00b1b31412e005904aa02f002c80b4fa580163e927bec00b1ef901fe005807e9eab002c7aa407d801601f201ec00b007902060058080807f002c01f4f6b80163daa020c00b00812bee0058afa9eff002c7bf4d75801635d27a2c00b1e89293e0058a4e900b002c4024f2b80163caa4fcc00b13f136be0058dae80a7002c029491f8016247a6cec00b1b3931de0058c769963002c658406d801601b2631c00b18c531460058c5098f3002c63c4e378136025c71b515f833e064c223513d91b61b5447b51098b5a164262cc2db22792afe1708340953706440bb4a5580162afa504ca09153611dc62388e915060b8c2dc8806941311dc475800b08ee29542848a09221231ac54d88e90b72201c173839718b2037a884c4771fe629542844ff388ee06644754f578e663b5a6ecc1950a0935ae0cc81e695372a6c52ac3fd14a9315e0c981789537282423b8c5706760ce454d88e898b3051c1cf8a549537002c0298a9b1d69315e00584771aea142255fc80d10262bec50d4ab787220e542008228954f0e4454dc19d11d52a0e00587fd1412314423f88eb149e295a2e4c00b1fe50dd629b852f18ad0bce31f85c90c7904be11c82f30ed9019631e8dd9025d00a610d821518b1007e005803f007a0d0c1a2834714b63b54507400f842e0d241bd400d87da0f2a005d15f001e00340058a5500ca007c5418f9d0ce22a9a00fc00d0016003c6b58a4d0a6a007c2fe88bb06ea03343148029142e0f84807402993ee32544f88ccb00ca14d445d801f0052003c006800b22ce0fd450d88d10e62152446387930f561d643b5885900392a5e066900e803f002c007800d14c22a9c006800b001e019455b866b1a9a293454d837511a641344678d07079e0fd451f878f152e285c066821d003e2aaa53ec7ab11ad29d645789a486eb003c006800b14aa0dd454186611f3a01921bac6691535018625a899e8053003c006800b14aa00a433088d322be00a4032800f001a002c1fb8669147d007e45e8a7d14ea007c5128a271a6226b41bd83751eae22bc1a5834908b6458c358910d0c5500a6032800f001a002c0308029157e2a0a545c743108244c2014c06500c2003c006800b00522a2a880c82b0f4a2222817c1bd022540ae36a8e2a805300a48af500d90ee1ca27cac7a719bd00a60668029001e00340058f95142e4034807c8bd0f4214d46918aaaa01b087445e88af06f626a464a902a9f2b003c006800b00ca01841fa8a549eaf116410f83749d0703941e64e3b81da38ea0d9c15f091a06ca71dc6d720410c7e18f821b04e5367e3ca85490a6a426255fc3f714a92a7e29c865e80c7010c0314a93889e0d1c5654a8b95160fac52a4a87821e0f32312c3030a0d0186007800d0016018452a42858c0a0a12030ca9f00c200a43128aa6950312cc0894625801a002c0078f57149a22f45408a3f153614d40668a93144a289c69889ad0c4a18a435885fb115e17fc2fe837b1416298410e86e30cd62a1c32b872322ce174429c4a93801e002c0068a81147e3d5c5268a9b019a14d445e878f15562a1c8b38a1b0e621d6452c87e31e26234c549834711d211348804aab843a40ac4568cc8953f234455b44d98a561cd43af4061801e0034005806114a90e06118829a850b1b5431e40638a8615aa030ca9b11762a5c01480650702003c006800b1eae293455388d311a219c4335878f147e2a7c06685350bfa18a44f889f7199632544a0902f003a367c543916714361cc42a4900f14ee2afa016c6b11f2900ae46d86d511f500a6007800d0016297c1e780650702003c006800b156e3d5c5268e3b1456299c0318abf005228fc1f083df150e29748b38e831436007473c8813046240341e288dd0952283a014c063157e38ec4ff8ab7050a45cc006800b001e0f3c7ab8a4d00ca01840158029152e0f74543917b00590a16006800b001e0f3c7ab8a4d00ca0e041e380e5020e2a7c5538a81152e0f74543916722d6286a031c00d0016003c1e78ab71eae29341428a9707ba) (ReplayFast.packedGroup 6 0x33ea365c84b010e2132363c6c700d21b2a868c5ff21a1360e4628d829d8721647615149919245223a7c8bb0e9d42fe1ee90be800f23c40034f49917a3d228ddc8bd23752aae3d08aaa805300940144375804a0dd226dc3d709b543d601c90f4a1bb243c86e51e786d6001a7e4c8d91f913fd601b8ff49ecb23747b251c9901e472274dc8c71d3535c645d8d7080bf230c02f4d9f8cca367a6eac8bf1ba936f64638dbca1db22fc8764e2d87aa38b27fccaa91ff13e162088f849bcb23746f251af8e6646ba1d0c8c3074124a645f8928a1472374851512f918a44ba767c8cb1d9d2a4e1ee8a92a2df230c8b74e3b8cca38ea10cc3dd0431405645e9014a19b1e7c8664e89917a3a2275fc8bf1d7d2b5e3ca8ad69ee317847b8426f8e7209ba7bfc8b31efd47963cb8c4a99171ccc64551a9903a46a28c6c837231900ae461802a850b230c142400f917a003a80ec8bf20393dd63a38f749eb723747ad4aef917a2bba6f5c8dd1bd546963a591a4a3c720f4835513387da44ca845c35f2115416e184905a9647175c5914e15816638526e6c7431b99478602d80130022005450d51df80b6004c008801514b940be059902ea3bb016c008801500262bea8edcb7d04a2307a4b2c05b12c9405e0099016a3b3258c4fd51d788ce23aa8eac49f1ec139861e88e60a3a70d9445c51d18c8a233a8e7c66f1a81473602183e304f5472e0ff8788a38f0d5c08383e9079131a645f804318d224a28b4c35713f2471400b8e02a2cf3a3c45c50f3819a0f541bc506d892a45fa7f8c20704b5001611880049f3f455c5194f4987a608748088d0f1db13c8610382629e330804114492188da23b222fc92108bd3a4605f83969ce30afc3ed4ced8c1e33b26b8cd151ae635c271bc2490789386e00b80e09c13122470d4df38f56233a6e7c4af120d36fe00b81ff13f135c679086229a0b0d141d64ce18e6e07bc3ad4cbf875a35c413b4c939a0e3fec0884c719aca23fa62cc7310ed92d1e117820e96870d5c7f84b3f83fe08a2597c35f1db5016e02d8b2e96771fc449a4b3787ae231424a87310f2a08ec3b68a33190226e4535912f115223e2599ca6914024082593c8111e9237da591c51b0a712c7e30988b896371fd4473405b80b62d0a58bc6050daa3742589c5491ce12c3e1fb88d4863b0c748794b0b878e3e7c1e549fd81ca31ea495c4d1040a112a31cccdd09a1173630a88b8874303b436f863c82430fb470e409b8b9a41b204cc61718e1025e3d1809580860f8c682408b916e184c03dc0df072901e62e085cd10d101de1088cc480bf1254649405d8b1a1a9a02dcb3f238e1f8c04d809713fa1ca4368808b0cc219ac3388b0b012a38dc475805b00ba2ccc3c9892a80bb37cc59d807b1be62cec5918b270bfa1f8c31c807900ee017402f88bb0a6a1e744038759222a28941d089f31a6232fc1ab8629117202fc7478af280f72c8c59385fd0fc601e403b807b210622fc06685350f3a244a02dcb270fc6227c44b88f1164617f458586610a6a1ccc3988b371666373c88a883d16761e7404c8a1d144a0e846b08d3111a218ec56186290f5214fc58b80bf20d6016c1ab825715e50266585863900f201dc3ae821101322c3c8088b1313e60fac1ab8c5922d222e204cc6610c7201e403b807b0f5232fc8b38785162e27cc118853f1e32420a04ac08b164619ac59386711616471c3f1809b012e27f439486d10cc2026404a807700f62d1c3868c7f089a22ec29a81210fea2cec3ce8dbf163e1d643ae8731163608445998b0f0f520a7a58fcb47118617f403c8077143a28946b08d310c7a2b0c31480e5162e03345898ce108da133c63d4b1b889a230c03c807700f622944568b1b21060f848764b1b889a33842368b1f1636243c247832307c646ac47d4dbf917617f41e783a10eb222b48768b1319c20fac58f8e91162d0e862fe8a1d144a35846988ac30c5236fc58b41218a6a22ec5a387e30136026402e805f166e201c09083a111b21ccc3b0878f0f2628744478b331a16358470451c98f2e1ce48cd51c793fa239a143c78d0f0a0a1c3d949fd8d7627f28e2c393015627e27b9c51f0a710b4616884e29d871f8c42e88ed089a138a752c175089139360a580e29bdf17f47e94c8b91761e7464547c982ea1ab23c0cd6511f118e6726863916862cfc76188e70fea2cec3a18b330f221f243f1872f0f0224143688b2f125719847b98b23118e17f445d85491bdd1e0659d8ec30136025c5a38813165e19ac338872916462c9c58586d10bfa466a31ccb431d86239c02e805f100e2d0c59f8ec311ce1e045a3863910ea233c5918df31666014459388bb125518e631c8e4d81162cba6f7c5350c761d646f1cd7313fd18e659f8b430f022d1c0288b270132026c447878f1bde18e23c0cb3f11e2378c3a38cd71c9a1e0459188bb1d4a2c3c3d083a1238a2c9a752c05d04c208b48b34de396862cfc75288f10136026403c807b16662154460888f0f1e47145938def0a922d0c76188e70fc6378c77351c5965e19ac0454f73964e1bb47b951c393ca26c464951c18c0a3ce401551bf8a7e316a8dec15702aa02ac08c51bb8ebe22b41bd51b9895246e40c78c4ea3730f941c851b7867622228dac47b18a1370e3d0821d1b862bba8d9c7ab09bd46c62368359088546be3f287c4a35b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4e4fc80df25a3019c11452cf85be0cfa966c5d10ab54b2e12c84c507894b26423884924154b1e02481549f033e04308865ea58b165c01452518dd24942961c2f903ea1d9c12152c186ba0d6c52952bf8bfa230c77052bd8b724af428285010332102403682dd088e110c76881b506ce1aec0bc52bd8b720b8c036819322be11141808365067e1fd416152bb880e14042818335033201b2160c7dd0fb208341605159904a456295ccf07120e20e490552b591ca4ad295bc0dd07214ad61c880dd00a54ace12883c888e711d4239806ca5631aa4353816f0b0a01b2743c9b312da1cec74340bb88de22dc47482dd18ae02ec22452af8f5e3562956c4e3024e0dda794c46f1e51429e39690a70e454aae47088df17754aa68bd8249007d3a8640e8ea11c254a9e111838ea54b23ac47387ff00154a8e57788bd0e6210727e2c7871f8a1e2215dc2bb00254a864828907038e1bc425b8012a53f22dc112847d07294a764248906a53711240df817888cb1194231806ca53323b494bc47108de01b294ac57318cd4a4e4598cbd0fb631e417485ad10154a4625483c4a3371b548cd42d185aa0b42947c3d7069e08cc89751b5905e20c4008405b80b646d28ccc05b2331468602d91a0a323016c8c8519780b6465a8c9c05b2325172602d85c88017016c0054fc380b63f0a551c05b154531ae02d8c6a92a3016c4a844cd80b6133281bc05b206d366602d8d98a097016c8254fa580b63e927bec05b1ef9004e02d80128023016c008401580b600527c0c05b1f013d1602d8f449883016c6204a4f80b6293a402c05b10093cae02d8f2a9dc7016c7714ac780b62b1a6d7c05b1b5d014e02d80529b63016c6d8491f80b6247a6cec05b1b3931de02d8c769963016c658404780b6011a65ac05b196901b602d806c98c7016c6314c5180b6314263cc05b18f1315e2248443037e315a300c6010c0631ba946cc0b005630da945c05b202e004400a801300821e2a944c7f50fb94a1e172822ca50b06440bc528380b6002c474928185ce0e52718c05b002a38c293fc90723ce0f3293ecc31092a2f5a93dcba70476303a93cc7270e5616c42fa527780b61bb44cf8905098632d432b865d0c2604428d1c05b234549d617482e7072d49ce06e83fb1d6949c63a28747142d47a602d8c510fb541fe02d847108de10cc0368c770b0a1aaa797c05b002a41fa777c05b07921e248f487868b97176c30786af19da1a9c26bc193241d11760558110859f071c79741ad892a127c5ed8e2f178d0626777839a825f0f4c11d88c90f2a1cc445e821d0ebe28745138ccb18aa264c4d68c590ede0ea41d6812f04e60ddc1bd85cb035a0b3c26b8189127e1172937c31104b542c6858863e923719ac48d526b86c6005c66e83eb01562bca638c8c1102631c473c5269921e125447f52638c2e185452c4aa7986e236c605427f80b6496c92e926911ca31443fe8193033a498c1ac8aa71cda11241ca83cf0f9e1f3418582bf042208a455b83e707fe09fc148926b1812236c61a526b890e1fd43f184c324da49ac3c38c38a4d7229444a91f524d61d6a936c05b00220054541526b943a31544548baf17f6447c5b0526380b6498c92d926918a21b145de526980b6498c92d88e908fa11b45278bbca4cf016c0098011002a283a932c7d924ca1f72931c05b24b64974471926308fa293c60052658e960c2c160526380b6238c92d925d18d61b1460052618a6a3b5a92fcbc311c6301a92ec05b0d7e1b040058c6aa4b7016c8c888e6954f016c2368aa718d52c1e02d8b06a4b308ec3cd876e94fb101c53e52578a92199c46391e50c833aac3205097916a22cc0e29096a4ab175c28d858ea4a7006c2c482c2a4a3016c2c2806d0d7a05a4354415b8f521e1a054cc65122a03140ad80a8a49f04341e64a4d86ce0d94526524d8032044a925c849121949262fa8728a41f06f4907524782de1122922c81d172544e626384c521052b4e49a8939127e25f45699138a4870ce428452418dd61bbc841523f80b6222444383390be2293c48f88eea47b070c05e523b8fc61794443523993ca26ea1d8c49f069a0ec291bc5f50e4548d644482d7067948ce02d871903c23cac44652318fc609aa68bc0431a2d48be3358656a44314d4910522d893e48ae4f2922994ce2402913c3f1078948962c6855aa44714d42a492218f263b9a90fc5fd0cc609aa90ecb85069a2e0a90dc5ab0b21381e1e88e06a43308745b5521787a20f745b4521583861322909c6af0d4e064c0bb521180ce1b3a907c0b302ed483602d890923d22412905c05b00222a8a904c21d1cc1481e3988ecaa40b1e543c88b7aa40714ec35786a7032616d43675201820a1962733d0711ccd47fe12683c4a3fb0fd48fdc44b040a09728fcc4c523e147de25c84c317b6113c5e351f58dfe47ce4218904a3e3211448351ef8626213a032c3450bfa03bc066866507aa447c4d889b71a2a25844b886270d6201928add15b223d47b602d8013002a004452c51eb860a0a728f4c1c31969479e1889016a293043c32c501780b6405a868c8e321a1360e1a68d82a1bb1e648a450bf917a42fa003c265000d136e33384da9f931f9486e4ecf91e2479a744c8c11f91017e1ec805e9c5b0d147164cfb87aa3b3a546c7ed1d11213645e8a8c84df2304137484b86c6) (ReplayFast.packedGroup 6 0x306aa22cc1d103a3092a21c6e50bc5510625e84bb23d950ee1ac943aa8170c2c18282eaa2eb12ec1af9174a1972fac45d940b184e432c616543f856e1f7aa1ec8b906ce0d947b5543b86ca08aaa0ac8b50e965052994d20b2652162c3ee543997fa2e645d88cfb16c5501e1ac9406a86f4df415b87db0fbe162c42954358386482aa19c6950fb217844295431a70630daa17c38f072e0d7406f542d91721c1c1ae807ca8573064609890f17a14f865e48bef27c22e6aa14c6bd00d9509e0e386f512ca0054189878ca84b2fb42fe8bfca8470e541c783e901bd50860ce819f0729504e0429412a83f0f9c9ec541d977203bc5a7536fa6de2e52a0dcc2917fa30848f28c2ea8330c4c48244f389e61caa9b1c35726c5505e1f493d8a82b02f403e52f786264bdaa09c08709a550460a8840ca81f1cbc3c68ef08a7714eca06c5b50a793a9e0058ea6a81728946988beb1c722feaa04c34d2075501e8d18394a7a3183c9e85405837e01f430b86a8a80735948d45401802217643e4c6170f914ffe32f86570cde38528d6cbbf235a2daa9fed39518694fee2fc85e2a7f321448ee537b978a30d49bd8b7ca7e74fcc5e353f7a7da2fba9facbc7186e4fce7678b98a0cb41945cd50b5974642d45b853f19826303c6088ba718c22dd29f7cbc5172e0d1c21353ed8cc62ffa9f5cc2b18622ffc61185490bfa1ce44078eaca7d30d5c8e283c893a7274c2b553e797ce2f7c5d08be516a6495c5f453e5979a2f4c8f28bd6a7c70d1c2278426a7c322fc31053df986e230461053dd810e13229edc81d120116a62d4851701014f661ab8392a43348645c25245a48a2e429ebcdc912014f562a48ee6a7a722f45cc53d18dea00540088f6aa79f0fd446953cd8166044a9e5cc29103a30829e4c3ff07214f1e2fe8eaca2c31ea48b053c18022007229dd3c10a7600bc30a85190d5a10f445c4c61847631829e2cbaf07a22f629e1c3571b194f0629d9375160614ec3568615005d4efe37d86a7277b185430b8080a7770d1c2a492bea773064490753b7a76e237446c8bc0a76f2f244708c2aa75f4ebc61a53b5983e230461a53b396061ab29d8c5fd21854dc60569370a75f230c5fd53ad978e238461453ab8c2a185c03f53a994d228849c553a79182303a581c02f0a7a006458145af8b5e14f29d2cc37185e243c5ed53a3a6f22ecc4648c22a74330a46108bfd185e2d8c5d8925781de495a9cfc6490ab54e761dd88d2a73722f43af5399943a342c47d9397918a2e9a9cac8c5175d4e4e15c820ea72313042618012a71f3b7461b8c2916fe4e366178fc917b54e2e3ac938998521f9461753879aca3fb29c2cbe717422f2c5f48be516de204459b538391ba2f1a9c0d00311f14dfe4098c0ea6fb0c4c18587daa6f7001c5cb5357a6ae30da9bcc8c1118a2ea29bbc5fd17f54dd60e381bf0d554dce26384c500254dc60c781769c2f36845ff8e1718454dbe5c88b8b23ca2e4a9b6c15302aa0654070536b8e721db29aed35d17f54da65f485fd17f14d9e5f3873917c949ee93d8b74a6cb247c476536388e64d861f2838ea6bf2ee42fe8bb6a6bb231c60f535b8df61aaa9acc33d11194d362a4826e9b434d346d08bfea6af2364614507ba0f6309a9aac6e5182d4a9e20092a6a6a710041c7535196022d046108b7f17622e64097c345025d4d3e2a48c1c9b4323046d0534d918e36829a5c4210eb14d264738c32a68f2fcc5f1866516b14d169a288cb11922fd29a2cba3118e2ea29a1cbaf11962fea805c47100d9295652a88131022373450d4f899f12252c252900aa68331bc1d44e31802238c299fc5b90fb14cf61ac87db0fee3cac923d1a3248d4cee18784d0876323141d853398fca4cde399903aa66b15242fe8569083225ba999c21d07ba09da24ec3670895017630a805c8937126c24e8c42904308e4410876ca6631bbc37592f580264bd2997c5af0b6a1cb2733c7391ccd4cb62588506a65711f440088e899c70d6467149139176244a960d2c107294ca6417883124154c9e71c86230bfe2fc295bc06d08e64ada992c35512954c8e45a8392a643089c1cb531f884e3e3e0ae8f8ea63b0c3c12d53198e024c6298dc7470e8a296a71ac8a1112638d298cc6ff202d4c5e3768eaea62b2134867c7e5219d4b6e4859305079a1e0c96d52dd8e021bfc989825925ba22d41b093070f194b7612c83cd25ba19547ba531386c6004412c924ea623041c336865d133e24142638cb4a61f0fbc1e5530d9076241a985c4c5098e0052984c24d07954c1e2ab8040a60b043c96452dd950e0f3492792c925aa4c0c01e4a87898e2a1a868c52921a131062ac8c41097612f496e53038aae1e32980c72d0dd617d297fc4a908894bf62fa872ca5f7043496a52f98b56164a97bc30511194bd6008801514a54bce2f081c70626004a831c1cf20c54bc6259896506ae0f94258920b07914bbe0e58132a5db030c01452eb908220fc90552e9906a20dc9054f81911e221c171833c92fb25f449c47838e02043c26380831aee1e0c7c0865f0c2601f2973c35707ce3872972c5570ab2004402052e3832e0792970c0150022004c53052df86ae0f9c95952dda51647743bb88b30cbd4b6e12c904b0cbd4b660ce80de863315ac18c856e86830a7414d82df06814b5e1ab83e723fd4b563a387450079)) (q (ReplayFast.packedGroup 6 0x2dc45fa8bf7174608ec9b55541916e1a6c871553f983e23245d754eba0aa53aaa9ed1a306b252c238fc71f0a0954ee5b7823b1741510e2f79442aa73501c1ac82d92a1d54de398898eaa6b010401e865c8b531abc28b90e306ce16a2320c8c70c8154ce5f98b8f21da2d62a98d3a318462e046158bdd17662f246308c99135d54be2328446aa5b2dbc5f38bcb262a2e22320ce650a921902a65ca2b28354f869f094cb2a5722f445d8b8880f7503403d5529861a0c243c6451988de31b228bc3650566112a03dc02f0032185428b8519271e01ec353552787ee52529c7c8ed0d5a425445c8437153501ee03d938f005d4ece06f8af2a71f4e3c28b861501064eca9d4cef1275154861fe838ea7cb1bd437c8014a71f44d460b53498bc2214289ac6e50dd2005229dd3e517a901ee60b802f0a2e185484a95210da2146489a9349003214ec89b86e50dc6005403d93a5271e1ea4203832f0a0e078c787913327414e3e9d28f37271d54965f48bf9175a38b45af538fa6ae14647638dcb271d3cde1ac846107fa3cda9c7cedd27121464293878f11720d0c9c78c2917da2dfc5fe93b117314e3e6129369266d01ee01786150a2e146489a853b269244dc9ab86e30d5a05bca9086d10a4e1e3c03d938f0f524e2476e8ef11b424fac9a594fea75328843ac538fa26e149c9c7532fa65e3d745c9407b8da2149c3c78edd00f61ea49d4407b80f630da997cf5d20222de279bc4430602140203dc01b00323cdc1ac846100f6110c16c82289e6f14647638dcb1dba4e249ab86d10f1e22e41a184371e6e233438b85029e6f14f4293932f11a6078c1e795230e663d7481d8a1d1e6e4da2a91cb7917ee2e4c5f38b5d0bfa198c54b552191ce548460b543b886e50ec175552191ce00bc28b85190dd21b9400a94710a764d2489b87a50dc61b443c79516aa3f30dc6148c2117fa5144a8ec81d28ae3992a8bcc371de230a45f68c212a2e2ff2a8dc66916a954663998c28aa2f20749e35377a6ee2faaa8ac21126c5379e5d08de716a5544e61a8c2d121e2f629e3c5490cc64f1aa88cb89043a2dbaa87d1a308855236231948caa1b23eca838e2b29c55236157948ca9bb53745d7550b8bfa3742a84c5d30bc22232a83cbd51af22eaa89ac615212a44d4a388014a7d74fdc9f553a9a6ae3bc461b944527524f7c47b550597562fdc7168b5caa071f2452c4eb9916a1a8c75c4edf86ca3b7aa80c4390fbd537e1b294dea9ff511447b54fd9076512aa7dcbab092a2f52a7cc173089553de1b388b89e1338ac4088f08a9eb17742f0878ca9e71d1c8e94f6f86ca1d1c7b78255002553c6159820ea9df0d94a7354ed968a2c145c08b9b025e2ecaa75cc2317022ffc5d98bdd09b62d92a74c34521b95136a268b7ea9cf01fc040807d27f153966178811186d538e93e8baca9c32f4c24a8ba8a9b722dc45994daa8fb51f45d154df857e112aa6ec49517b1536e00982471edd094e00982531edd5366350844aa9af05cc37486aaa9ab152485854d3a7560b0a9c9c81117593dbe9c9801280f70d642308f6f00f553463ec947110a5533e56c8b1916d62efc0978b9ca99b23145d854cb8c425274a4f8b6b170a2ed44089314a99320445e05495a92a044aa63cb7517a23f246084f59810e3d62a62c07d23d92cde4098b36a98709641e254c1880e234a9f5d3eb17dd52fe5b38925170552f65ea8bab18362b6c5bc4e6fa8e244d473754bb87ee429aa5cc671073d52de5bb8bd315de2e42a5ac35707d64f6445c820315e5495e5df8bc317722d3c5ce9257178152ce5e98489175152c61ca838f0806037a75bc8b70d5a425475b54af8a7e09baa56c5390cb952ae4098a62935f08ec4d754a98206482aa53c60f0dc61a9aa52c8dd214640d447b4e17979230ac6118b81176641541a6823b0e72385c4a454a3910a141aa49d01724160f2a7b2cf6529262f02a50c61728f5527e5e18ecf172952765e08ecf1725526e059803ca0a7414c5e44e179902385aa4ac1c52929526616d820ea92f12545da5495837a1aaa82ad05517dd524637494910d5551bea3788f6a92738ac5e15491836a1ca2a47c18d1d6d44d62c59134a91b0cac175548b807a00fc006511d8b16447281ad03517ad52261ab83e7071d521e0c88eb6a90b2fd45618b5aa8f722dc1e6901728f600faa41cb5f175a4d3c517548197f62fac3328b60885710ac21382f705551f563ea82b50d5605a40364fe79fce2a22799c1911e6551fe5dc8ba3179a122485a547d9ba22ea2a3dc8b704a60f326ecc8b71eee4eaa4bec19b1bb108864be8220a8e751cc5d05479869a2ebaa3bd1dd1eea2beaa3ac0ab007951ce2448bcaa8e31f6418687dea8df51bc4098bad1eb62f0aa37cbbf1eb62ea2659cbfd17da2e646598b62a79b020c4294aa3954609341e283cd07e64f32a36c32f0a0151ae9e28b96a8d317f481d5467976a12545ce54658cb602ac7b554638e960aec3ed54618e960ad43ef545f9aca298aa2ec65b117204343a5803ca6e31a9c9b886aca8b72ff46e88c20a43b3c1490e5459893e2e829b8c1c126e1515e6b289009547004455190170799515637a86f90cb6212c905908f1ed5514e5e3849f176151465e3848f17b5513e5e0848f17a9513610e8b98a8970ccc44654498dfa47b2a23c01102ed5116a2288131022) (ReplayFast.packedGroup 6 0x62c35b565187a62e5a838c34d20e2496226bc6a709ae1aba2e5c5cb23de2422b27c347117e399aa30c9b3223d1a6663b86990ffa5182ae7c8e1068e22c44a489c314764f8c7b181592b9d57d606795f4a2bb03cc063915cac9b26fc213564b896e12e4718501fa6ba407c5fd564996ee2de439c8b6f16e22de45b385fd2ba1591e2ed8590ac8b2f5c5d689af16f5590e5fb911f16b9590635d89052c62590c30b8c7f12122a6cb2091eeac871aec26656418bb61aaab1fcbf9235e2fd44078bf8a7bb02149ee563d832201b24b5c7cb11cd0bbe244911e834b138c27282ef034a25aab1dc53f15c558e63988b90ac6f477c2449186ac6b2f5c2278b94ac67177c2ed8525010158c60428083109d4946a1492510d4d172e2ef85ca9d7b02cc75e86af0b561aa2b17c5711ec71ce47b1562d8b162b7ab01c9090626580a241cc6305b6120ab15c1b903860552b14c3f904460e5a89fc34d227d4cfe2c2933eac4f12dc25c91ecac4b2f1c5f68bfd176217f41a6894aac4701a42dc8e28ac432fb45fe87531731587e41d84b7121558762a4961b935e326492c5619898601f4acfc6172b3d585e0dc84c8ac2b16ac3575613976e54ec7b08ba0ac232f94a9d8de6a32b464c63b8801232956ee18592890d2a2c6aa8ed51d2b76582aaaccf2b2ab1574647095d0ac1f0d7cb07456d8ada2cc2b07c4bf257249fa56bc7ed15ad58365f2953717bd2756a23801513a9582e482887511cd582630786f72bf255bc484883b2c022a7ab02d56f2c09581e2628906ac0b2414484883b2c07131c8f656018dee556e0e181bf2ab61abaaffc1e10e5157f62608f7d00fd1f5e45981750fae3a92afdc7db116a112a149c3ff02ae0a4c1cb55f98dee2412571c61515c557de080803c85e33204523881718b20bc443555f5818e0dd20d3c1a703a15476a8e87acabdf1cc4af755f398a21b04af8cc7911d557be66283750eb131d61508c74abdb22bc49455eb856e3a92af4c6bf252e23a2af3cc77066a140203bc7e511b253fc7508f0914d208c418b8a2100ee0a527d9cd6514ed0bd6072815483eb23747d940a790261cc45cb8afd156a2f1446e848f068e298c5348a67134e35744b689bd1cf229dc28893ef084a029c0fa82f50012261c4ce82410c6a39827dbc2f51f6d4d8e1fc84770d7e31dc11383352b7e4d8c1c7835b04c60c3c2804f3582de3cd492355e587f211dc63b86c1285f089ca17525d86b211b449093c901ba3142509d25d24b51ade02c8a130d6d4aa630a8617255152ae6178bdb29562f1aaf1c195032e0e42a8ed51d186917ce44685f30fb95786477850903ba014a992cffd264a2442aefc7f72b4d576e114820304025692a78c36529e157561b28448aa3b4ed460f8c332baa3674368878f182a2f6435d86e317f6576c5e288dd091e2c6ca8e8c26abab57546198c152bbb1aec47395a990fe56a402955db8d76464aaecc75f1a1e3982aead5d5186540660e39018abaf0d1446c8731043a0f4c7f6861b1455575663f8c14aba70c2c22255d1868e252aae7c5710d5548ce1998831246538a63538e290d5557364dc83aeab9717f45d055c9900211e447755c7802a4092ae2cf2b10620ac2ae1c4650956141230dcd73073a186c4f255c1802e037aadfc3f9044e0a52adece4529ed3bde46c8ef6ab5f24c4ad755bb8d763052adccbb9068e2e2aadbcbbd068e2e3a71bc3611c6d15b6049808d164a15242b655b5849a405aad9c3710c51565e2f89596aaf755ec2bc55a18ff25682748c2111d2156c629a8bcaab5f01142b755ad880a078c28455ab82de50a43e895a9832e1ca2ad3c5852349557e0ce806ca47b0d9caaf923d0021569692385850fbd44c63a4858d2ab244c4aa5524786b2491c03655a391661a64a1f55918be25642ad0c469066e0adc11382ea9efb1d2c1b28f7cab3f0d9caaf559d904e153c3b5559386b2468cac9559b811e02442734f2f80223cba805d5931e52402aaccc00b11d9564e222844302de564a814c8dd2051565e3fb807b2b212b8e3a48ae2ab2b08e44148c58ab270adc03655918fee161435c85baab1f00e401b876eab1b31dc95845278f1e149c497807a9e330b6478c558b88ce23ba0c6c1b5031a0792ac4cbbf103a2f02ac3c34d27c6381c0d480a318dd56165e18c4d1759560e04286e91de556062b887c4aaff28ec535557d81ba0e5a2cec73b0ed5107e20f89ef0b3917ae08d80f88b3b15ac2b6859d0bd555ee4f49084aaf3119497f47d1a5621aac45b87d1089155de6178c2117622f6c4099268aaeb23ec47b94e310265382ab9c3cd078a0fbca4a52ff86be4bfaa6ed4dd186955c62c887c8a803500404c556f8df63272ab6c5fd09b555ae2a48bfcaad310f42c386aeaacf1aec4735565897a12ec0094ea586ce3a92ab1c58d0a4a1f642ef94d0aac3185435486a702de1604036555f82ea026487184450d5e50a40cf85ab0d9d4ade1fd92b6aabb22dc225519f86be467a898c83122613c569be8f14a8531ae4a14555b9646197a54fc01524162a7aaacc58b105e1f62987c4a9261d3f4e3318fd2aaaf12ec0085555903a3ab2aa9c587002948460359210aaa32dd46088fed174d553e1728484aa9b183c357817505660abc02085532a97185400a81730d5d55260429547836e49e2a11c00b284555167b39052aa87))) (q (q (ReplayFast.packedGroup 6 0x1eb4729911726c63994b4d860f20e6133435896a32d4b215ca158c19181e23044098be3177a2e3c5ac8bd1019a298c1d29000ad4731dc36086bf07ea247c19a95e70a1212cc0f3569ba22e4d8c607878f2c4719dc60c95ddaa56204ca8acbe327ab2a94596965317e5394e72991178f5a399488b87ab07ea304c954c6bb2cba4aa288bd3631cca445c5df8c1d17ca2ddc5c883471b3a2f4c22783dd134a3bc458d86bb181d445e74587ad20e6183c9b18e650f5e59746ce84cd0d82014c474844d0e622f8cadb8b75171e2f445ac83e31349104e20986229d1739943d78e8b2bba31fa745ce650f5e36746d093630f1e445c74588eb099a239c22685fb0fc62ef49db8be32a56368460c87310a6a415c9ea903b068e4912745cd9d0d621b0447980531d15445e3fa8b1b11d21ac422688f39f761cc4a95942f17c6314c479935f24324982629cb9b1702415488b48f38e6214d482b8e3914f615244f888f318a550bea9594238c422ef29b1ce650f5a1e3caf294232a2a5a74a178c0f04ca5a5c1b5814926c55456a118e652d2e1e3c5e18c1d17d25a7445d8731285e5452a11ce652bca508c60755e58d7631fc473800b0b5a16cca489622a6c750acb4d41498802366462395e526c631dc6a5814924e95a6e9d18c19177a204c39888dd1bca29a45108d5d2b1e58343b688bb082a22ec510853519922e9c3ac82d303de0d344bd896ca85f1eb42008e652d16135c35f86c118ee19bc005942eaa2b5a5c5d6834d186223749d1936917f259545099444a8471eb4b4e84011cca5a5c3c7969b28465454b5196a50d764aa67ce92a909995a96ac28da12856304460c8bd1177a298c5348a211aba322cb0656a394263992a8ad69d28461eb42009514a8470d5c732860f1db6284c2668e450d7e1b0463b82272845545639887ad1cca5a5c5f488bb178630c446e88c106ae1e3c9b48bf90cc64d3c6929515001611fc35f8ca92d434dd4714569fad2e36641fe902d08ee311c63b92af2d270b9c93a9693071d5a7673296970f5d5a6e1ab83eb1b32311c2dc91a105ce31dab4ccc1916ea2e9c59b8bd0ad2f4cac63b92a49ccb3994610569586464ab2b49c0af01bd5a4633881e3081249e404291bcab0f1224ac341a5842e06922e5c60f0b955a3e69d8aeea447231c911568d8a6a40eab45c60f0d521a9c59193fead132ae45a08c2f17fa594cb43cc2f102630da9e6c08527995a16b108b62ad0716e44055681921224149ee91eeab0b51144078c2aa783004c9e05387984a2dec5d693872b09334e669876aacff045c05e5601807a3372732ce650f5a597460b45cb9212172c482960123ea0c4c54f567da8ea2bcab3dc2df05c20e52732cedd1cca1e3c33b8ab9168230bc5f68bfd2cf624144069652acf739946178b4115721e3c33b8c371026594e2fe88c70a6a198ca9b93d514561fc43f79652acf3131c8f3920b19b9545663d80e52a29502629a9408acef01a403585850d7249447145673842202fc9ec4e659cca3082b38c3e121d939967328d7f186e1eb43988bc71cca4e0c46087ab0f1e3b745f68c172b2e59745fe85fd0cc659c4b3396732c1159c65cc944d068e59c2ae6ca2f01de0f6cae68a06a0af2dc45e68b8b07ba415a7cec6711f39115e68a8456aceb25c44b756679a9a0facb0286710c2e1854b339168ace70ff42398e90a9471eac024840903c619c40aa872b237a070ca51567192962874664566f8d7a0382a8dd66d2a362f7ab36c6630cce2d4ab35c53520e159a60f1867102aa46f40e185029d2314d46928343129628744f88cc91d2218a2692c53507220e3c05f82111a49599e8bd966383fe00fa0c3c18716e1135e30784d70cb158161f5870706ae52d445c8e030e9251d2732ce65182d41c6021849f07b6159a732cc210f5a3994b028ef10f561e3c33b90712cc619ac6a688d3079e2fb45e38b7f17b641645cc5665889e2692b31cedd1de236845f68bfd186e30a455c8b410bfa198c2a493cb0a6a3b9c3b587eb0fda28acb29cd152ca638e2838c7ad2c0a3bc43d5878f274641c4307922f0a7e2f1c5bf8bdb2c362ec2b30cbc116f22eacb0d8bd4a0e341c45fe565f8cd62ff289fc01902213996b0287ad0f561e3cb2e913f17fa30846d08ef1275a3b7483883f1178e30dc6148bed279639942fe86630a9228aca8a81f501ca31ec5cc5515a1f218fc11889ff078a0d0c4f25459a8b22eda89fc78f0f5a1eacb02965d2a2a44fab29d6530c5144fe89f8bfcacbb19ac30789c509af195c59184d6a27f44fc8388c20a27f12c425991eca0e318bc6d08ef1275a3b7470b9071131e28ac5e38bed227e2ec2838c62f1b42595cac4881d0bfa15245bc9071175554563d6951517fa19ac30789c51492175c26b561d97fe20745fb5515984258143178da12c3a504c76e8ef10f1e2f1c61b8c2917da4f2c73285fd145607d46b98b992a2a3322b2dd2451735595e5f3881d17dd587604280690d7215f47145609978e2dfc5ed961d176158163d68905121255bcb0487ab0f1e589cb02880d17fa308476e8ef1275a595c5e39659869a2ec2b2bd3452caa17f4a8e935eacab2524640898eaa3b2f2c5d0961d16dd02a61a687310bfa2524458903b190214dc297876b0eda3bec2a7823f194602a462147adaa3a1eb22e5c5cb12095476a8e8c32aca7) (ReplayFast.packedGroup 6 0x2ecc45d834d21e20bba9c2c5ad100d4d8e5fa8da52bb93b162e58ef327061eb488b8ec506fe5af446883f528564f849d38c18a22f1aecaf28c7f11ce0ba47148a2326c61202762d11727061eb426688cf11a2239c47582e90c1e3bcc40394111d8a288a88bd3831de6172c3d693851ab2445c9d1942b2cb24f829c2d3830d7e1ac477985cb0f5a5914695969f001623a43f193a328564e1446786611b2a4e1ca9894452cba37945de565d94ce35c629a8d70a70f30c460e9445270d4e169c28beeac8b1ac42e593830f5a591488bcdad18ee366417182e70d7e247c20395e7222e0a5ab22d52b1de2172c9db8ef32c8a30645de8ef3288a183c2e58c1328564e8c9db8de514d2299c6ae8a37181e29dc29f93ff0d5e15c48d78c10ac8b50ac90e93a3268e2ef45f1954517e617f44f2894b14ce27c49c0862716ca03345cd4ef3a7061eb477991399636409635d91389de74e0c6ce9697204a1aec63f88e71446014c0cb81910e5217bc7795025a7061eb4812860f22721332812c7ad2cba4e0c3d690252272367447384cd11d6014c3ff8615032223443558ef30816591c04385cf1f0144e635f86c118ee014c47482e120c136b6a9593a31b5a303a812d3831b3a5a5c3d690250c1e2344266840d0d7e1b0463b833700a641868308890a04b1eb4732c673119d172e9c187ad11a244e42e58a1307fa0facb4045cba706241448483131cca131c2e5902510861aec63f801115365aaa2e5d3831cca1eb47d488cf2272172cb2086729ccb4e0c3d688cf2272172c468890512120c4c4068677268a5b4458384c9037e5aac35d952b0ce6102cb228e651b2a4f5460756d1a7061eb446791390b962344b209681282310243395139a706241448483130f5a01446bf96972ade367489c84c9282206e435d900d11cd44e646883cf1f5244e498584c726e64b848c0801123be499c8f0801f14be17f40668a51089e231c39c88bf2d9b0de4ae889a2a8234e0c6ce96971afe01443d688cf11a224144848313090e203426481bf282217ec339952b079e102c73296cd16322efc56c8b85173a2dac29a812ead9b487473296cd17a62f345ea88e124755b36778921d268a5b445c88b8b17262384b6656d19de248749a2844f2d9e2384ae888b1134626e485a96cd296d5b3e4d28b78ad9b364cb2a4e65a68a39945f24f019e022f7aa08d56f1afe133435786bf0d8250442c880530036148c75388e8a7e730dc9ef93f2953f2414484956f10762a7ab65c5a30d6d45ce8b98b48a2b703341ea915aad930c4c42a56c78ce25b126a0c6711a812c3e3388b0ead8b102c46b56c3ad660f645a545298a523fd2b60c0d9072159764678fa90ce5596620588d0a04b40944825383982e59749c1545f97b630dc61793a52d0e517c53b538397da2ff46108bc71dba1eb433b9659186e4e0cb608c2f0f225a22b60cbfd184248ec1a6834717625af45cc523b8cc617f4463923aacb330844638bed16822ae45e38edd0f5a19dc482880d119e19843c99653185e35fcab793ad2c065962b5fc60f241b19ac32c920d245d3f3e3388fcead7b0fac46842ef869a0f6417756b997ea198c5fa8b9116ee5ae45ad56bb9122223c3fc8854acb33b74b2c85fd24771cc491d56b98bfa5ade1f08a969e3b0cec14e829f03fe4a1c116850905ce3c72b5ac33b053a0a7c0ff826306220c3c44787210a0d0e061088380ad670f441ea8b50ad630844664523b9292320491d555b869a43c44d74a9f8c1e556c54f569d869a27944d8805eacc707d4533517b86ae185c30a917b2cc627e291dc5fd0e62252464a85350f2654dc99a8759101a48eaad4c0ad031e037aa8ecb51019a4002a8ac7311f1539965db8bdf0e6254726d6cbe318322e3c5ba8c11174e1e54aeb49d58b7216c444847ad9cca36b4b4e87ad0d7631fc47382e92b5238a4240964103225aaa3d6d69d0f5a36b4482880d0f1e19dc4ea87ab0b962e3ca8a8c0ead5f278c2b75515982622f4a8a56ad97222e2490f8b8a93ab27543d756ab920a239c3e586aaad1f0c8c10e92acac8b2dec5e18c1d172a2f5cb479644ad532dac5c28bb5262a2f02b52cb8b179a2dc498a8bf6ac171f945c954119cb65a92812c909098e0c4c421930b20492756b4e8e650f5a36b44828909062601446bf8d9d10ea3274024960b11d21afc360844d13aa132490a81b9037e5a940708e4b119a5042725ce4b11a55a9600c86172c8e1aba4eacef12272131c985937313aa482c933801114be22dc7018347142e0f3c4d2569d9b5a39943d68909120a5a5c50991ef0bb65a9435f969b00165a740a494892d015a9e1f59168ad4b24244738d392d415a6e35f8c770016588e17388e8a6c706440cb8ef30d56173c39452a9821a380a74dce9b148221c26d6ce6526c636b435d8c7f11ce56a41748e29144612044038e8b8322065c729c6ab0e52162c2fa4e2998fe1aec816891f195216cca488e289b5b394c9b18e650f5a3a2c6d687ab2d16135c35888cd0cde011c95496a518254aa663b86bf1b32247c19a82e72bce0a5488bc509282606e44b251099b322c1c8844dad8f5a3a2c72993631cca1ebcb4584d71b3a1b04337805311d21134607921d0e622f8c5ba8b8f17a236b44d24e8ba6c61eb43c78e8b0f56303cb118c129d173a2c6074e538f5a399472983f52552)) (q (ReplayFast.packedGroup 6 0x17cc4638bf28be72ef42f980a70da219dc5f188bf1d86305c9978bf3117e3b2a69dcaef1a7626ba765c79127aa542c29a885913fe35cc765532f97f200b63c9802c9d87029c2f98be30da20dac33b8ec3265e2fe49b18bfea65f22fc2fe8c192cc65292761c0a70be62f8c36886fb0dfa4cbc5f98bd10cee22fc7618c171f5252f63c7802d8a6a542c53d802d13fd3b0e22788bf182e304c76194bd15b62dd2a5ec44f068e461c5b496551526121c3f28907108a52f2761c8bf081623443c78ba727aa12241e885352a1629ec4ff8a070d6235cc4938ec30eb14cbe05386fd0df62f8c3688bf317a24cbc47985fd117e59644d195d1182247e4ae3532f96b2113c7168ba6a57f004c52f40d387a239841bc821701a53e864078be691e70fd47d04127824e2bba2f9c5f3177900b66b9802c8be7029c368834717c622fc2f98c1717e63eec4798bdd2273152446e92be91e73eec2fe88bf068e23cc3d59139276e43f2479c44f06d64cbc6c986b111e517ce0538be306d65b0cae785f3179a415e22790568be71b441a38be3117e1bec37e8fbb0be617f4b2491df10764c342a484c52b763b844709660ac934cbc3588a7aa65f364c45f836b11ce2c6cb2487e3143a14d499745f397fa47b42fe883b0a9214d43c9950b120e3b844ff830506164eb46b9892f0be55b0e37e86fb117e1b449a38c172d862f348ef8b510bfa20ec98684c52b762e7c7218bd4ad872fcc33988cf0f565964b51c9a31ac2542ab24c36b11ce2c6c3f18a932c91596622783470f822bbc5a455cf8f565962879c01900360da2745c7ab111138a645f90f2814f029cb5184d70b9630ca3d6ca3b1291172e7148d98814f135c60f87312d46135c5ec8bfb17d61eb40538bc5183e2cf455a86771d1630b448796c2814f5a8c2e584d7178a2f645fd8beb0bfa22fc60f935d167a2ad43d686771d1630b4ae780a72d8730d49c196bf901a594a053cc2d178a113c1b58007014d573e61686bb178a307c3da87e52c82573c2478c349d170d1c745923aad6f12349f156a389ae3052b4ec0cf0c4d59e63f8821f198902a645d80a8acab113cb3c56539176594a70bd3b71c2d4cd64639334abf32374b2a515d917e4572aebc8bf2bad4e06478938080cb22fc0324b278fca2c9aa5dc6bb2d455156a2a8a48a7a32334a5d51c191b647028adc34522b545ee307917aa553005c95452dd86ce4b7295ec6f927a149ce26292bc9d43236475048e591ca3c4a23ac47524e53f464878fd0aa6f1e4ca9b559591825652a13c557284d31863cc8c60a82b1d24a0a50ef917e43ba301c34b0c05523e42b948ea49f0d8c92751b988d646e28eec83d2bf21d0c88a83a3120a1c048ee5681a656293c952537d907a241437387430de2241c0e391dd92ca1e348ee830b0fc24df42d69254a683231c1d580f501e64d02569d18515a502a646580a89f1323247c44e8791963a1a82ec66520b9159e3c98566acf30f74b4756538f3a594aac3c8c92b0d385e6e58e169fbb237c7ee53358cc64cd24ddc8c5137557be45e95ee8c3722f430d53e1a8564f82753d2971d4d48ee45d923aacab232cb4e561b918e5952b04c8c72c114576465915cabaf2324aeb4f359e6a01b2a86c8f12a1948f60ba923ca70336849c0406591960192749c8c31d252c9e46c8b26abb322f4aec55cd91965732828c8bf20a152ae46094aaaa874d14aa155ab80ce56aaa2ac60f28a952ee1f894ba99674f4c65955e786b6329a634c3e118d106263ca8188a383230c8e0450f9186143a693c8c11a4d330646e8cc09fd323747f4515b917e456a954c363255153be464961a85e31e4417854a3a9463f3a4bdcec52bcd0096012897aa5bb22d4a7752bd90924b72892c5fd22494a4e15f92929d43230475048e591ca4af2910c8bb24414a0e0359282a4e7019c939518f917a463a6e1c8bd1b85018e3cd8062a1bf0d6486f400786d6001a3e0c8bf0f8157f645d9222abbb0c4cb3c559d9186567279bc4ab1e6d54de4639536924b232449255958f2a5652a9cc06b2a71509e3a2942698c323246305405838e5012a0ac8b32829528630a94a084a70d84129526d8cd25ada410c7391041263e463898ea4b3232492c5269802649b2703c8c524d118b61a28e068c07180c31655c580ce571277bc8c11ded542e331950aab7f2114afe55858de6452aaa2c3352b7d523e3b2958492a720044a949af919226ba953c35b254d37e63a38df8a6231bb49884fcb918a3f2a8dcc3572371412e12c904aa90f1044aa253c389aa5b0a9cfc6e32d7d4e0e37389049bb322cc6ec533187ca4f0a929c5dd273d46663769330a307021c9294ef3886e521a0dac1b5291d29361ac8a4c8ca319448c14ec585d24662745c8e111ba309c6bf8c3489d3023c04884e885f7205c17d876c8b9730cc26bd3831d8a284c9c18ef31d8a3a2c5de93831de63b147458c0f1de64e0c7628b071d16172ca1595dd09ae19bcb408c132a5623044098be317a22e3cadb8b59089e298c6a487c0ad03172c9c18ef31d8a3064745cb070d76579463f88e714463a2c62855dd9de65a0433b96d11826303c3c995dcada34e0c5098ec4ad571cc460756818b9630627f4c48f14c63fa49f1565d917e07d2b22d5a90d515216a428ba8aa632f7c5e58b5305de2e829c3cbff17de2f245b28bdd20aa) (ReplayFast.packedGroup 6 0x552a97ec845057a56fc3a4911b8b1a1f8221fc6fb2236162c4218cbd277a4efc35792112d0610fc3ee52f1a4225a0a96bc0a72467465460b52278b1620bc2e68cbd010147f61af83c723fa0f322e6c7490b9944e62c682bf00f918960a48c2109ae1ba43728625029244e45f6462587fa341c1ab92f1078a1c5c3129492a273052489c8bfca37b0ccc41892330a1211ccacb8f1aa273135c0a48edd0dce489c6d086d10bfa542c4ff8bb1069a45e2751c671237900960128ea3170942e61eb912e9d47135c3738bc9176e2efc5dc8bc72d2e1aec4738bc30fc6204cafe4025a0ce135c3738da10da200945f28bf517a6308c2fe88bb18425a5c35d92fd183a496c5d4890f1de23e62012d06709ae1b9c6d086d11d4644e4b4b86bb11ce496c3f193b7257e511497e948725ae24045728bcd17f22fdc5d18a69121e22ec3c890b9069a28846ae8e891e12331477d832100494bf635d88eb001632a492d84d70dd20fac7ce917b15354b5ea4380d312014afe618879127d544e65fe84d70dce489c3989138a44f237461b51399d46135c3738da10da244e49d2922701a65292913c4d70dce30da89ccea309ae1b9c6d086d122725af48d9878f2cce547a89cc5fd1dba44e45ed8bb1069a44944f28b63136235044d787ab16fd44e65ee8bb3270e0d346a089e50f5626c44d78b809d47135c37386d117962f7c5f788dd091e2fb4b4b8be9121e152475150679716135c3738b8917222e6435d88e70fc657f45cd965b1636419a7ccc8dd069a3e627c9c9f50c4d05260a4969e9cb728ac92c46418686489c90e40a7981e029c5f186411cb6305a734c4c525ad2a4e5528b2d1526304a72dcbf30cee2a945968b8f1826284c549cca12ca527a65618e4905dd19063208c1692fb0d34b3a8ac28c835a5c5c74607898a4c322bcd60917f9144696b9604814f029c0168beb183e2f1428886070e621b9c61a88dd068e2fec2fe88bf183e2bf49ae8b3d0da219dc0fa901f129628ac5338a39143a30cc6ce8c2d1872204c53b959d1202153484289e90af217246134579a35e38042bc4607805a029c28886e7178a2fac5fd85fd117e307c9ae86d10e6230d45ec848f11ba07d453390a3120230cc487881d0d7630b458d8c268a2300b460a414d87e64c22016c0a7029a00b42888731177d14462888e5b257d144645686e71b421b94368836b257e1aec63f88e7089a0ba45118481032e14443988c1d17ca308c5e9890f294a29a44d387c116b619c497e451196363bc2069ccff2a1500b6053814d0dce3684368802d17ca2fd45df8c23117e17f41a388dd03ea252c5338a1d1346034c6108b071b3a306c6458c1c81a70d1c5f2836b17a6113c85187c1121e2d6c60e8671296e1eacb62402d814e053437386d1005a2ee45e48bb7178e1aec473950b140632040698bc31026181a069c7e3176e1fd4ac495fc805b029c0a686e71b421b9437486d10cee0d1c73486bb11ce23ac3f182e901a62c1c6ce902d123e22f49db93850b2e16cc75b8641005a2c945ff8ae517f23694b0e8bf7191614d49108a1d207614442a38d0b196e2404abd963e8c834edc6d08bdf17de3b0c5f4965717ce1e444be86610ce24f9c32083f109623e4a4becd070e5a2e84a2c81e312022d4c53483d528c1034e35d88e711d60ba422683471b420dac5118481032e034c54985f50e5a19c489c897d11ba5a8c9b15139868e2ffc5e68bf916aa204c3e08d491b8125f645f897c95272f2c5ef8bef17d223742478813120229a46ae86078f2e263a069c6bb11d60dac47382e9090205fc22687e3068e36843fa88bd276e034c3038bff179a587424785350f2624049d48a688c0f17f489c40d3917a0d1c5e58bdf15322b845f796571526123c5b78901236629a45d089a7136625b41e8911f0c0e18240694e69814e053437386d11cd125f66d08663068e17f487e41579f9e078c20486710f5601248de815702aa03fc90580e1066612c44be4f1d880e3c7453e4e6986d64f4c5f68bfd1b4217f461b81f51cd14d8e5ee87c116c93a2e1988e8a829b5aac0a652bf8e6230828f8c40911a1396e5838ef0858b223c1628888829b053460745f3943a322a0a6c0a70be62fcc5de8be30bfa22fc0a68da10da20d1c72d8b07276e44e64f28e6993fe542a72dc8bf0da23eec89c414d8df61bf40a69345118e0fc425a8d0725c2241c8f38307078a0f2c2838363027a3c3a0a6cbbd257e1bec37e8e69117e1b441b583471cb610248f88bf925c212dc48391e7060e2114283850117ee07744708bfd1b32234448f847911a636943f18ec50b5a053475b87af0a6a0a5481d822d0bf638ca8f8c409117e305ca5e88d09cfb12dc8f84e5b8dfa1bec368836b1cfa40b47bc95c71b322c1c25b8907060e141c2828407123e11e4762822f0b5a376454dc6ad1cb62a6a73ed34717fa0d1c45f85fd23da589c5b1890723ce21149d68c2913ca390c4ff8bb120420fc473e4e69976e2fa47618347096e241c40691e7060e2fb46cc902d117a1f8c3c8936303ce102446888d3029a58343d782951456084473453638a0e14141e78407089a2b2c5b752bf9b3a2f1c1b58d9d27a61b449b192bf1f762ff489cc34722714d8e6ce8beca27344e461b532f96ca2b0c5d952bf8df61bf47658d9d23d93b2e25b930c9d87004400a92be8be7)))) (q (q (q (ReplayFast.packedGroup 6 0x1de023942b1832303c460952b182601dc60843c184c603f430783c12c0a149e60c942b2a564e9ca1143c181fa098c26b86f90dea0fd41e0864b2b6a0f241e588b506c20d8c267830b0626446c03f43c187ea03f413184d70da2183c95e88d5049a0f0438383571a5e173408691b4878350aca958c191826303c81488c10f1e183c409873111ee29a45108d5d0a4e1dac29f8ae30cb651741e094549d0b481460e87a316ed2926357921b0d51098e60b92d7285603f430795bd1492306474282cf181e230413186d104fa56fe5349163944241ca742d42b25ae03f430795bd14923064a228c0f118219bc3658e852b4a458c5e851a9890e46a2ad2c35f17d210fca96848708da52d4ad48444a2c722ec6098b75182214d47e4507398222f8c6458c1284c703f4337860f2b7a5a2c35f86c118ee41cc94b80df0a7e098a839cba717a2303c3c98c110a2f1254a0142638cde011c9ff865f0222020c0e184470a2e54e45398a6504c6458a742c60f1d8e0fd48ff90731d0a50fe37a86f90c96405c9c350738c9a3dcc28f938704920202742c3f523fe183c763835f0cbe043c90585f90afa148c94b8081041a112434e84cc8bf31a9c2f186bf0bf1292696b80fd0c1e41cc524943f0da21be4088865b0a7e4e8ca158c1904fa29a46ae94451de23a14607543f8c1e1964a1f8e1502221abc3548085243529265248e62ab4354b45f4559d84225a9a524c0fd0c1e3b1c96b83f511aa1e3c8ff92bd2856292460c52bd8dea1be400992bca3ff0d7c25d91fe9493183c524853f0a3e3dac71b84871822303ca01d40304dd41ce07e8e9520e60b3aabdc7e51bed558e1e883d716cd557e5c18bab173e2eb498a8b688b7723b42dd9296a9a3582c5ca4ded87a237b2a62cbab0fca2eb2a38c19b01c509f613e94e104fa3bdca7d544997562e7c5d6959d16d14e3e9c788ed0b024a5aa1fc60f0cae196428d94379c2a1abaa19c2e5045d4cfe173822ea67b183c32b8b230d4d4ca6174848490170ba44054d87820e361a991c5b70a7941ce1af9073020e0fdc7f786f52aca380a96bcc1724bb57cc97e522792ca0f228dac03d007e0f228bec66f0c1e41cc0838b2f0dea3dcc32d511daaf650fa7b6c5070a02065c0f340fd81fa2fca702c509095a35aa6efcddf11f11f5e78c844281fb03f43eb8dfb9b3a305a63ec7310f263492549d2bb11c91f5e3eb8677181e2a4c5f147d781fa18e65838c1681fb2fcc96b80fd0a235a5c60b40fd81fa029c96b8c1706b211b447488eb1a7231dcb4d82dd1d4a52c221fcbcb17d22fbc5f38b2716dd0b3ea158c0f2d32304a13ed44511fd03f605392d7059e5a5c08480fd22fa51246bf410986b21d2c15f8f35267a20bc00981730892577c8d140fda5ae0b3cb4b80a706b23db431c827d1eb20b3c05392d706b25a5c7b688b30212581431c8edd01fa09f436894010d6210fa07ec27d0da205d44598da106b203f40e39097268e3ae405f87c90d622fb42fe8e051bf615244f88d61290909f60ba88b30fae31f435741099eda22cc96b82cf2d2e029c1ac95a10c7205d40848f59057a1abc2c292468213029c96b8359059e5a5c7b681090c7209f426894012b3e1ac4368843f97da29ec610427d814e4b5c1ac82cf2d2e3db431c817508021eac46a88b301fa19ca084c74911665a5c0538359087e042425d8510821304248da84010e920d6400894010b1609f49a993231d8a51d43ee843118f509f6084801102ea22cc2c586af0ba646d43d584010e920d6488e8ea507221f3ca3a888b04fa337288ec109002205d42c586af0ba650048da87ab06b20e3476280bd2652222c218827d1685042625e810918f53db696b80a706b23db430b88b89c0b17f470240fd81b203f405e4f6d814e4b5c16783592d2e18e279ac831057a4cf231cc5cd087f489c03f94c4859f029c96b82cf142610fa167c0a725ae0b3c45987490e9618e460b4e6f9e3208a41728ea48c730d642368e6f2bd63ca401f807f00fa00f431c4e6f98ee24843fd8f34859f029c96b82cf182e0afc00b835908da46c4953844902de3144a5894372bb50b3e05392d706b256fc92e82cf1eda0e3c1ca84032b52112473682b7057a1344737808500fa501442980db267e01b27b6d1a308d216147378a590c2e05d440586af223a5342167c0a706b20b3c1148f1905ce0b94a1b8442859f029c1ac8401044e39bc52c861702ea202cad28f6d223a1c2ca6882cf18fb16148d1480b90165a0c63e4f6d82ea185c1ac92b12b3e1abc21885852abe0e42737c58d0c2a39bc40596830b6e017484a8f6d0e1539be30a858d1cde558ca389433240549761ac95bf08da4974671838f080656a445c85cd024a185c9d5807d09a149761ac95bf24ba08a417394371e51497623683590802089c1c88c7724ba2484ad487fb1e6a049430a93ab280a1342adfd09f0b9a00fcb0055bb8a924962acec3231e1155ee34e8446aa3f55bc8f64ed5a02e00549059187233e3b52a24d56f289152f687182c2a94b0d7c1e2459d918e15342ce5461892243d29eac6fd277f130c48453a996de0f745d0953b068a44ba9c3c35f1c1d4b5e60b80a725fa57cc96b867717c654ac6078c1319421e449ea52fdabd2239a21fc43f22fa47b42619386a2fb4bf41b3817522f94e1e0b994df01061bf4b0c93098b1a) (ReplayFast.packedGroup 6 0x31b6790925128523b1463652519bf655743544f2186621eac7458891061a0a0c38d8ca5088d0a0e0418087061a479c2258443053205bcaa74115807a098407e803d0f565b1c02391b3232e045426891ed0bde3c7c35e9429066e3cfc16e82e726520a647908442822b00f43d580fd010a05cc08a81b9050621546f987d50e52221c44782e328511f562f8871b2b050a0e07e803d022a121c0b987ab2d8e46cc8cb82830ff250a4145d46d0fa10a0e07e803d022a2a6c07e803d0f565b1c8d99197119e23443ea833705160a0ca1492510132535ca0288b3116e44e410747d581fa2a6c0179591090e05cc44488910e361aa4a0287d5116e1124a36c44d17621c865fe8bed1732456c5b1411582e602143d596c72366465cacf8a9f022a21540e488cf0e3a1c84a4895830b5a221aa1fc305111d3c7e394818d03ca1aa40cb8f1e9bf7026415c82af2ac201fa2e0d1df25c23b0c8f09187230255b4797432b8ce2233a137c651294105265fe8bed18422d045808c29279647b45bf8b630bfa152439c82ed0f36010c1378cd31d5a28c42e086df0832107a01ec0fd007a00b401290670c4a05245e3403d81fa50fc37286e9007a37ec38986b90d7650a48f6832b2b8537ee01e867723ae37ea95fc40728d93a8e20481e31d4517360ca85088a2f1024b34427d9a0e12a41f887170a0e52941819492807b03f433b803d0d7637ea01ec03d0b9a145ca1f86d10b9a4afc01e80fd1b4223ac473844d08da1f8ca45944527ce525c534827d1d7257f45e9890f1839525e9f38a211aba4dbca828c8b2a49522e33894559d2a398a2e6c67724ba37ea01ec6771bf600f4a1f86d1257e511477880fd0dd21b9447588e71f3a11c423692970b5a16cc3e490a71e1e19842e68a1b1d0a3ae4a208bcb121e2fa2a20cdef2d713ae65fc890f17992a8e45488d917ce5b3c5c94a1b86be0fd49c38965078d17363e48f0f08da1b4495f944506be03f437486e51b42286c3568433078e0f3455183cf04623a14ad295231d425ae201ec35f01fa50fc37285cd24ba510401e8eb90e96540a95fd2bf1845511e4d18e609437185430b86512942121cab28a1a807b03f4a1f86e90dca0d7c763909f0b9a1a8401e543f81fa19dc2c38dfaa8073a543d753e5ab962e8a714c3451c514c262a4823b2b99145e9d28bfd184230dc6178bdb1852145c5d851fda8524ac2899c35f0b9a384c52c81752b3e1abc2c59440a213511447c4a1b94a2007450d8a6114a615243cb9402a18319c439145178a921e5c28b403d807a559452c403da9be00f4a3d4dfb9dba37ec5f6509b837202149ba90c10e4937ee61087932d1230826d6cbfd18422d8c5bf84db17612a7e54d81732b3e537c03e4a9b81060214984448582e6020c1af84bd23fa112c871959f088a040ca149561292a01f489c82052b062d0c03484848b0f1aec63f92fd23ae11c494b85b319521ca439194d70ce2079207ec0fd0b0e1bdc54f80fd0b0e1bdc26b8c170dee241492e890927aa12fc8f78cb50bb6426a2c3c0771bf6161a31ccaf31172391496945878c7203f42c384d70df201dc3078c171b3205248168ffb1ef2442454d8c771d8a0b8c28484071b592a6e4758479270a2a6a884cffb205a1be437a860f1a0e0dfc32587af226652ec9f2944722121ab231cc63900ed3db61ea8dde9da30ccc2588f6c9c9b1e54aeb4e0586ce05d400880bd286e066c7264c67955a2bd459a8c668d97010401e865e8b0f305c03b86cb0292161c5838dac9a4f2e645d8834517322ec45b1897b87aa24a2472c4070f562342365c0fd00ee305c2038d9908ce475c7fd8c7712f60cd4702458780ee12a42c3835f07e203f47f794a50c1e3b1c104825d06060c242258ed10a0d16d647291d68b0f03f403b83f10246043c254884b294a0d7c7f7860f1a4e47fc71b90172916161c2a986af0d4e05bca5d86cf0b6216d42dc85e315c61b2c19d87ab1121069676c8a7f27c606942125227820e0fdc9138feea437133ca495025977a2f445d389af16e93e165e38bdb16fe26bc5d8451198421cc47c2407780ee144407e921b09ae1bd403b943f182e5154a4b90250f5636b2aa8c9a51701525e30788eb11ce288c02981910d5a164400c801b0a460da476d545d8f560f02a2ac0fd2436135c37c86f500ee2c6c63b86952b8a571aa1fd21b00ee03f48d9904d171e2f8c5de8c0f17a22d645ba95b7089e0f8c8375437aba61122a11c891110e0c1c19e52d78a46147c84d52bd981e2dd43cd9550a43748cc03b52058202196a8f5cbed0a6a4d4288dc10f2415426e30793ff0d5d3e163c98cc89c270d9484d4d2787ea47fc69392bc99e330a43c98cc919e2384a693c3f523fe50fa167c2110531098e30786570cb22c8ca1b407784c601dc1674c7187563f2ca4b4527977a2f8c5e88b59171e113c3e043c18816353a131c07704c6135c36883c1274650ac5de8c0f17c62a945968bd1182630645d38b5911ba3e1424787310f2622ec1ec834d1a4e29a463885271f3118065e58b5307b22e82293c6011366271a1e0d12b01f901de03b80fd04c6135c37c86f50782192c2938d2fa23633721e0c07704c6149c1f587af11a901de1fa83c101fa098c26b86f90dea1b449e7866f0c96011c383878f00ee34bc88dc96518f51c1e383824d23d60f2a383d0170681)) (q (ReplayFast.packedGroup 6 0x135c307922f16461abc0ba866b267a50a4aa6858717da14fc709913314b24e8c96b8c5d0fc21f8c4068ae3a442308253ed5a9089121560dc872a90133c34a1f84d08fef1ce43e347d78f3238f2390d3a5186e30bc5ed8b7f164e30a238ad4371d4a0d9403f451797fa2fb455c8c3716822f6c5d88b9916c6145c67d866508b611644d88d152d0a5b2c6594639868a3ce2312ce8d00bd17065cf890f1759145e5ed84950e4113f6a38943682af2f345cf8b51022b17f45594109805a01fa01ed4290b2213f2016c3671999009607e803d021200b426b802520ce1b4437286e907fa18945dc8bbf176e2f2493386630f261cc48de95891bdd042607e803d0212055c1ac8e2f08c20ff41c885c10952145c02395a908923c643d581148a2f3f3c28b87ab009117062308c4f0a06078cad44157821200f407e91970822055c254814923d513d62f786e5111e0ce427a94290e510a0e8c092e123c2420c8c38f2f01de199406683d500860d1411d895882af00f407e919702120a0c043808302ae052479044fd857210e4a6986ac850700f407e9197021210440a4828323d512761a2961a85af0ce4a14872909fa2342141c35f07e23e7409183c5205e47ea12fc6e50dd24cd20a4c7ab1e3a5b1c0234115880e5ad453e4109807a03f48cb828301061c541ac810910620c3418983071de2110c8d185f10d723c7c36881150f1e127208ac2d71121042607e803d022a1c5431c8283232e0524182830b04be04242e085f110fe468c923940b04223bc45f68c21186e2ec45bf823b19e1170601e80fd232e0a0c38a81150c720524185830504be042497b82d78fc60b5a2aed1a308663b142d686aa85af30dc9e5933a82133cd408495970e92468c752807e84bf3c6c44491a3248e3a9403391308293021c2ae80fd090a468c2f8825f0da205243c782d72a2d12765fe8bed184230dc9e593c6829303f424291a30be235040a4448586b239b4221816f02ea3c64a584149a9d6021c2ae808301fa215c6d0888f110e0c04196848521f650a4853866102910b5e15e9597090a14f4afd817505ad12163fb8f2b0a7a05bc24e82d6866340bc225425f81063c7ca1482af065a223418a8ec51e16110c1af825e85af3df4571807e8507045401e80fd232e20242e082d706b218e4198887b05061344acf8f1f0d721af48d187d72a790a0e43a807b10f60214141855d10aa06e4084959715c61ca48d1807d2bd650a2198c0fd007a045416b8639232e20242e083310be217bc43f91ed23460d640b9848508921af4a148f19056e39fca58433186b2465c79f8cb109a2567c1988f1f111a1ae435e942922630b9ca9e4cb186b2021465881b90e521cac35c86bd285219c44668e7f2a7a08949d94cb182e60d641988e6d21c6112c446846b285232c4a6b4f3f8212565c91a91a32b26223489884d1067a57ac03e463986b203f47ce966707d645ec8b48ec7040618e216bc0fd007a465c40485c11e7e0b5c43d88752272134404281b910aa1ca43958a9b0d7a50a433880e32b46384c91e807ca27303f401e9197022a43067ce8f2085af03f401e9197022a202420882d723d512160b9809929ae560c354913911661f6a16bc0fd232e0d7c7ce8485266a17bc994888d067a0b8403382d721814ca62f79197090a3e741af923521f6501499490c183ca1124394869d0d36510c763851f0abd3cfe07e803d232e045440485c10822567c79f887b05063c7ca14954123d60d7c7ce8ec702260f34104825c9e7f03f401e9197022a20242088f3f23d53c7e8608f1ea80b3c94658801b0026157ca215235ab563caa79fc0fd232e567c1af8f9d090a0cc499a81130bde0f3478f888d04ba3b1478548098dca1f4637491ec8b83045401e80fd232e1c54b5e85c109a202140b987d110aa2a6c084802f280a01f4ac89429234657aa3e8c3591f0217c48d18449246a0b74a1487d11011170607e803d0e2a3504b5e8359022a465cacf833129260a0c2e085ef1e7e20bc78f90fb2852037ca9c549386b23c6c44491a32b26202487d82e729611c5608a803d01fa465c38a8f2197fa2fb45cc8b7f1e422d8aa36cbcb17a657f45e6533b97fa2fb4afe8c20a66b460479792e11d86420c790c5fd24d91c5608a803d01fa465c2088f9d23d50cc619e82d705c2110a141c085153e215208ac03d01fa465c3d596c7008e045437286e923da0cc4141840111ae0a7438a8311111d0a0e01e80fd232e46cc3d596c7022a1b9437491ed0662011c1418f0d1d17223c693c715119d0a0e19886e90dca1eac8cb88cf0e2a223c44891e705060a641b2828b85ce08b208ac0fd007a1eacb6380472366465c08a808306620a2c200829d053e4cec12382272b3e01fc636d4292ac10a2e01e81150662020c07e87ab2d8e011c8d9919718da121c786933b1d163c6c14c82e7285201b4404816f051531b601e81150662020c04380fd0f565b1c02391b3232e233c46883cf18da05bc0c68d271e564ca479091e7201a0a6417394289e433b7444785e50e3637ec2218315068608c45f693571de23c84a368c2317fe14d43c99334a8db4d5c7788da117fa17f44f289b1225e0eb40778b509a4f0cc4041808701fa1eacb6380471b423a2c41891e705064d5c14c834304223bc45fe8bed1dba17f44a589a31a4d3c865d1923b1751) (ReplayFast.packedGroup 6 0x112457d855d2b4e468a57dc0fd09ae006c00b8af78372070c07e8e6d00923c84338909b2cde054254fca9f20152a6e8e9826380ba161c93180fd00ba161c13191fd15362bdc04c95eb00223b145454af79e3a2bec2c68af695372a6ca7b807c8d9f05d473f8098887b01a47a7405da46603f421e808700ba22cc3a287470e8602040ba80990d5e16ac8ff92110d9e0b0c0cf8ea4a3ff10f402e88b301fa1d1c3a2808102ea1abc04c85ab0e86021c94b91fb9d4a3c9497e405d80ba305a899c58b2265474e1b28ca701f93c2e39988111e1544ce41f8cbc80bb44cc1b288b900ba475c34d917c80bb017489980fd06ca22e421e8087010a13448de91d308661a6c47551d3a2fa1aaa8dec5db0bae37e28bec3650d7e31dc94b91538566112289cc5d722c144ce02e843d277a40dc45c9569010139feb0a8e7ea23b185430b94e6887b10f460b46998c2a185c62444d79d1a259465a8786887b03f426b805d01fa40dc21e801b06ca329c76d869921f6156ca3b878d02e6081422492970d7e32a435550fb86262142785c8d91e1541fe9c9955e9e171f14abf8eba8d330d9483f8699057e23b4224816f18a110f681b843d0883185492e94e6887b40dc78588b91d8e10f435486af0d821104a73851b1bf60c4c187878c888310ec583844123d201f478650378c2e53da785cc490c2a22e45a3843d0d821abc220851b20cd0176919805c9d631d143a38a58989300fc0208788968f1a9c35481731d1a146c02046cb8aaa312234ec55b20cd017607e805d0b53305c08ccd550b69017607e805d0c1e2d1c08c959f25e2480c2fc85a91e761a722d4c0fd00ba183c08c959f0bf2480c5a392f10b521a768e9921129ce4c1c29285ab0d9e457ca9482c28b53567c3078a9f15160b3e00a80130d95046607e805d168e183c35f9297059e156432f8eb10bf20462167c6bf0c1e0b3c3a18e7f0bf10b3e63b86bf0c1e32947638edb1cfe0d9496e82cf260e16a434e9066968f183c04c86a9059e17e63a287470d950b3e45c8ec706ca4c1c9ff405d81fa0b3c02e88b50e8a1d1c04081752b3e02648718c768b7730dc5d88bdb1b96121624a872080bb0b3c02e8c17023303f408c8087010a1afc63b853d2a8222e41b2836725ba58cc2aa95530bf1046679d8ca525e10176167811900ba305a08cc087010a1854aa986a680bb03f4167805d01324b74040802f02324b342eb85bb0d562d1c23692a709092d1e78587a90efe2d1a785cccd0462092c78582571b2a113446883cf206e2fbc5ee8b9b176630ac5c085350e660874aec50379b9634e43f1942b21f6419481b8c13223a53ec85f8b7882330264167808101fa32e408c846d09090466167809901fa017496e8081023232e4899877d0bb61aac5a3c8eb08de10e45a35133859e026407e80810f1a3c2c94b857d0bc616cc473513197de2e6c5c0926d16c9447640890fa9dd3095c6fc8d77078a176ca93411981fa026416780811972012402e808528563334678878518e608c478586ab101a372c08c844d08da11c45e88ee903d2392c1e790fb18622e6c6159315170143ee5e8955f092a2a8c6ef8345171d2a8e4528aa280bb026441f805d1efa0202167c2cf182d419e3c487850622214282fc7a9049e1e22805cf7d1082004a78ec84123d90b3e07e82cf09af1d0c26b86bf1cfe0ca226bc0fd01320ca2167c4d7194a03f463b954111724b741b286bf252e3b1c29e82cf0d3a1dfc3bd851b2a960abc18a82e311d11a7663b9541194a149434e85191bf721448b042cf89ae329407e8c772a8222e416783431d8e372c35f9297090a50ac6fd8787101a56843e98c1317e62e3c78e8c109bf708c446883cf1eae37ea7afc81117cd3d5e82f8c189e7f1ccc6294dfb9b9650acad08dfb179a2f745b68b8717ae2f542fe88d9218537ee6e5942b0fa630645d38561892a377a26bc0fd09ae02641678561099a22dc30a855b005e539c79a885124a237ec6ec86a50b7646c499f4f358f1a51dc10294f89e57095c6fc8d77078a21441fb8f5e9e3b4ec45ba4ca58d7e4a5c63b86c118a20adc88e44d789ae22dc80587fb0b0a23b4a8086aa89af22e4ac68ca50ffa23b2167c0fd059e1d0c1948e7f0d7e0262194c7470e8a295a167c0fd0f523c7435886c118ee550445c836506ce135c2208f3f2a963cd412783290816011c1678f2a9e7f31dc28d869d0f0a14644284f3581fa1ea4aa5824f06520a5c1088f2b98262f8c7dd8bf3182217f43ce85351ead3c7e60987e51821110662884409e3b1ea404c8e6d0c2a1a9c354851b02e63a363c491e70f0939b63d4855b1972135a678c5db0bae1e12666c7870bbe1e2262ed2dd1171135e2ad803f0f1103f607e80250dce135c2c3913709861304a8f80fd004a1b9c26b8587226e4e7c3738905101a31744219389267532c62018cc298bb130c627c4c123d92cbe2a49152943721fc9058a1a95c71eacb63487f87ea47fa131c06b0d724ac2012c0fd004a1b8c335887f1ff6341c131487f81fa009437184d715c61b8c307866b0cb248bc46788d3267a2c8c3d594290d5e5534597826302761cac2f7887f110a3dcca1d88b8965f1b8c307922f16461abc3358b2f22fa3dcc0c685ef0e552b8e07e80250dc6135c2c38bed0c1e48bc29f8c4f27124f7c61b93cb15c5313e07e80250dc6))) (q (q (ReplayFast.packedGroup 6 0x26481b805d005e1b4474c8ec70d7a020c37486f902e6071c03e942b1b962bdc428892b22c21e3c3d4853f0a363eec84a86b10d7e4a5c89682a1111e2fbc79f8c2a95ef32946af492b81323b1c017805d0d7a1be46e586e9285603f481b807d0da2419c29f851b212a1afc94b912d05423064447c88f11b23042447cfbb2a1a29a45338a01146e1f4460888111975202e3ce8c308fa32fe49b4863a8d7b497407e802f206e22e4a7393f90fa21c2c98394272a52202c28c844718ee1af494b480ba06e1a5c351938f264614923e8c6bb18fe4a5c77986bd8b021ab204cc05d005e03f404c88b70c2a183c35086bd0e2a020c0e3844b29be08144288daa8e2b004c15c844b06261b3e2ad8f748d7b498c04cc0fd29e60262352c8c520fe2eaa04ccc1701fa017401780990fa215765458841057a1f84351858d10161c5204cc02f0dc603f42ae80988d371c2c9838e8c8d331c2c9728e8c8133026460b45bba97a112a04cc0fd00ba00bc3748e8d09ae13d404c857d90820af43f0802d0b1a010227ac6e9226a0044624409981323b1c01786e30b75026607e802f0dd201749fc887f01310b5e18383030f0d0abe184830d0f0d026601786e31d3219dcb638af680bb00bc07e808729ea17742f087850f52017445c8ec71fe101760438085116e4ef43508257125500be07e805d0b0e00bc45987450e8e1d0c04c87a5119e19ac33882af11ca33e416b86cf00fe01f499a42d7810220d427a959e855f1e9446885870e861d1c3a288b305ae1e942c38085010e020441a85ef2b3e3e0426883b907764e1a04cc05d0b0e03f401787430e8e1d1445a88b3055e355416b858701fa02143ea808102ea567c04c8e6f09521af471780492d22038cb3f42af81fa00bc3a1805d0b0e1d1c3a288b3055e0b5e3678a58855f01742c380fd005e1d0c3a387451166021404387d5010205d4acf86af090e13442ed85d7055e1ea474f42af8f16098e1dc88d0805f017407e8263005e1e9441a85ef19e2223c44382e328521ca439186ab0ce20b5c0c6402f81fa017413182af010a161c34c801b18ba183c6368d55005e200c02486a509523a8c34d857d1e4238bc1008225248d36465ff8b9b176633ec5b24a7195f62e5234dc3650d7250a434d846522a51a96538857d08ca1a92538d541285115f62be8a7098db03f402e8263010a021c34c8c5d1b2231b43d4860f055e161c6f391bd0d5605bc6fd84871d3f2ff461b88c30e4139feb528bf89bf7095c1b28017294a3ba42e893d09bcf03f402e826318ba161c1578c6d0f52183c2dd46a586ca110c22282b302de1a94538806c9b230d94a14869b0566550422484d105ca095ca784c6d98ba183c34c80fd00ba098c1578587199a092c12b85ba98bb474c34c4b479d463c8257dcbe926d22a6e5af926d16f51fe67af8be88fab1564917469981fa017413182af010e161c9de86990faa200c03d86cb29ce05d4acf86af0952176c89c47d5a77a03f467886a70d5e1ae40ba80810aaa14f4292469981fa098c9de805d055e161c34c880300f61b2c62e469980ba161c07e8263277a3a640438677199a33c435781751bf61a6434ecec704b51a661288afa8a2f198c71c42eb9bce2f7a157d1330b1620fcb1693bd28521a9a131c05d01fa098c3d282af05d6005c00d83651b6e004c0b98a490c1e234446786710faa39b42ad878918e60814224844b09d606e420687290d72468a175c0fd00ba098c15787a50d321b3c6248b4718da1ae417584650672145c00a84ad1b223a7a175c05d01fa098c3d282af0d321b3c6248c6d168e145caa5851b05d5145e3d2832d08c636a2175c51701fa098c3d2869900ba0abc3678dfb0b0e3a6433b87851d1a1e2441b817305d60d7c34e8ff085d70bac222469d95c62bda28bc0fd04c61e9434c805d055e1b3c5a38c4918da0b84762889108c71c6c46742eb890e12f412d8ae30a2d0abe3d2882b18b60abc8fe8c6d0c1e156a157c2b70ff21f6a131c0fd04c60abc00d82eb0c1e118c6aa855b1536004c7b78f3728661a7254dc3650036005c04184ad10a23cd234ec36503fe080434e878c88c70bac30782af003603f4231855b04c601742c387a915363dbc04188511bf216ea54dc2eb0c1e0abc00d80fd08c6156c02e858704c61ea41b2801703fe1e3487d8f2b0b751a7687d844288c70bac07e860f055e006c131869c85d7474c157c26301fa447402e858704c603f417588030f523a64367822b29ce37ec54d8c6d00d6523423193f902e655e41574dfba60e48ba54dc05d0b0e03f4131855d05d50abe36794e70f523a64115858710061abc354851b285237ec157940b088d15763d488b906be16ea242cc37090a2ec2175c26300ba161c07e869920ce3a64367930700822d1c28d86b92852552c357808309ae2a6c40182eb291a119495d822a85d701742c3880301fa1e1c1839429055e1a6474c86770aba110c175835f04562bee54f8af7986e2ec45ed84950a2d2a7e2058cc28abb020c2ae4a9b855e020c74c8303049e200c11582eb0abb3bcc45c4485890a2f6a131c0fd04c6005c00d94f30c1e156c2ae8013108251da2aec0fd00ba098c54d94f30c1e1ea42c38a9f057e0d9400d801702e61124949877d15ee083c2ae84692bb52a6e07e805d0b0e098c54f82bf06ca2a6c30784d702e6) (ReplayFast.packedGroup 6 0xae49c88442863734e418d4de391d6377617493849b9b1e746164db78e8a1d1c03e4dab90922412627c849049e1e1c627878a9abf1d143658014994b2bbc687884c98db1ea44674c5d8a363baa627c7450ab52d1e3a288b88dfb1bf437d95c695ef1ea44684a61898a4a7252ec361194d295e128834094a71de41e44a3f8e66370a514c3dd1691223e51487d69013124c87a90f8900758dc93347c98d4a22bc26d477f97a62d445e68b6d0d4a2e7a2bcc57918411c66a5b8bbe8e2b1bec07d46f98d4a15244558a2e8d7b101c25b92bf065e242428381971ef11ae625a83f116151a962a488c704760f6c0778f9f24b108ae3d2822a8d4721048c5469d8ab63a3234cc25107ea3bbc70e45d397fa0bbc5b145a997861e8c5b5455d99e2146c74644fd8f52137a03dd32300f510f69698af286532edc9af8bc10a6a4cda157cbb9176e4d7c5ce8ab3169d055e0ab8bca84fb21043f0403f808200fc03f8c490f161d0c428403d805a4f5401e422b90664a2a01ec02d007a1bec01780fd2b8e07a64248ddc80bb578c0f4403d805e03f4016805d007a571a02ec4c1249500f607e80fb005900be01680fd0dce44dc07d8587189d00b607e802f00ba1d143a38743005a05cc0e3855c805b03f401e87a5005a0dfc115802d007a465407e87a500ba1d0c3a38745116a00bc13e86f51d62004425d931284fb1c2c7ac8f550bba174c2f0817528021e2c2dd921104a20cf48ba8ec5111508ae01680fd007a1e9402e8745005e1b8c3728b0f14365af412f855b106e09643c5402d81fa00f43d2805d116600bc016822b19f223444678409065219cc37a864b1c0908ae016803d232a03f43d2805d0e861d1c3a288b5116600bc75881750882021c41b8f59286e09f4157878b12ca08aa157c6550c9202f41c488d484fb10f47a89570805b03f401e87a5005e1b8c4678671005a239467c82af04bd00b607e802f007a1e9469386e5101209f4008802d060236a213ec03d01fa01748ca8eb0807b09f401e80fd00ba00bc27e86f50652004425585a889fb03f413e803d00ba1d0c3a38745005e3d647aa8c171b32119c7928ea484fb00f407e805d0e8e22d4459802f0da21b8c372827d1aaa0124751811709ea05d47378011017a38bc27e44f58e8e1d146e6931b003a298452f8a3f0bfa2acc084cde3191500f607e805d005e04243bc803d065213d434c86f52aae493a34cc0fd00ba00f4194802f1eb2500402e80fd0e860ca43a3802f1eb2305c63b846f23f513d607e810900ba00f4a15832902ea1ea43a18747116a1cbc2209437089a1a6427a846d182d13d635284f517ba485c5cd469981fa017419487a90e861214236929708de1a7434c46a1936637b234ecc771ea1110626885ba807b03f402e81090ef21ea43c787430e8a22d401786d10dc61b94350844102ea004401e943688831d1c3a28a6114a6230c220403d82ea0044935869d097610f401690e300791a8601786e50dc603f408487a90f1e017445a86d11b9611040ba8011286e00bc3718dcb01fa01743a184850d3b1aec94b869999521f22220c7470e8a3734938801d14a6297419187e5121e3c22084c02f088204242ee870b0c92233a27ac8a30d4a2fbcaa88b9a821303f402e87430e8e1d1445a802f0212021c2f080810f1605d42dd826309a1110607e805d0e861d1c3a2802f0dc61b942ad81098212259487d878a82130424945878b00fe08ae184802c82134d24186810880bb03f402e822b088200bc37486f909e915f67168b588abb020c03e83670b7513d63d28cd728222342220c0fd005e08ac3d28099088236dc009444180ba03f411587a5005e026474684410e16155c26b86990d7a295a220c099055e004c27a42af906e0ccc6d48f1b0e32570a115c02f045603f40e3805d0232223a115c05d005e03f411582af0c2a185c30784411eaa44cc38544418d42183c30b8615116e03f4372827d0e2a35549d5803b1d464cd47178461086f3c6422442af80ba08ac583802f01fa1574157913300250abe07e802f00ba08ac58382af086e15748f68b070aba1ea434e94f4886f0264746870b0aae1924a1e42af81fa3a6458386e30dca0abc3d4855d0092405c9059335261e3a8a157c6e509ae3a3480586e50afa13d2115c05d005e03f4115811923ae12a4255869727f24d248be85dd22c20262115c02f01fa08ac45b86150c2e183c35094e726aa1c52115c0fd29e6305c07e82af0f523a64115880300ba00bc37186e527f212aca46843729ce156ca94802c886f50a402e80fd005e1b949fc86e31d320abc401807b0f52012400c84370efe146c220835f168d1a6e82a91308883017407e802f0dca4fe425586e31d320abc3d480492ae62d1a21bc4ab2a52149435185812a5d0abe01780fd01324fe426b82af086e22dca6c443781fa53cc07e802f0132135c9fc82af005a0b5c746805d00821a6c28d84370a0a1c5c467443780ba119435c86ad086e22e202ec02f01fa01743d29195013211046db888f002524ae5ed84951761110607e802f00ba11048ca888f8dd2305a220c7a50132135c2208c4900221af6157802c88831e9404c8019002a1a6c41b82d71d1502662ee85e10f09017601780fd00ba40dc04c801b06ca329c76d86a10e2a020c0e394df10a2156c79a409981fa026481b844101fa)) (q (ReplayFast.packedGroup 6 0x37868118de09bcb3794a3388f8a2a72e3c5e89153174d4cf6a718bd7172a37b45d65153892a37b285ec8d911b63012821c36522a53f3e45e83788007000c61a4b3b8fde2cea001c0031831338631480cd2b9e2d92001c0030dce2fbc1b58a2119c24cf45ee8c2302921e945c08fcf043a1e848219130800730c460c8c3714422fbc6458c2b26961b9c45e89a713ea17245ee90bd00063e743388bb3119e48247308bff043a38e45c086b10f52239c61187e3240d4d2e5f7866916ca30649fb8661134e48247fd90bd17b9482645e8f9d1ff63a545d98bdd24122e0285ecbef186a2884226844f186e2f2485e8c31191630ac60c9329267f23ac3fe8a4ea17b3064670cce10dce2fbc45e84d5134e28840018ae317020f7410e87a1217a3322001c9a713ea2d949b180cd0cd2000a99ecbef117a27d451087650e621e4c07e8cc9181a08742ff8b8115c62d9499dc0cd0cd218a2670c44f186e465c5e4486b820e4db2166c5430a8e3112133ccc510d633841668267044139de6098c0f180241dc73b8c18a66f19a45ac532991d2239c2378a4ea64302fc579531b8e864c4e3d48698a61f22ec748530b8a6a22ec6b98d1520724bf6b398628a5e338f47398de4887f2fbca2c843ea5bb33c42c852d7838a1c12969c29d05360cd411652cb916a22dc292470b81b22822382c705014e1c2a95fc5b90d914ac637f86568b5f16bc29285a70b9e164a953c5ff0bfa2fc2949c473264201b2940d05517de1b9c9f68912a4e317542f0872a8ac71e7c19191cd131626244c68d731ac229143ae8a2f0ac621ca931c33d06020c142214cad87ae08ec6568924a4a317fc606524791d2239c91ec6c3001548d65f786610cd230d46a58b64a467087476b900f018e033c89342cf8cb2041416746098f2e18221bac3750c51424e45b86ed241925ae118878a8e2b061443885bf21251b9e29a8bee8be71ccc3f2934b1c55029e05386e712d603f401e937d222e1c5448296030be548965cf8b6d16a20f6c8e945f392d600f405386e701fa4df488b8eaf17624e7c5fe88cb17da30bc61493ad1dba5464b1285f2a3a72e7c5a8834d23a547fe5108c8a92d7029c8ff896b10864e0a4b5c0a70dce47fc4828909108a38c44b58c32a4430f645b0521185c60ba4282496b814e1aec9c1896b26e9480e00a93c0a3ff47fc901956f1859480e8ff885718661c5405386e7242259028ffd1ff1c62480c6195213969e38a45c24a51802a00440098a50a423029c37389090d764e0c2ed935b086631fa901c0a70dce242435d81bf26ea32a4ac15093864608dc84984e69afb27946be83a8a3ff029c3739383062624228fed419133d3d467a88bf8a3f7252c805ca1d20e5029e0538c169bbb5084a584ced8a36156a0bbc0111492484c00881770b21029e60a80fd014e2414484883d201633b48058c1501fa029c482883d12123abc6ee86b1182a03f40538905107a242480584c717c600f45de8ba7069a3eec5f98ba7182240dc2fe88cb11c21ccc45d8412a017305407e80a701f6402cae34ddd91ce23ac6ee9374a3a72f345ea91959196465488f51a397e62e9c6088bd116b2232c1a688e105de22ec8cac73321e1219e5ef8bb717423c04a9888cb10cd462e4b8863ea2fb26f49f151418f062a1a211c347089e108a812d025181d33b630781c3037e175c676513b974e3e7c1d542cf80220b3a896c817225944e6102825aa26f08ec13c5133898e4c2c00891b49d871d1c57947e981f61fa44844d4597d2242464e87e9898e3b0a16cc2d905850c8619087e910d521a68628d4510d621a48a0831ca25b08fc62c4b1386ae040c589511d807200d489d8ae485e724fc48880f305e53cd69708011002a004c93390830bfa3cd4528509b99162f0284acc8b17a941fe25f8908a0cf1d1c1258ccca0af14d45f550378a6a2f8a805c0a7182a36ac07e4f9f977a2e9c2448bd0989f20ec48246fd929617ca228d59b063a319422884e28df7114463246f791c21ccc77040a78dfa029c60a80fd0dee445207bc03501ed1a8e3a187a90d451bde07e8743108a1bec37b830f0616478c91287e08a330a8421640a7989e029c8c480fc814f313c37b8f9f014e30cc25b84670a3223aa7cfd189189f1bec627883b182a03f498687a5060a0b127a7d0571715313e37d86f7182a03f46278f4e9eab2d244f48b68989f313c6ca4f4f9e9e304a7a8c8cb17593d3e6088c1501fa1bdc37d803d17c63d547a78bbd1ea22fca7bcc34d119640ea7a8c8bb174e1ccc470834d1ea13dbe5c18ca516d13d56a958c4f14c23d545c58bcd177240c482b4f558e663d527afc8cb21853d5690e8bbd11c23d462fe87e50a6a40ec4658ba69e9f0fac1ab92ca989f1ea46274f3786860d141e68ba89e6b1cccae8469798222e3c4268b74863723ac18d88e68a3331dc34b851898972f7c5f48c4b17c91abe6078be32a162fca2ebc5d70d5d3cae5888b2b16193c8676292809e3b33dc61045d78bae146c5244ea5ac623a920bbc0690b0201f40bb4ee9ab32002c9404eb18e8a1d1c03f4ea5837e243274fd537177131bea9b8bf296270fa41e346098a9203bc5178d97162622ac4578609102a1dbc88f849318dd3a2e02382989cdf01240a74e0597a62e449f18bbe91170cdc14f82e7111537ee60d8bf72b762de26f3c3650026) (q (ReplayFast.packedGroup 6 0x4452f926d089e4604837867119ae4782012c0250df247c6a1392e08df3009490d8cf9210650248c3822b23c2232480b80150026004401d8d351e5e1be48f89180a437405c00a8013002200ec69a8f2f2812461c012822b23c208ec0538fbd19ea1e3c398943b25c2152430290f901de486c8c0543b804a509e02891ec804b405c00a8013002200ec69a80251eff420c79aca0923d934d63d58d34804b00940098015002250241b5803b24364cd2012c013002a004452f8025005a3ef42ff8f2f06d600ec905926d23021024337936c8df308ec1e9834501de1be47248d04804b004c00a801114be22fc5079409230e3cbc1e9834506d64bd44628041004a1e9462d88d1043a10248c08f7f12523cd44d14025802600540088a5f117e50248c392f5093e3cbc1e98345118a4784012823b1f7a0ea42ff89b128231cc40fa5409a4160054009901700223374841940907e2048c8da83cb141e0d0c25a88bd06fe239497a878f0f4a3cbc46e91e1043a1cc44608a5f1992009450e8fbd0bfe252aa04c013002a004452f941124060fd4905901719ba420ca049181019a477c1ef942725c23dfc07e8013002a004452f8fbd0bfe3cbc905901719ba420c67a900e9eff004c00a80110082482c80b87a51efe50a633595c6a84f004c00a801114be504490183f52812482c80b8cdd0c5e4cd2a08d20b202e337484188bf23be50248c083df002a004c00880a70456583c00f8fbd23c2283c2ff88e3089e29643e0805113464b844638dd512961ac439c8b1b14a150261fb8cc32b8d486e75195c6a40700540098011236a0d7c90d519991be430a67ac013002a004452f8cf50cc64b8257fc6d515fd33d6ae380110026198400a9535233238c47b5940911a633d445b86692302102491384030816477c8c390831e5e243c52c83452406465c66b8a0f23c2502e227906ea81300543308011002638c47b588b70bf654d436894092406571c8cc8d0d19ae1eac8f086691e5e23048c088bb0e6214d491391871f32234c00a8013002228140188403025e420aa04d5c7281238c4a0591df081219a48c0540b802a198400880131c623dac3078fbd2a6a466446d9409116e17ec3688a05139200c43349181244e100c205918721063cbc45f8c5ea81319844698e3099eb198467a8e309eff3dfc3c4540580ce0adc8f45009a32e283a651c4011bfd29ce0798ca3102f1dc43b78817201129965398a65052942be29a90af1815500632a81c51d19317e1ee8323043a231424a8d79068a386453492ad046628844d3896d08b2116c866837b0e6a317a9ffcc4719a24fb669c92bea763032c313498386ae0ff45a1898304ae4ec282acdff23960fac82a405d88060d5c7358fef0372017297dc7a906ae4b7c97d8698a4df49bc3c4503582ae40d468053d597662ffc5f78b6517ba2f2433289e8a7a31c8c39593c18332079240fc575103e1f129dec2a508491bee22986faa76707fc9d8528b97a22e9c5ac82ef177936de3a38db71d62020494553b195e602ac21e4f0f86ae0fac7ac8a1f168631ec12b967d00323c3a624c8b30c2a185c624824b1f89472e35892a523954eb635892a5182d46fe8d18bbca0ab41548e58cd70cc210dcb4b87a5239e06b460c8b7516b22e9c5f1902918022ef481b88c5117617fc02187a1069a4e4c20989f70e66278c60891bf0ad54eae0518954a7272f8c81b93370c4510de1ac919308da23a40299421032610da8e5c1ad182d42ae5f985fd17c541563d28d59035a1e9473241adad0206b27c0cb71174640c445d87a128113c6e82a85d3814e3aa20d6c7a51a1a50943d288cf2d7a34ac0d6801b0e8a34a429f8d410cc23434220cb6316fe2ec45f68bfd0a6a010c51787a1215615aa1c1c733175506b63d28d2b1a1a33e422081ad07061d1c8e543838f4a5af46958cf91a1a233c22081ad1e3620cc40688d107160e0c1c38f1918b619846a082291a5201acb3d82e70e5e22ccb2388912d02349c38d8edd26ae1a9c7c092252762174c5e352258892110c0df8f0c9f03121c22190529e371e143c5874704b62cfc18182e7111111062ad92cd010e3e020d6c7a5119e198469596bd1a1a350467c8c5b035a34a445988b52d023b74912803d1d524eb46e593571e36203441a8837272616ec2208487038601f405e80bf2762302c82489f11a164eac61b53b19b962e845ef8bef1e022f841428cff27554e4ead4818d072a4e4c762900d03821c3278dc78b04b60c0c18783091e36543a9d6c7a510663c1c12d878aa44b1e94b5e968119f248944198905120e1e2c379830f099148963d296bd1a5606b4694872f18b634346a08cf91dba2f1c5f685d397622ff42fe85d29d533aa49538bde8ba7414c9db8dcb244a0d3445889b90ba506b63d287470f0a1e2411881aca0a7414ca439466a7574eac4804d6f9ade2fc29d5c6d517f94e1e5f08b73270e30129cfc53512254e4e1ca940708d217c4a11538f81be067447741ad90661e9446883cf1a565af46868d412d0206b29c3c7330a6a1e8448941ad9b9630dc76e8b6316fe2ec45f681ad17fa1e84077853520ba0eba9c1cba5092a2f3a7c0c8351f013aa69538ea8a6eb521c7b0535b85ae36a29aac6ef0cd619629a5c3eb1bfd43863d58d109bc30d142278de08d4335e424a86a114d1408e49a90e10eb1) (ReplayFast.packedGroup 6 0x7467a8041140a00c49059017210634bc8c388cb01de1cf479787a302ee47848f18a510e661f946458acf0a6a158c4898a1d069a0d4410880bf0196358450794071b2e4b1239ec22b25c2482c697918701de232c0098011002a009400e8cf51a5634fc3c791e10e62152445d8535145e42c44ff8a031ae63204903885b131d07ce1418015002600440f98a170e7a34b4841473d802a004c008803b24160dac39e918108164db239ed1df04564b840538fbd0c0a33d446988cf07ea1e3c3d49187268a478407787310a9218fc5018a07190226e44c78e5d1bd907ce11592e1014e3ef430295c70506477c0098011002a009400e8cf5140a2724018920b202e408c8f088c70f3207cc52d8ed519ba283c84188e3068e0f747ce91810a92010c39e87690ee23b84710961a8ee322fc52f448d91c6057c0e6848d0dae03b48be89448ed30f7422787990646225c39d87690ee203047fa815f039a123436b80ed1b7a24f2060c3470c0a058407480c11a3e24ec4d547718a921b4c2f38e9a8e7b1e644638605016a26244c88ccb1ac23f5c3b78cef01d203b439d881684270d1c95141f38026004400a8025003a408c8f0879904564b84463828323be0c8c0538fbd0c0a33d450289c9047607cc07780f301ea46046a59083101245fc2438491120e242440686d10ee243d439e821319591dc64638ed30ee1202611592e101ea004c0088015004a00743cc88c7014e3ef467a8a05139200c44da89b7190225c4677854924b21cec53941f3a046478411d828323be0f5c0098011002a009400e879904564b844638323014e3ef430295c719ea28144e481f312e218fc31e86d10dae20244da89b3148e273c4848905090e20342738871039643aa404c8c7075a0ebc1a8834f28c107ce11d83d7118e26444db8273075a0ebc0f988ad06a2124440450238506477c0098011002a009400e822b25c2029c7de86052b8e33d4020901723c6294470388cb07ae402637c90831962460407780431fae28946458a5e9faf25844b881330c7a072c36892789ed703bc17789e9136e1b444b092ef24f1381e00a80130022010480b91e314a2009400e920b14b63b5466e8a0f194a420a141c22b05060e7c469840708124cd26a4c8c3050a1b547eb48038c0a200a141d5c704564b8400980150022482c3388a5f23020a0c3c788cd1a924bd44618c970f523cbc99a8535117634bc21e918706b203bc1ed8a0f20ba3f2a6a4c283119a08ac9708013002a0044ae38a5f0bfa19c48c08025003a482c80b84db230e232c69491e10a9228bc5018c8123ca29442e491ec9a53029c7de878f002600540088a5f0456009400e8041202e478c3d48a51266a1f9421e8343159d0a0e00980150022571c52f86712416405c6948693050534a601280150026004497a803f192f08ac9708013002a004452f85fd004a007467a91e101fa3ef4401c8db0daa3a4a141c22b25c2461c46580150026004401d901719f2420c00f87c90506101c96947c9814e3ef40098011002a009400e8041202e478c3c48a510e5e1f9446f879d20791be61a2822b25c2232c00a801300220104012801d202e029c8f18fbd14a218148cc422ba85208aa349c3f109b712d41e5422b8026005400880412416197411586ed2b8d08ae00a801100263dac3078fbd0082482c32e85fb004a007497a870911b608ac8ef83b31a0e234c8419187080e0d144628f2f14b217248618a508457005400880131ed6183c7de92f511b6009400e8a550082482c32e86d1116e17ec52f8cf5202e243c1158a5b19ba51ec1e492272106121c1e783f5230222fc47e8f2f019a29a4537832313ea249c2718627089a325c52c422b8026004400a8025003a4bd47b58a550082482c32e86d10bf6297c67a8e0714d227d4467822b0d621a4a115d2f50022004c00a8025003a2954020920b0cba1b447038a6f124e29a44d389f514421254487878f002a00440098f6b0c1e3ef42fd8a5f004a007467a8a05139200c429a88bb1916188c3148a510d6a1acc52c925b11a6239c84183cf0fc60d1453f80c7204505de3e488ab09b500961158015002600440bb87a523c21cc43d58f2f14be14d401291df2812461c502803114b20144970854929de283c0978437210508ae00980150022297c0bb87a501fa3ef42ff91e10e6250248c388c90f563cbc45d802523be4bd446d8a5904561ac48c9955b141d08ae46d85ff119222ec67a801500260044a8a95c7069a40220bbc013002a004452f88bb0a6a50248c386f902ee3ef411591e110064bd41309083068a47c452f862f2476238c5078a59232e316eae78e6490071be440182612105200e37c81771f7a236c00a80130022297c29a88bb04564784a049187068a48ec9708d0d2b8d08ae2ff9409230e33d400980150022010480b822b0f124bd4130872f118a236c84188d1068a102c4a5918113e242ea0bbc013002a004452f802523be50248c38041202e029c07e802d25ea1e2c62d8789141e200c9db88c504c22034459834d210623440bb844f08161b448c089011a921f0237cc0150026004452f802523be50248c380411e5e0f5c37c8a0b014e03f401690551a52283c841921d0e5e599237cd5c7002600540088a5f0bfe3cbc52c9197141e1be4b4090828df350248c3834d004a477c1eb80150026))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2daa144c7f516361b0c36286bb11d2293c17082db0a4620bc41880151056203439e86b12d020f3c02085c908c65aec3c788cd0f560a243ef952b0b1e006400d85211d4e22e41fb83b722624d547c389e51162252c51589ad13e21c6474f960d2cb25472144c7f516361b0c36286bb11d2293c17082db0a4620bc41588310e7a118cb5d87ab0f1e0054406844d0d625a0402085c911661d2c3a4952b1ee60a2405f80e328ca0de47ce89a9134626ac8298c8118aa252c69890b519225832144c7490e960a242e490970e5607640c681b72829118e43d84628a471f74631888d0a4617bc2c7473d9636293c3fa88e905b61aec416912111ce1f6c3ee86c30e92163a38acfa117d11c1e9ee89070bc2242237cc08709a1182645d8c7c8b0f0fac1c8456387223c6453e44f58c22196215cc7930ed9080615c803d04010ae623688e911d616e41ac8017057231ac03690df015a4a0a15cc067033a2ada100c46d11d223ac2dc835918ae0b740368ddd033a080455b4289810201fc03e801082af0d642368156850723fc44e88fc82af4a6c8d8412b87fa2d445e5866908022db402183eb173e0f3c0ab8bcd13fe280c50380ef1ae625044f18963026202fc1418ce3042204ac21b8bd682571e8c13d8535025640e2141c157140e26e44ff8d7316a22e7c5e680ef11962f2c2fe8bb5069a3f2c88f83ad27aa121c11d890717a620cc41e909517ad08ae5aa8b5716a62d345a785351176238c7bc41f399162eaa01fd1cf00ba471c1448048804b00541b280251bcd00c637691fc805f11f44744025814e0ae4260847102f2112a00fc8df21ad007662888ec802b38c4008ccf5002a004c0088025003a08ac970802f0062478400f92f5121e204cae391df14b2172452887390f2e263c5188971162e03f4505401f8026004400a803f0076420c00f8a5b2b8e233c33888d107ea1cf200fc0150026004400f822b25c2029c7de8605006247844638731117a07cc50b828313ca26c44ff8a2b007e08ac970803123c2231c0098011002a009400e8cf5140a272446883cf080e102c8ef860923010a0e0538fbd0026004400a88e311be283c52c8a512b8e0106020932883e700540098011117a009400e803123c21e4400f822b25c2231c017823b07a6087452c81f31ae60e746bd8e5f06ed07ce4c58a2b04e6218462c403fa3da00c48f0822b25c215243c780a71f7a18140098011002a009400e8cf5007e2944427880f0e7224143688eac807f00fc2e495c6807f005400980110076420c00f80a71f7a00c48f091df2b8e296401f8f9d23020f7c3b4403f802600540088025003a296401895c70f1e00ec841801f04564b840538fbd0c0a478401f932914be22fc0208a51101e1ce446f961a808331e499f403fa3be461c0098015002200c4ae3822b25c2029c7de860523c2231c67a8a0f0992242436889e9230219c474a8f2f135e26dc40489710c7900ee05380310026004400a802524160dac697803b2b8e296492392691e4a213c48384c913e6293462b88ea8077004c00880151e6900c600a8013002200c497a803b007e477c02087a91e5e1be47bf4041807e477c01d803125ea004c00a801119f2420c37c8d55142d00fe11592e10076232c1cc8015002600440208025003a405c01892f523c629443f28733014e3ef43028cf509aa571c52c803f119e1a7433888b509ea297c36885350f3a1f244848913003e132405f908308da4a0c55b403f807e0f3c01892f5002600540088025003a571c11592e10076232c0538fbd0c0a010480b91e314a233d43d488cd20123cba01fd5c704564b8401d88cb00624bd46618d2911a100ee01892f5004a005400980110076482c80b8a5b0d26477c7038a170f520fd4383403180260054008802f004a0074478890f007e571c8ef8a590f5217249fc88b50062296c1f891b4806300540098011141208ac01d83991d464cd2017c22b25c2004c0088015004a007490595c70506477c0f992f5118600bc8418d2f230e125452c80311a7e3cbc5938a511506491a018c1f3192e4bd2017c22b25c207cc97a88c30506477cae3801300220054012801d2416405c2b18f2f005e296c9018a5507ee46040188a63141e467c1e68487005623fc50586d10b0e2962018ca5b07ba00741918a6914de27d44938fd1141e467c1e6848709c6296422688eb0d621d4c52f402f8506477c2b18f2f07ba004c0088015004a0074191822b25c207cc97a88c32b8e33d45028031092a0d1452a8771230219c4467878f005e3ef430288db0daa00ac57f8d4914d229ac53780f51402291c49387150c7500be0088013002a0094ae3856303e64bd411592e11186297c01788bf1d9e283a2b1c563230e0dac0f992f52b8e004c0088015004a007401d920b14aa1dc48c0840b0ce24db23b8c1f325ea0a0c8ef849504564b844618cf5002a004c00880ef19f626dc4d98a5912e229a41428ebb189a282c528925d141d158e0f9828307ea480a0f9c28323be571c11592e1002a004c00880a71f7a07cc3388a5f2302158c1b5801f07be296439e876923c21ea457b87c907ea232c8c34769802600540088a5f019a08ac9708605004a007467a87970a6a1cc48768e5f12251cf611593348ac7571c0f986712302004c00a801114be08ac97080a71f7a181414191df004a) (ReplayFast.packedGroup 6 0x3b147ecc6c31c0d3f5e464912c963f0d9c58f4fd39fb203e27d0c449088606fc2684e9d902644f273bc5ab24a9316e5498b908d8f00f435886c704023e8474e8e771fa61eac62d4fd397c61eac467866111a20f3c028912b23662bb45528b2d18022f4483b8b8f174e2d6460c85ff117e0d1446284951fae27c46858c5513ae252c4809153225e271c34481f905fe420273bc03d0d8e42ec8958be31fa63fac74e8fa104021ac46008bd1171e2e9c5ac85ff07ea3f5c57b88d313e227dc4fd8c0f04d6342c64a89ad0fc641cc4749017089a12fc3e0942b114639da85dcfeb17c63a743588ba717e60fd457b8a7b181d3fae7f58be3007a1b1c10086b11fa6300483b8b8f181e17fc45f8345119254527f5c7a915ee233c2058feb0ce542c61b290979d1e329a841cd3911d132265c78bf316b21d4c6448ab29fd700f436387a9119e19845f18e9d1f420804358906f285630644628feb20f312545e84feba042300446d88fb14d227d47f5506f8746409c26184c10029409e1d18909253a1c0400a5023908a281280bc35f1c6e0f1c425864700fa1d247634e9d97c61b4401e86c704021ac474e890520fe242418984c3002a211c4218fd3202e40862ff8c00a02f3fac6988b8f117e300483b8ba7181e30441a288c920f140265ab8b4d16b62d741a288c922893fae7eb8b8e9d3b3a7460c4f89853221e43c345f9916622d405e85f89d3b00f43638fd31f4208043588c010bfe1b6c36c88db15da2a945968bd1171e22fc74e8ba7118a12541e883451fae27c44fd8c5512963ef44d68ded22fe1cbc60982312b9e1eac5ac804712f638a40738211089a3e2414c88e9181e21e40ad4fd7917e40dc3114fd38cc23a5499b4fbd921e0d1424a88c51a1631544a588f922fe1cbc40688130462056c6074e9d807a3e0c7d086b123660d7c1fa904d2856304c57b88d12726303c3c789f11182204c6858ccb11f23a7462c4fa1807a300401e86c704023cf46aa8f130b72119c95d8487095e12a49d184070d920664284833b181e1f8c2ff8c19182641dc5c78ba710260d1445f8fbd1f4224027dec5ff0d623e0c7fd933704d53e868528a689527542c5c5446588ca2a4a7bfc46723ae3c4c2da87fb2575390607e8be51806390435891d7184125ee1a2897a83f719940fd90209ef34d5ca7f4f3b96de2f9439887950eb53cd6af181e69e5f0afcaea4f05897212dc00a4ef589de4b8a18ac01504aa0aec42083149dab1d142ab86570dd6196ca0086569da72d944088b5c9d4f293c391925b11ce16cc4034e9f802a096ca7a4e9b85ce08a2712c8b722d51c2e5b0866917d50cbe2568442851b210400a41438f0a0a043c640db895a0052040c3f908ee036c0a180810ff631443fe81dd01ba4adc1cb962906b20d7403e85090a060cbc147828d204e38920a1c47707f20cec02983a70332578209bd3070f1a38c44b2408187f2036c3858477028602041ab825125be4b9c9989489026e3bbc72fc28f0a11050e23b80a7188e16e469c806d0d920cd4ad6408181b611dc1fc8d3901020d6462385b9252601b419a85090a02050c0eb941312ca5512040c3f908ee02041c7470b916a1d143a3870b1b1902061738081100d036e23b83f901b601fc1fc8e5f24ea311c5278c149cbf4b6462340db86ba36341c780db05ce02040364a8181562a0272ec6170c2a01f2718c1c71de938963a180150aba442a703cd392d26201a6f3c8b506b60d74a7342978f4e0cec14b407f8f5233e203ec07d00fd02062dc8c4680ff020403f80149b7b169c3ec4d2d97de2e045b28b9b22620f84af64d29819a19a410e83d3068a24a46878aaa99eb10246a74cad87a6269264bc8bb2a2932463388cd6906f20dc41a8014991b3f0c32f4c7d8daa302a635c2ff1046250a37acc8d0b161bd430786a7032620fc3a18f3b15be55646289682947b1d0c51e4c5791ba238c5ff80a717e12a0e399873116ba4df45ad4a7d91e23c147c18bf317c62d645e89125174d29ce53489a70a4d297e5df8bd317520bbc5ad4a5b96aa2dc49368bde8c77230cb36863a94b31e7c5ba413f827e011a52ac79f16fd29465dc834d174529361f48fee942f1bb44854a0fa7821c8a505c02b19fe0a12504c8dd11c62f740538bce940b1c0437f801493e700d401b8d0515a927263d287a91d9d09c620282708857265c48a816108552646302961a92c7561473e8945802a1bc48f9493d895e16d249dc7af19f124be2ff86d51fa523feb0b927891fb1f8c923486181fa2e948cb8b9d11c62ea42ff9345119e234c3d58b692d022e0c93682131fd5205e36a955490132de41fa8baa8ee31724291844d00823c143e489ab1a6226a464a80cd117a14d480086690ee21ac4314878f0f3a2c6c68693688f931f047148b9e8ee314d480086690d6218a447388ab125d1da626380148a4723ac3628c6a88c70daca95844f06ee5964a88428996361fd436186c5149e1aec47482e105b6148c418882f002a1da414484632d021cf45cd8041170a17245c38b1b0d762e345c487f50d861b144748a4f05c20b6c291882b172220bc41886b12d7623343d587711e9e1b5453d4771802a1724920872b03b206340db80e3282a13d471247698d7617ec754866b0dde4d5423181b70e550a26b408041051248741a383f707ea0ede5db8b4f24da)) (q (ReplayFast.packedGroup 6 0x37414047e9949e239a3f3c0d905030fa41c8407f9dba2fac140807f17d21f9c0d6952a8fcf54ac5f5828100fe2fa466b87a504c2356482a82eb80a219ca03fc28117d6260c5f78be317da1804175807e8c0329843f482f38de245aa03fc85700fe2f8c5f58bb718c219c45a986610502260c5f78bcb11fe2f7c0538be1228a2f9c54c8b2115c2226c44c88951742219ca9894730c0227a42a089b1136e1b444de8a3712c225c4482880d0fce0bcc5c4844f27c6109415382a31f1d0bce5f5914517ce260c5f780a717c201fc5e58bed18c2198442b8be30ce22d4c14088ff17be22644f486d1120a20343f386d71e022a645908ae1112e224c44a8d3f248e2dbc3f180430f8e04cc15382a50546073c179893498c32fac140885700fe260c5f78be317962fb447f8bdf1132233c46987a9079e54ac5b78cb118c235345a9966d108e2e840218f6a91ff267c33586ed006241bc1d1918b11fd31865f5898317de241c48281c70da208045db807f17962264658910f0dda2d4c00a8bdf098a59b44f48ba0930701fc5e5828117d645145f38811121e260c5358a4718c21ea47888df716dd31865f58c611a1a2f8a630d52b17be260c53489b300fe2f2c5f5889b1ab25af45a9805f1741260e03f8bcb121e2fac8a28be71022224c5318bb71dba0bae100952a80ff31845ef8beb228a2f9c42b82eb17de20441408a9916422b8444c8893112a3b74a95820108ee01fc67c839f176e2dbc3c7866117c631fc3388be116a61b540218983120229a453389e1140228dc705916f0c7a0e8465d80e9054e0a946224983890e260ca2c4c6197d654ac1d98be285d72fac8a280a71dba54ac9ff8cb107fa11dc6238fd919a10a065f5828105d524ee3d788d085030a046a2893b2a550bae5f58d4517d20a045b78be5228a2f9c44d88931796467c5d0953b18c20f5c51989b921720ea45f7848717c6267c1758cb12a55467e8cf8beaa3bf24244839631236b1784382519f9a8a0a04a9591998f5e5af28c5c99f0cd61bb426388d3120a0eec8a9ccb50cb942e65b78ba12a7642e26a2cbed2a565a045f14a81940a242238ac8572242181c00a86f31a890a06a9582610e2a54ac76e9145080234ac4698be3050219ac5ef47159dba54acb5e8d4d0e2a2fbc01d8be28e2b54ac76e91b31a9a5af45f28be90f221c544878bcb17c6522c3358a808e2b45145f2871501fa2f848a98bdf230f19ac5f1518190062f7a8a2d14517d945f62818509060a0cfa8a2d1452a56002c2918be2a2f71ea41e0516b8de600528a9c8971126263c6b2913ca28b2fb4a9587fb248e2f8a4e0c979138144b61b3807c92cf156c9668966a217462c4b7488b84a21e9c70e92b303863bbc97492d50e8e1e2c08680ff259a011c445822d053543d600d87471f8903560998135013a0352418c82f1062005285dcc351f3a3062840c7310e6e090a37cc0850df140d69d18c2317662e043dfc3d30f7d14b648a852d18c91efe1a28d7b0f7e323a7b0c35908913d361a690f11ec1134641f8f4c856340d41ac82b109a21d0c45c8c3d1e5e0afcad4839107d64202158c359010e0af4221831321760e548758e13117208a474d874900d60ac401e858ea1d722cc308860f21af1f6c3f085ad0b1d42ee1ac95a9286d13461ac84d10ac60e3a268d03506b20fac8408f19057e0e5461e88b90e9201f4056844509a200547b98e3089a302148fa84d0a103110c2248fa1037e47d400a503586b238bc23083fd0ac53c3e7fd8b5911ca2dd45c78f09807a2f8c60085ff24d918e631c8d78987b184c308807c9333071c00a4619897618622e1c3eb22f60804a5a8f0f2c890b260428087099d07de61e92b2814b1cc42978537004e35742ff88db118239e44098a7712da563c47b81f714ce29ac4ec8a37148e257c34490c5014a170c48c899913d615ec3f28f091976371c164424183ee1e4439888bb0d661ad41338939221a13743af822106de0902133c7912cf21fc413342fb86960d545c78201177909060fb8221068a0db417d8240a02f2f8c748cbbd181e2e9c734c8bb069a5452055c7a90f56100405582811567496c91e8522850319c41408a4f0d8a11f4b49802e85033bc431780fd1d5219c43c782010cc20a044738c4711d61f8c69c800b045607ac2d987290da24f9c45d85350eb228746b08ab328f90a067788e6905022ecc5d28ba9288a24ba734c62f17de405c9f34281a76e3bc431793451d5222ec748847705022a845948c071806523cb294281a0a64edc778862f268a3aa41409445202e40d449792572bf22d6a140d3b71792308c618834d291e2642055c671080219841ab803b1cd2471414080aa9cd31ea4317803b1b420d5c07e8ea90f561e3c10084010cc231ec1e4848705024d4c1c9800b017e1b0c92d8ef1276e3404a229017120229a44fa8d5d2c1a22ec8244d01986230ac3f29280815718bc54083570f5203f475487ab0f1e080420093e916863374113848701ca070c52784cf0226496c04380ab276e1c341c88ef50e5217946808e69202f1b54a228aa116522f846039653180539a63178da118461b9ca6a4d018c5e36849f5863d288a3402540c357080211dc998838f051e0a042808a8119b900ee3d584011fd61bc43798e6900753fae92386711b1e241448495dd1086175469c81eb0e52) (ReplayFast.packedGroup 6 0xfc427884091b9616d48c28bf312d6082460c496b87e22e9a104d21d00fe082456189ff140e34544f289b920d21d4ca2c8d7c84132d3c5ae849f0e661bdc7a6853f12d5042e27b8141110621e402981990326200463b87f51b5e1ffc3f188d1119e0bac3378c4f07e2239419984f10b6a2e9c6ac8f41158a042c929878b0f0a082412d4f41a43a364c9204ac7971251647c0410b958e165479380150392193408592d50f09313e467866105d6234427b880118ee1fd46d78c19189e233c33782eb11a23c242064c4fa17a1ac436383f5243a3c3a0a0c4f7100231dc3fa8daf0d622344467866105d6050436383f5243a46146278c191e1f01fc5d388c5180230445f190370e6617fc2094a7d9d523e0c2e28a7d27a9313e27b87f5100231dc6d781410d8e461417588d107ea487447295cf00fe23c40288f411e36082c16188331de24d14162c8b1135a149a161c907038e2412105c0150e0a313a0a0cf0f1e8201440a082eb119e198446884f710021fd46d78ec50d62014c3f1867308120fdc162883b002a082c5d48ba1243e2e8a105c051268a1ac4b568d9318ee0d14161820b1f032f943df8b6e84174d144788f1b1de201fc358820b1212130c8c28f8a84171b440e3820b1f013d067a08c9c9f034d146c98ef100fe46144f288b1065227fc4d68f812a161c62161c07f18ee121c9868907101a51b4244820b230a0ca2105c19322be111410582c29e1f13dc3fa814105d6233c330880100a6066463b8daf1d8a1ac43f18f0927463c3c3378ea91d165ab45f190bd174e0d14928cef1248701fc7c54f0f91a2103428292432826233c7878672a4875b241624f0989ee1fd417588011b5e1f8c1bf8fa91e1149066088c01159e2f8a784c4ad171e2dd47848b58a2eb44c485e8ef11cdd3f165df826b176d3cfe1a38d03976e49b45a7420d97920d1c5cd414189ee1fd44008ec500a6064c4688141041a0dfc1758d029c8f230c5f94d0390021fd46d787e3095908361af8445097a11248ba83b9106e08343c344ad98222e3c5ba8bd1147e2ef20a0c2eb11a2233c27b80530332064c4008c770fea36bc76286b10fc6050420685050ce601446818837095a48748c28ba71ab230446008b7517c61ccc3d0903c9ab3228446291309a070b1404385591b0a1e2c3a3825a86cf1cccb214141919e1984468807f0cde05047548e47116a22dc1a18d5929e60d9c4e0807d0a7e1554162880d106620dc7c18dcb0e0607242438e8b1a0642f49154d03914a340c8184e8b97022fbc61587a11e7d391e723801b0e8a22e428e89c09c8f259c74588b30e8e391c03e4e8b91723a3c4e04d59916a43cc4b38fc50f0a0c447f842eb919e234427b880118ee1fd46d7805307d608041308d5905d63a2a8c2d2ab1782238c6024e8b8cc21ac482a90211d160d0ca1082111b263bc49308be2a04340845f150a5a4a22fba745d3a31de24edc737c07f12de34c49c94e419c822d6a671c49f27b5314e5c08bef18461e543988c5293ab39bc3394893a43a269c85287188d0b2b8c745436997062da410e88bd06ed081e1da820706d113de47388e9033e233c27b806d05c2224438d906089ef23440cf806b13aa1b0c2d884f728461b1c13084808b8b2e6c5a58b87171a2e145c58b830daa27a20abc7e50f3e243c71e8a4514421ccc59388930eb6084446c8a43146e46bc7e48599118a228c5208d0b0506171465d9185137a4c5433b86db0d0a055c1528427089a49049218e2316222b446715243967a2bf46715241962a2b54671c6fb1885055e3f2879f121e38f45228a210e662c9c449875b04223f2446288c311b2290c51b8cbb054237dc9208157178a2ee45ce8bbd031f19ac6a6415786b211b46718449015a063c0ab52418a6a2fb291ec07f0eb537de3cf87e51c7a291498a8a2108bf322c5c442d186462ab459a8bab29f6541c46283d714d229ac53786a11366291c4938fcb1bee061427182d10fde117a91dc6ed120a1dec32e5237a4f201a40cc9236836f2dfc5bd8b750cd606dc04285590dd61f5432e861301f6324c5c0890f16d906de5bd8b750cd6234c6ca81b71702243c5b683b31a0e17245b38b6916f20d1446287330fca236491e86e3247548f65bd85c916f21f94399927909f231fc91dcb73207a2dba0dbcb750cd6233c37691dd036e2412905d1890746482c81341b78ef606dc5a4866f0cba234c0828ffb02764b2493c942a836f2de43c781b716e9486e484920b897200520dbcb6f0cd2046c29a8b7b0fca1ccc917866b0bf6184c93c865d122606dc06681111a9a2d9a768c0831da1336e1ab83c719b606dc79a4fdb8c0e3f6a901d1b5120d47ce8f98a4ea3fb078c96351f388f2490a8f8cacf16f147be199932ca3db0dcc3144fdb9b1e56147ed447583c60fec23b83a70a1211d419c8053149e47828f2c53516a52706937878487ff0ffcabe468f885a270434751e188ee23ba8cfd2471d8a496a8b5c8eb257e23a2841c47f210501fe45d807e807700ec8cc514585e63faa7edc6f100293be68fa91f91df20052724c0ef07b62b0c7248fca9fb31b4436a911717193dae1039096871b0e349c74edda3de24140e387049d6b243c5314d4587fa318623b88e90b9b11dc02988011102173475a498391ce3f6c474489b86b60d7403e489797de204cb408be88503))) (q (q (ReplayFast.packedGroup 6 0x26947a48ce70e5e3bc43f18425105a421a3bfc6630e62152453d8ee10d622c6c8c242f980ee1eac3d28c6b268a3aa46ac90531f0e01fc4498a69120226fc6938d03243a1dfc29a8d7d0ce2218446983cf165e0be4a674b2f80ee1e94922963905110be63318f87165e2aa45988af118062f4c5bb87191c0a113c4d1815f02c210944d28d611ad20be48b78c429afb4d147548d591f0e340c6938663171e2e9c5978c0e9ab32e6c5e48bdd1702308c7d382129a4f2ee45c58bcd16e2084c5fa4d03976e2dbc5f28b8904262f2a635c0770f4a03f23bfc0770f56103446980770f4a1eac33086731d52465c627921d0cf21dfc5a58b53169e2d245a88b5b2d66502a3bfd21d158627fc1ce87190e621a943bf8f5516d5313e5c18b69174249b45a64a3f947e2e92562c8ab20621ccc0854aa3a0aa2a8c54b45678086159a551cba7177a17fc9d18ef120a601fc93d8f4c952f364c03f8c0d16e62d5c5dd8be1174a59ac6014a7d96ea29ce6948b8e947f2dcc5c68b571a522f82342cb8d0bfe2e2233cca5b171513de24f911e83e32e145db8a9716d5042e5d58bc116f239245ae4077919e23441e781f109ee014c08588eb08f64a948c987f50fc601dc33c86710cde0fdc78d8685173630ac5e48bdd147e2e02342d21d00fe029c383918504160b0c40688331de24d146c9946d129625244f28ba70652268c64089b109121c64aa195fd2c2519e6206826f1e3619cc89884f1a2420c0c303876884df19ac0288c1880ef233c0f884f700a6042c475847b254a464c3fa87e300ee19ac256407791a20f3c08588eb089a4a940f884f70fea2a8c47888cf00a6064423d91930ffe1f8c137867107ee487433c84f10bf601dc75446798e663042278c8f11b9601fc5ba8be30f425a32137c4f111a20f3c08588eb089a4a940f884f70fea2a8c467866100a611ec8c987e32a4619cc13783cf1d5219e4342859084df233c33981f102164a9446884f700a623ac23d840d23261fd488b80fd04de097c69383051b511a1639987a107061a144d28dc3176d1a165c68b8b1712230c56746798e6601fc45195b90bf21e8479f8b1115a22a245c48b8516963f6429a835306aa1d6450e8d0b1ac224041d0916f215a209462244f191e223441e788cf03e213dc029810b11d611ec22692a523261fd43f1848720a6513c7d48733095a19ac1378ea909e217e41c1848f1a062e122fccb6b068e2d9a278c4f10b232d245b78b7122462d9a278c383091e2e144d28bb687072d445c3926d179509be467866b1f5207c427b8053021623ac0c892a523261ffc3fa91170dd203f412f8d270dca09bc9ad86ad0e8a16421b3cbcf091e2eea175cb79269a2dc20f8c36703e217ec27b8053021623ac23d919323660bac3fa93b7119e1984952921d03221ffc03b90a507063c3c33c8c0087070e0c0859193254a13dc02988eb08f646ccae788d1079e0bac829836703e21fd43ff81910bf601dc8528ba7119e198453e88a1276e487477184f107560ea4072823114e62404342880d0bf21e1a539d21d14e50e0eae788cf0cc2042c8c984f700a623ac23d91b3254a0d9c17587f50ffe06440f885fb00ee29f402388d1079e414c8528ba711424edc90e8ee310021b44324864b070629cc342d0a511422404608881d17c617fc60144f1a43a26c41ce8526870732e41168383116a1d1405ec0bd00f90e0e7c48785046220349eb83a880ef01dc35686a90bb216443a28eec86cf07c4467810b232613dc3fa866b1d52445c37480fd0dca349c165c8371b1200520f8c4f700a6042c475847b232646cc17590530fea4edc467866111a20f3cae792a5243a065c226817f158a19ac6e5807f03e2268c4a58367070507c69db905300fe05046e5921d0fc63f9c1048ce112da22c44b78949137e26e44b88c95084a3644a98911d09e208440f882cb0d0a2e0c3e48b4c8d0b25b44df8425084e22c44dc89cf04ca1f8c7a683ab2c8608c40d480a30d0a0c5c44184e10e52023c368910d245640ec63584dd25850d9e90e8c5506ce252a562c4f700a6042c475847b232646cc175905309961fd49db88cf0cc223441e795cf254a48740cb8191089a19cc6278ba7118a2b143978ef11b0a463400a8ce1134631541d583a901ca08c40e486490f113386834873317aa2d743e08be6989f01fc5cd8bef0dce4d8c68e8ce0958b01fc90e82c489e314d43b042ebab9e042c9529193236613dc02988eb032e11ec3fa84f105d525ae45e8b8e89e313c4806890489e30bcc6938f0286074c34180c2f312110bae47880511e36029c383820b058620cc7789345243a461403f82c484132e749098bb68283474c5da410b89ee20043fa8daf028221e40858051120e241416188d109e20c14382833d0d8e46cc383410b828213dc4008c770fea36bc08582090d8e0cec8d988cf05d6573c3308a7c841313dc3fa880118ee042c0a0805303263b143f182091e120bac3588301119e36847788ea912d6303461588df060525ae7788ea9217a0c0e03f8949192a0c0ca888f3a860719847c5430186864874931844509e22342104c4f70fea20046d78c7702163aa40a0887900a606740c986b11bfe41547dd8209067a0c14181830105ae1e2c8af872f116622d43a28db70a7e461405e80e52b6e01fc7d5910b17e508261e78f831d52) (ReplayFast.packedGroup 6 0x32416a8aa917222bc45d48bd316ee308ca7083450a6a333c10e88db0db6533c4498719089e26fc4d195d9084e315439a81610bd50b5603b87a527461eac3c782d515ba2c745b68b9f170e14d411d83d30aca4dd409742d580ee1e3c3d587a518d607f410c80770f4a4e8c06487ab0a6a0b545b48b8317662e9c46d91970426533a16ac73100ee1e949d1807f01921eacab182d517362d9c46d849504762e3c7a6919717090b5603b87ab2ac61cc429a87a5274601fc064878f068a0b545428b0d1702236c36c8495116225bc5ba89b91386465c33583a9299e234c227958705125b3c2a185770a290b561a29563047621844d7912f29d907f65b98ba5180630345e78b8d068a08ec1bb40c998d601dc3d287ab0f1e22bc7548051214a36246d481fd019217fc5d2823b05aa3fec72b8bcf0d0a0dde1eb8861225d0b5606485ff03fa01dc6358ea900a21e943d58a3f1b0a08043348a96819307f403b87a518d636a475480510f561e3c16a8bcb01923514a8842d59742362485288af115642e44da886117c6320434288971249032603b87ab0f4a31ac6d481fd2a762e8454c8d891d5222643c78ffb1b0a0f6c0218277131635cc0648a3519a21a120fec0770f4a31ac3d58ea90bf641340fe868507d60d5c8b492a91c6610f20fecc6b1d5241346c280770f56362445788ab0f1e0f8410e81fd1992343c49441fd80ee1eac6358d891d5241346c283e103fa1e946d48051214a22bc45088ab1132229c3c78a9916422b845f08bcb0c162f8c8cb866b176e234c231848f1b860a244d489a317ce595c64a8c8119ce2b5c3f590b31f1e4f8a0fecc6b1d52341c3359020819331ac5f08ae1164201dc3d58d89043a0f843d28da9115e22ac44c878f10ae35cc1ce8d7b0ebe0ddc1bd8533146a0b540648f13176e22bc45587f31272183411a81fc9b53300c2ff8be49b132dcc2ff8b6e9b0b2d4c2ff8b5693f301ac03386c92b910e3699883570b9a0e344fc4ce3915e22ac3028b7316ae2e943528c02958f2e8c3028ba48e9f2ffc3028c0c860701dc3d2830327460d1445e821918d61eac3c78d890e9e172477891851c2e2a4c4a48a2b14ce32548d68dfb19c62ddc6eb8be48e9f08641a2830300ee1e949d18d89117a31ac3a786b11f4a2a4c702474f80ee1e9463588bd068a0c0c10c93a31b123c247dd8d850f561d3c7e28ac7206a3e9c7d28da89e134e8c7768f0917fe1dfc6114f09893e2ef2776d45917dd1d3e9d183450e9e2dbc7e68be48e9f3eec9d18345117a381468a874f264e3e1c3734e0593fe1aba563c0770f1e1eac3d28c6b117a0d141818219274636247dd86b11dda36147e28fa71c0a260c2d88c53158e127c78483d316e2487c5bb4f099e8e11341a280770f5601243d290b50756375482880e5017e45cc204814f09f6075c418888c9c0b4e8c7024eeda7461f8c3fa91851c0b385c6d4d251158d362663580770f4a1eac8cb91d71e261ac43fa88811e8a10248ba4d85917a08644d88d151b0a465c8eb8fbb1f622f8a6c2c8bd00ee26c44db89710f4a0c0c9d18345043231ac54985c90d5d0c0e1a288bd043231ac03b87a50f56014449e93451d520c0c4d88a930b921fd44168d7f1e8e241c16187050bb211e49324a939de246144f2430380a2086403b87a50f563b2c1a28303090e12e400a912115260f4c5ba4a93a68a0d1493d83a8923b1fd4932430380a231ac75480770f4a4d143d5893d117a242448383030bc21c1443a887d105a06ec4738ef1230a141c358894b079e10244f88a5b2c2214d428b421980ee1e3c3d587a5043201449d18c6b15262aa45c88af118062ea45e98b77184622f446d821d092a333c5df87191352268c64a8ce709b238140af816118aa17ae24a862f251e37b4812866b11a6247420689570bd5333e03b87a5232e303a549c0770f561e9410c805127462a4c6678d8515ba2c745b68b9f04760f4c9ba95b1025d36165498ccf117a1cc403b87ab242e36145b48d89243a2e742278d91934a2e826c4d197174d361603b87ab242e1e9410c8051274636145c089af0dce53b26c2c34518d601dc3d5878f092a37b464780e516e6236c6c2866b232e234c5b5828916f22074671922b14d217ec6ae94af0cb5361603b87ab16e9333e03b87ab16ce2e0c5c389af170a465c5c74a938e6201dc3d2821900a24e8c3d5878f136a32046678b9b297e49145498b8e999f26c46b9873100ee1e3c3d587a5043201449d18565199e2da410e8cc91741159645e89b5190225044d88d730e622db45cf823b24b208741e9856504ed333e4d98a690e62014463580770f561e3c4308b731702125446d8901103a2dd45bc8a938cd60a244694861917a26d46408941136235cc398823b24b2087499985658aca0e6a17cc05311cd086617c919717c60be48c986b100ee465c7dd841118d63aa403f87a5268a1eac3c78535264e27c44fb89fb1ac232544f189ad223a51f42b682191ba22a4c0978b70843301fc03b8ccf0a6a31ac3d287ab0f1e2e445e98b77068a404410c95630fc648cc2cb898285f331ac754807f00ee1e949a287ab0f1e487417c8861176e2ee43bf8bbe90c33aa49a288611afb2f844718d0290c33aa490e807f268a2184398877f16633d3c5e648618a6a48745c88c0317522f4c5bb87192966238cab1844f1346)) (q (ReplayFast.packedGroup 6 0x1eac898821918d628fc46d93370f4a4e8c921437780ee07f43d58d44867b1c748f9421983fa0fc403b82d511d2239c10c82358d86247a10cc07703fa0fc416a88e71a0e31ac3d287ab043241347688983195216c411a8b0b0c96043c32680151ad6178c43e8506846b01dc0648219209a082c3d581fd07e21e94954838d226231ac16a8f131f0e4e9c47386b11a0e198403f84b3046a20c477895b71f150b563ff8881123e35d4284421998d607f44fc83f11a0e082c03b87030ce6086416a8139027a040c99891ef002a0cf411a87ff1102247c284433d83fa0fc48f780770f4a082c6d08d070cc201fc0648c6b0f5616d42818507123e22144408ca911ce0b042f186b11de246142af801b04ba19047c542d5843207f41f88c6b00ee1e943d582d511ce260c11a85b128962c2a16ac1fd1a0e19cc02981dd00ee22040fe83f10f5601247258ee30a1108d60fe8c6b11d2239c4c184ed1be908660fe8d0700ee19cc635820b1f061e946d0866107e201fc06487ab0092203443a887d19a23c4c47488e70d6208d410c882f1de2461474582d51616121c27789011c9629a405f8f9285ab198403f80e5027a141c243922b12022cccadc423586260c448f7813d0795086600a810309662c2a105c1fd00ee1e943d580511d96082c6c78a8f1fb61ae441c92d6841707f403b87ab0432102463080770f5607f449e8c6b1d96082c00a8839120e44844fc8c9d0bb224748c2856700a21b443d2934500fe032490e89e5174e27fc1818c5a843301dc3d581fd127a31ac765820b002a20e4483912113f232742ec891d230a159c02887a5268a032433988d3073e13ac90e88eb0d6239ba105c05100ee1e949a287ab03fa24f403f80c918d60b0c25c958510ea21f441689091f76159c66888e7230a06ec90e86b10a0e2e9c209840914fa47920fec07f019231ac03b87a503fa014410c823505aa4d1438385152d024eb499b856704160b0c29a880d105a188c8c289f10826332c62a8a512a6e297a16ac1fd0c0e0b544848c9d0ed10b560fe8607046a086402880c918d601dc3d287ab0f1e1b4417986730ace35342b28679118e0dda11ac21903fa014406480770f4a1eac3c79197086e4cdc33985670cf2234c206907f097e1b44483880d288108660fe805100ee1eac16a9197086e08d410c86d112123274261820a85ab07f4028807f019231ac03b87a50f560cf428a8f9d07ee3eec2b385650c161fd48c282d5118e2cc45dc460b98d617ae4748a2313050b5616a8d268acf31ac03b87a50e5e3bc458d87f5105a3f7c3ec42d58c0e1e3c2b28567101a241436882d48acf01fc3c78def2c361b441a18909193a4dcc899456597222f4c5bb8bbf07ba416228ac051019231ac03b87a50f561e3c10c921d268a1b444828d7f101a3bc48c2894b1a4e268cb0d8718867b07f402880c918d601dc3d28cb1275a0cf47dd93450e0e082c161882d230a3a421c1c4891e990cf699592a5080632c40288c6b00ee1eac1ab8607256a0cf44c185b1111a20e410595dd162508d683f83f706be12fc1e381c5257107f663581fd070608d46588c00846b31ac10080770f4a1eac5ab8669152e353411a843d8cd630021c1c1fd00ee1e943d58515070615941f58d4d06ae45a4954843d040607fc66e8647117115960fe968103fa080482985150a6a01fc03b87a50f564cdc2b28bdd1702308c5e48b65176636ec2b345658a2a4cdc0fe8535040201fc03b87a50f561e3c2b28b6d173e2f4c5da907116a115960fe820118d63e1c28a933700ee1e949d180c90f5636ec551925b0d62405a1c1c51503fa032463580770f4a1eac3c785652d023e0c1c14235846a35322b2cbff1702308c5b294eb1b3e1cc41f589df22d235ccb58451583fa080403f80c918d601dc3d2878f1cae368428a8cb11f060e0c5ff8bb318462f241a6877e87073eec1c1451580ee1e940fe8e57019231ac3c78d4d1f3a19847c18c190707303c5f987310a9229ec40b86b124b6304211ad6810ce507f60fe8515209a032463580770f4a1eac144823516e62e349368b5685132e445bb926d16b508d603b80c90f5607f428a904d2262236c29a807f0e62230411a8b67169219a4066862913e2252c2fc919716e908d603b80c90f5607f428a904d2262230446d83830aca2d2c03b878f0192236c46083e3046a086c10a8a8915a22c44398862f00fe2e3c8cb866b170a234c2478289165e2e4c2f58e010c1628c4536896f2b2a1dac48083550db60b32305c3e30cd2010c29a807f1a62258420c862920c6018c97645eb87c619a402188c111b601fc50e8a251a16332c69889611202565483186d90db6285211ac66900862a2456887310a6a01fc42b839b03123b5c50e8a25046a1ac4359841923260c640318b85264a27b22b2d26d04262d3c8cb8b588a2b07f40648c6b00ee1eac2b28515217644c22b2cb73171a49b45ab8f9d1801145603b87a5019231ac28a919723263e0c3588fbb00fe14d431189f11ac21aba28ac8db00ee1e946d081fd019231ac3d5878f1a4e1b541bb8f9d05aa303a1bbd6b905ab198c6e88a031902278c4ff8d730a9201fc29a87310efe276c2b58cc904d217e20fec0c918d601dc3d287ab0f1e4e8c10c81fd05aa3e0c8cb8d591f0e1b5469342d580ee1e3c3d587a518d607f410c93a300fe) (ReplayFast.packedGroup 6 0x17ec148cb630d722fb2123c08503b61bbc93c40679a1a019c37586ef002a19443358c3d116e22cc18187a90f56091c70786bd11a60a4410794db05760ab4527831a8607019c37586ef002a194433582c50c1e184c3088c3d0bf6157c02887a5154e44c4305947b2aca0c4c181455f8f5e019c37586ef0ca2193c3098611187a22cca3b92f31aee194a1bbc60f0c2630f42b392f329be4a1476f40678cd6019c2af8d0d0d0a019c33586130c221eac1bb865d2a92044235ec2c5186e2ec45b18b9917da4e943078aa700fe17ec38c8bdb092a1af49d18c3d116e22cc88488f9057e203487586f910091c665f68b6317324e9403f86bd0e2b52ac61046bd8cd2033453489f520911a1633588cf0cd6019c3d4855e8ca719ac2afc40d11a513b604284ec80cf19ac1628c3d00ce34342af86bd2aca1564342455f8f4a30f43358d770ca6043c6fc855f0dff49c42ea8a0e8d7b1e9433582c90d4b157c2b2c1b924f1145645b88b3262512b683186b51906256a129c25316a228a45a5425384a60f841ef8b6c84a72e1c1f18b6680cf19ac30888d307ea0ddc342865d021e12b42af80510bf60b1433588d307ea18441bb865d021e1a14256855f226200543078c3d116e22cc55386a500ce08bc7bb82530607159c77885650a2a230418186b9973249b45bf43038bf60c0c5a746a583ca1c9c39585f10d99157e93c923703c912b633582c500fe22dc2af87230e4e17bc0c692e311d61114256455f8cd6233c16288b70abe079439585ef0f5d157e36281990326067c39584450bde01fc256d3a527e50dde29c85d1010a4f42162c611187a0ddc256855f058a19ac3768031120a1a949b985df0d091a963769277242a4f74a5642c58c1e0ddc2af8c1700a20b1425f8ef908bd1a169ce865c8c9b1cc481e46418fa64612162c4ad187a157c162939123ea193477886408c9b1f4c1624643980e237c6124641895a305c0288c0f0bf630f42af82c5272247d45d388c9171e01fc1a291fa858b0ddc256860f0bf6303c5de86410e620b12320c8e318010b16607921d00fe2e9c46482c48c1b40f45ab45658aca2f92305c8cf1bfa234a303c8df1815157e2af86ff1211157e484855f06ee30f445b88b30c861c0400a8907119e234c7bb82910819178e5d38b75182253a46094567987a0aec875455f8c26184448487010dfe1944a3d44ad895a409a277d3730ab237e2276c55902221972256c377187a0e8c9b98455081a234c321837708aa1034469866b23ba41bc7578f1f0959117e18d93ed0bd5115661e87a923a232e21bbd20b071a0dda1e0c45f17290e363098c3d2b0a267c33586ed2542324c8a9437786ee01fc30785fb181e30045c78ba720ee0d141c68a051cfa3b2c35e8c11182643745ba438d86ee2e9c464807f0bf6241448491111e0a2ef441c91f518221ce4ae8900a86ef341c3218d8e867b014452788eb032e4c043934327878201441fa8047053a0d04182908f249e01f213dca47129109be9e196b3170d086610c8851010a2aea10cd319269107f61ab835d260e270209cc575252903263a1830b212233b413e40778e86445441e8eb3038e1c143838f710bba37e2028c21903fa13bc63581fd17c20ddc5db88e3027201dc3d5951117121e945f28b6f16422a6403f821900a2341c26a80c90f1e215c5a9827b17de09bc38a867284f70f8402183470e6223040fa894b131628ac50e89a304f656549cd84551bd20c9c29989368273086402883f11a0e31ac03b87ab266211dc2e688ef1c460cf44fc8b3f19ba49ac09c838c80a308640fe84ed00a2461c6a6405183fa01dc3d28be506ee13b402881fd019231ac03b87a50f5614565db8bef118235f21bbc1fd06ed13b60fe837703fa2edc10c81fd019231ac03b87a50f561e3c5f08be517be1cc447188c71a06353427684ef9f3a2f8a276cbdf16a619cc38a889723362fba275c8bd068e25ba181cb491f72084c5a542eb8a9243dc6e8421986060bac10c81fd00ee1eac3c78b6f17422f2c39884eb17be014472b8bef171221849d444eb8a9253bc5db8377a32e2f8a181c2eb043207f40648c6b00ee1e943d58ffb268a01fc5b78ba117be1cc42a4925914562f8c8cb85c91962487454942eb83fa01dc3d28be4843307f403b87a504322f9216ac49f1e99086610c820103fa032463580770f5601fc5f08b6f17422d4c5db953b0e6223241ed88e3069a1a947a68bdf00a23bb210cc1fd019231ac03b87a50f561e3c03f8be116de2f945d08b5317125444a9d873111920f84021834504ee32fc4c58f01073a279402888db1a59082e3528b8a83fb032463580770f4a1eac3c7807f03fa082c10c93a306ee0b548cb85c9243a3bc48c28a9312de26c45158d31235a0c0c8988289147e0bac33588d3079e01fc627849f191e2d9c21bcb490a6a4cea175c2890cf20bac33186d502163fb4627430385aa08640fe80770f5601247fd84091d4619c4a5181c523f90b561bb820b00ee1e9410c93a303fa01fc0648c6b0f5610dc7fd84091f063eec16a8f1311ce48743588c53174e3e1c1819515172110de1bb821903fa032403b87a50f564cdc1448437243a475c78986b1246110de03b87ab0f4a03241bb82890e62082c898821918d628fc46d93a303fa01fc4f2843714561ac47d292bc886f01dc06483770416)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c2e192472bca1f8c2d986d10dca1ba4853855b1a5e0054a3b86611b96414c9ea8dd9101a08444808ac51c4d170e02880fd014e00b475b8ca70bf61d1c76d942b0b86372c320460b80a203f4053802d1d6e329c2fd87471db6006c47385b32d7a182ca1580a7005a372c0288641a37e10fa305d5e529221b9434e4607880230ea2dbc8e700a2378a2aec55d18ba36dc96e45618aae3baa2aec5db10a2591c0418eb10ab90e6e0778065918a1a82012c025014e00f49db4025a30a0e6c03280250a7216dc94e85608ba3102c57b45b7a30a0e6c03280250ba214e648480fb1b56130c00a40658c0e30a2012c539073601448c280b317562f9c2328201172616dc994948b1a7200945ae8487098613040f28015221e49c42ea866b00ca2fda2dbc5391821157e191823b0f320f44454889d0abd14e68c2839b11be14e45f087d300a202cc5d28201171a1194994948b1a722d5c2db8909120e267c36882f31ef62fc41868e2d089a111a2dbcb5704022e3424384c30982079400a910f0baa49c4032844b8cd62fc2012c7e3230a08045c98051073602cc5d5846517aa0f4460d8b3515ea14e432188a9114a227444a8909120e17844069631002a0094186807d0c1623ac69c844d252e1e440bc8ca90b6e112c965853f0ed63b9c5158d73073a33141bc95f517cd182e762915f02f2111a232d1d71e2612bc2dc84648a73182c0288643180a300c40785388c17461446f8c1b17ce391458f8bf70c16203432093290fc657f2305d1850736241448385d18982158617987d28abf08746578273101a26244838c55090e323a29cc8df17c2461446f8c030c86391458f87e52bfa2fc2059c35f097e41fc48385e12c62213c93f830d2116112c23880b302f10e6e85e8c2b11be3032117c0671ff6019c3378e9501761d94033866f045e0144731422f8176157c1178c17185e0a24033866f1a1a234c5bf860f0eca158455388c900fe17ec29c8bcb170e0d1429a8731043a252c50e839a8a732e6430787650ac22a9c2fd83450c1614e4418887b03b233ca29cc5fb0eca15843078aa7068a182c30885d10a72159c08286ef0cb9174637585d08c1723243b2807f1de227944d889af23d517463b2860f0c22182c32e85390ba2021c2ef872b0e46077c366806b0b724d62305c23b079e1e3c46480e510c234122b0c61122421bb40188539002a041432e455f845e0a24033824917610a260338c3d116e0fdc2af8d87009109260288c131f3a2eb2117c0670cde3a5405d80670cde215c3b28e62837f232440985608177019c3378e9500ce19bc3078c3d116e22cc0248249037e157c14480511a1a1e3c46983cf0c2602ec61894e3172a2dec6038be9175a231446d8345045e14d43058bc3265201043f18acf1849182e5ca821d068a2f5cb1a8aef231e268c4df8c55084a31d48bf40bb8c26019c33788d3079e0144024855f00fe02ec5d08b9f17062da45d983230b8214d410e8fc9175601042919053243a113495640bb8c2634343c7805100fe183c305834501762dbc5b98b77170206dc4628ecf16d64ca402087e323e102ee30583450c26019c33788d3079e34343c78c3d03da183c2fd80bb152a2b7458e8bcb179e2f7446288db0a6a08748618bd50082148c5da844d1e92463c4d287f10fde26fc39a8f8f1bd5184e686805111fe1eba05dc60b068a019c33788d3079e34343c780490abe30f40f6860f0c26243c5f78abd160a2d1405d80030dce26fc10e9209134a26a445287330e6a325461590cd0eba01043f8905317924f8c7c78c0c8c271e3c0288323068a01fc30986e7043a02ec95695d920a61ccc0208c2a8177113422788eb179202ec5274613868a231424a8ecf2d1e113429188eb149e02eca6496a88c17019c33788d3079e0144024855f00fe183c61e88b711662e1c5c68b8917222d9c47f8323045e2e6c29a88c5121e236c7e48b930082148c5c2844d085e42344e782a11366083c1189374851306fc1248b9916fe019c024855f1762019c3058c2f05122f6c47893a5118a0f4c03380490abe01fc61e88b7064612549fa821d09da11343908edf057e1be491290ea851330841448c368c173244610455f8cde184c1fb886a8513324433788cf0dda330c91d83a3027649e20dfc249181e305c0338b7505120fdc5c78bd100a2304c19187a3174e0f7403f9037043a06fcaec8733182213b48ee8c1889db0d1424a890f255906fe0288c1317a201fc61e844d089e2ef48378c191f9230447978edf057e06fc78682c58df243aa144cd0900cd09267fd80678bf6019c1248b5917c62e3c1628c0f0512101c15642c580ce2f8c99b8b8f16b203341628c19205209242fd88c10f26305c5f1807f206e18a439889f11226252c3f18f132b6d0c0e6aa9130855b30f465c864522c909260338b8f00ce17ec5ac8be304920a269368b748493019c14482c517a22f8c60c902916b2033499b83df1826011c03f8c3d116e17ec45990370f3a18a44f889f713f63ef464a89ad174e46ec1fa824904222994107428980a2019c60b425585122f92033c5fb0cd6019c469840704aa0144148425580ce19ac46984071a0e343430983030f5e08bc12a86eb09d909561238c3d116e22cc00a8255041e54a4156864f149e49e427c88ea845f08bca199622860719ac03388d3080e) (ReplayFast.packedGroup 6 0x1fca8c8bc7284a2ff45ed95f91761037e06f803f015e4e24a8c8bed16c630bca128bfd173214d433280cd01ff1e7448940df81be185c07e81470cd61b8c4e287d51d79037e07e87a9007e029c06f8d192749037e01280a7005a03f40888187036a037c32985c302b608c46e580af243a00fc6148b63185e2ec4a298b9910223db206fc0a701fa04440c38147036a372c01680af0b8600fc3d48025101a037c12782d7008e194c14e8407274a414c07f8de481bf03f43d480df0c2a170c053802d226a214404286cb281a2c0c35541b589fa03f20c3c01b0b861ea4983856120be1e241288218822303f42e187a9014e01f4833824b0f0e214418380830222051e01f8c16822303f403e824b0f52051c33589c5008e04441fa829c828f03f43d485c300fa419c73640ff94d226cca1c40df814e16042ae40af9a7e03f201fc0df18ee00fc057847d01fe089c2009353072e0d7496c413d86b607f2057c0af01be1aec07e80a7005a03fc3d4813d0686487434c83f504a214543a285c31c3a4acc19382c925ae3af209ec0af01be1aec01f80a700a200b46098c1117c6322c687852681ff02bc06f86bb014e014460c8187182502be01f80df0d7e1aec63b805101fa029c016807f004a366448f82e31aaa02bc1f883fd182604f460c8bbd174e16dc31081b701fe2f8a09ed21d1b961a1207fca7316b102be2848501037235aa01fc0df0d7e1aec63b805101fa029c01680af007e36647fd88d3123e503416e82e705c617442848501028e04f40eb927501fe081c45b81b5041a134ca0990f31eb22922106c8b70962427c1b08d5f00f9081e05388b90c2a185c03e855b041e095ca0940ff804a22d412f921d1b961a14609403f815e037c63b80fd007e11f407f88b52d82170a07fc0df18ee00fc23e805101fa02bc1038ee5014e22e474b8de7281a03fc33793070cae1a5496540ff80a203f406f8c77007e11f410388b9068603fc35d80a7285600b40128dcb041a194c21f80a728562fcc2fe869b182108362e880fc840f22dc30a86171bba089403e40ff86ae388c3f382250c1500fe06f86bb0d620144053802d004a03fc01f8be318223eec1038e471f761ccc03f8535215656dc209420797de30ac6188f1b041a322c3218d211c6903fe06f86bb00a203f4053802d004a03fc8bd8653014e304460990531b9650ac8b68a6914421a8207fc0ff272e30ac34e8c30815f037c35d80a7005a0144204840b07ee100c07f8dcb0cde02ba07fd42b285d02be20183f70816102406f86bb0d82014407e80a7005a009446793e11b96183c05780e18b861ddc90240af814e4f846e5860f00923b6c0708101015e03fa070c0a727c2372c3078049040e038407f920f05a2175c32b42d181ca4f846e5942b0caa1b443c6880d17a2172c34e8c2b05a22de22e5cc31175a01945ca40ff8cb243fc0a840df80a2029c01680df01fe19c44698d4b08120c6a07fc0ff01be172c01f83f700a203f4053802d116622dc30a861700fa095c1e483c50206156c8de82c929ea40b4b50455b8ab643eca3b40ff8b96037c07e80ff11720d5c35c40ff87ee22d42e180ff07921de446846b980a222e4053802d11d60c6c48f847b19523ada01fc3f701fa183c7fd866f22f6041c61f803f1a9e01249b68777213d172e053802d01be172c7fd80511822304c34ec69d0d43322c5f1469da0a650ac50e8d0b18322e9c462916c8b97037c07e85d10b951a6e8298dcb00fe304c3998f390c0d194e6e58c2b17923c6c5d9834d0c8730c403f880b0c85172e0538dcb005a01fc02880250b9636646ca87e311d6311c226921d0652194c342d0ab0ca1194e6ca8b9517d22eb45bd85351e9119465c78b75218630422e5c0a700a200b4328942b1b9610fc8298c130c0e172c53491ff16f1172e2e58c108ca3029c6e5802d00fe01440128c2b18622f245c08f1b17661e8c1a686438dce4ce2303d16d1821172e5938bd0830f01fc5f18535298d04ae1fa916481bf014407e80a701be00640c3802d0636379c69f861711ce23ac174938526e23a5c76186ad02b252d439784cd0da21f8c22680250b96529c6e5812b0c0e19444878643087d194678d93d48c8736544878f65289229a45338a21137a37ac84d460780fe30c45e18bf916be2eb49b495f88b9750ac8298c19273241ca0c3c0df0c2e014407e80a7005a01fc6cc8d550fc634e44758c47099a113448f8ca90d5a3adc0ac920f11721cbc12f921d030e529c60c85b7177a18840db8be3171e32b45d345b791422314627418784be1b446e58d550d36365412f921d00fe00940c3832884bf0fc4529837e830f1cbc6aa802504be0dfc6ca818684bf1cbc012878f0ef2061c1f883c8830f01fc12f93e5030e127c6f589bf137a288453389010eb60874832425f80fe25b44df8deb189d037e02880fd014e00b42db85c301be36646aa8d3911d6311c75b844d28663b6c45c861500fa097c3398d07243a181a12fc8b90c2a3b6c2e5825f0dca3ddc36746078ce6234c1e78be3206e54ca06fc051014e00b406f831a8b871d143a3807c81bf16dc02880fd014e00b432080df1d6e170c303860a8c8301a469c95988b8716dc07e80a7005a3adc2e1860b80fa18545a345c381be03f42db80a7005a3adc653929f00da1d1c76d94950bf6006c03f80250c16)) (q (ReplayFast.packedGroup 6 0x1f940c68bbf109e23243c88031065106365e3818d0e7b28548c2418d8e7a0634ab38f86831b17243fe8a4f0fea22a45da8a530b862f247c38bc51f3a148c13f8b4f031a2edc2268b8507be448c5dc4a53978a294c5da87f517861f8c291827f089a2e1452e855b1792414c7c390bf16d62edc07e87710ba22d3a52eca5d0995294e5da87f51786243c39ecbc9178e1cf45294a5d978e294e2e1827f170a2f149be948b169e1dc45db4a4d8dda195a10dc79d0fe2086c81c4a498d62496a51fcc3d238e256c1268fc2946b126469b4a299036125c47c4a15814e4eda30dc8a7115622bc30d45c38b8647e41804a0f80a22f1a4fcceaf0f4e20cc6a9870705861bb4179821912ca3c0c3a292cd0f1527165e38bc5121e26be0288bc2930f261c121452d917a35a43ad8759042e14b224dc34d123224544a1849b277926264d387c092fb0714975495b8cda3fda133c05704cd25168148fbc86eb22ec1ba432980fe0ca249ec8bb1a490b4609b82d0926f243c9784441a84a110235ed3a50d790a7645e829c827722f409d40b3814e02ca256c0cb095918e6462863891c32384b27492b919625f248ec8f12ae9172e31785ca837f243c0df44ed87a213b2175c8c705d523fe02891de913b23c47bc489780a223fa40bc739102d225603f939291274de4a374881918a377a430c7a110c1055e408815690fb30f46464875918a31c2435c227267921461e88de085731cc415c484b83823a92293d5b70a4d20c64628f98905f0d148ae481f921e2c9a402c8c11d3913de1a684f68f7f23243df47f38e72207a3f3c8c9191d1f56461902a8fa3183c624477f86c2361a140c35705011de63088ed48e33230c89e470199464152367c7911fad18661af861886c70d5c526417b907a393a0bccb07007d05ae1b0817880fb05ac03e417182e201f2086c10d00f9035e06b807c81b3036403e417582ea01f205cc0b900f902c6058807c815b02b403e417986c601f205bc0b700f9006600c8178802f005c0bd46cd802e05e20bec01702f9044e00b81128d97008c2fe807f004e18a204acc2f16fe02545ed46bd954e30dcb43869d11f11ae605d8b5e8d4307847f1469d925630da0c3c18717051a6e5e785ff17951a5699b8be28d0b2fd43cc8b708cab28149df80108c2f39f430a91f50e02004230ace7d120a242442184b90021182e05f80e502a5175e6d68bda8b973744a4245c3a3f2131c4a245a79b762d445b683db173d16065de8ba717a22d644f48bf28abb156c26184c11289156e4848907108a0bca2a2cbd3179a2d445b69309173d134e36a8ba3092a2f3221fc66713d10d9661b8bc717622ff45bf8e4916c50a2e284828b0a05053e0ce814e86bb427c84e807c864f30dca6693f484fb2e9c09b8bf282db05b403e401380260aec13e418d8dc6183ca5386a9031a1ca42e785a724910c161b2912c85af12a423391d711d216e4281850103320b8c036408188ee0204474428b860a4b3a05dc28b01765152168c10707ee0124954805d26d9034e36a80d30055097e4648739003e396a124c8db0c7102ee6178249045a089c05d8bf9175a097c16883cf0816100c5bd8b95185e365460982d717860c9c3318be8864f2ac457c8b39044e30c45d68bd7172a22f410e8bf915de26a44d18c9518aa358426c933d251e4dd48b880f3123208dc4a185450dba1f4216bc8bd007a4ca40208c070fc6009461286050e6604ea168c8d3051719c4609422d845a097e8a68c12845b174405380bb045a497c0129115097e0402116c0bb185e174403f8bd716f62fe40538c070c0a097c3f188e9089a0a2c7a88bad02023094399822d053b0d1410e894b288d0a2e1248c2e84bf30bc12f82498732092212fc0bb0ba201fc6ca8b7b17f2029c60386051ea22eb40808c250e6604ec116cb951962304a09dc345043a413a080c743107a44549be8eb300ee0b0c2608e9f0e0a176465e40bb82021ea45bd866f017604dc8378d4b23ba2f0c90e88d31ff62e546129635079e1ccc4d28be8820319bc46740bb8cde352c3378f9b1a1202ec337813b0b86040432d8777119d04ee2058d95026e2f5c2058b7b0cde30bc05d811b045a50ac12f8c0721aa04ec4e2425f95622be41138c31172a2eb41a28bd724fa087445e8c2f0c5e236c12f8bc32c6a2bbc4d489a3192a315467384d9251e4cf4213815f02c23f4a12fd32900821f8c6128acf17d108b65ca88bd1862089ca4f943d007a155c60386570cb6236c36880e50b9502ee68484030eca02ea113cc2d1862230446188c5183a2fe45d6822d026f0fdc0838137116e360461e413787ee19bc7fb8c3f0ab2089c0e38137116a489a113c84b044d04de3378c3f0ab23fdc0e39227196a0d841b18136845b08b46098c31118a2eb44618bf9031e30b2116cc2d1862230c5fc8067172a2fa44628bad1182307445081111535089e98386551aed08660e384d682b700fc0ad420da1ea4b4a103c28b045a01ac83040af8f520fd405741fd84de2d345c183df173d061e5c384951735051e205916481bf2b8c60b402d805a102c07e81470ce24592016c0df11ca03f401687a9007e343460b41118f520fd452e8047015f359c0c38db8805b02bc07e87a9014e00b401f804702220fd41288d671b7243d40c3c2df045904460888c3682b7029c61b411196c6) (ReplayFast.packedGroup 6 0x78c13840e79e0a2a02044ca0f17862edc29a80e701122e740f88bbd0cd604ac5b58137169e180c5e483b700fe341c5da8fc907c62f045e385231a9a11345c28a7505a1044697d811083e32ef45db8bb90cc6180c5e488c301124d7c1db8b9d141e2f0c03f81f101ce06347ce85350f3a1d4c2098ed717820d0c1088743021222e416883eb1c49180e07386130c050eee3768d3d25b60eec48d460381122e745078bc3176e01fc0f880e714c2180c5e086dd24ce131c81386988dbb283c5e18bb700fe07c407383a30d331d4c5dc4603a3ba445425a8076876f2ef40738089173a1cbc3998bc1021222ac1688ab3178d0b460448b9d170a3e741db41098f521a64587836106ae011c0574089977a04245078bc301ce180c3d48b6b05a22ed419183d7176e14d43c7839900fe1b745e490531f922f045e38523089a138c4e78a2101121d7c3ac88fd24310226084818d0dba2f2446282d10732414c5da80e70c061ea45b583d7141e2f0c1918bb70a6a01fc7e48bc1178e148c22684e31396342c6b68de5139e26cc4fa81f116322b6445588ad0c56188c25388750cd2198c04446dd81ce184e9be8329178d04261688bb5178e27145e4810917790b465db86dd05a219a43318613169d1b765db85ff109e2eea168cbb70a6a283c5e1807f03e2188c4fb8c9521360b445de46139ff62ee2301c6130c062d3c5db8cf9170a34a468c8b6a8c272f1c5da8603169e0e645db8613177250743328bbd031a04245e489c50dba148c3b8919f17091b765078bc3178200fc4088d491775184e6868bbc8c070cac5de435d8e860d72084c0e726fa04222d4c3eb06ae0f1466e81c32499115e1f5835704ae0f1466e81138386044a0f8c1f1176d0b462e48bc683e307c435882d1188e2f1a168c1f1177a0b4403f86b10a6a2f1c073866b233a2dac5da81ad1786184c92d8bc91f922f02168c0e703e234fc168433d913622e2168c0e7177a07c40d685a9176a14d40738bbd03e206b45e18b6b06462ee4331935f00fe32c45a7804307c60b4407280ef173a0fac1ab8cdd0462095c13c8af308ae262a168c1f1067a2ee49af86630a6a039c5de8cb1169e010c1f180e9035a2f0c03f8a9116322b6409880bf03160b445018603012e262c6b9821b224e1d7a301cbb916322b6410880290a16365c44d8c9b1b450cf635886b3178e2eec92d803e85a3010c4a089e3012e382c80985e9005104c603f813081d301fc07480c3026318a48ec813083e32ef40c6807f01ce2e140f887a50f522f0c90c8b6b05a24d7c1db914d176a0c8c5e38f9d173a48746d190c3178204042918bc9089a13b2168c0e703e214d43d28bc30f522e145de807f0d620b445e389511ff62eec2ff83b685a319ac5b58bb5178e184c5e48fc91782148c51188e705d20cf462841f1977a0b445c288cf0ce22d3c06681f1176a2f1c31780e702f223442e48d5506fe2eec1e7832916d62e746d18bc9008603bc36a81fa83e3233c3388b4f0cc617f43178b8509aa0f7c5e388d103e20fd45ce921d1b4603bc6f8844d0a4631fc0848bbb22262f220f8cb8507be07c21bac6dd1ab50b466868bb88413208410442678cde0b42104c6670a92181446389df13fe18fc67780ed083d039e5de80e7173a03f41048bc9177e2eec5db8897177219ac50788cf11a60fd43d740e7942a2d3c5db8669177e03f45dd820917923e1c50a807f176e2d3c5de8a6501ce283c5328399169e2f244608bb70bfe01fc3988a9116322b645e1879110262f1c52e8bb51bca2cdc5348a6714d629bc51089f51aba25b43a68a47124e39e477d82410c4e188c06582672219039e1cc8bbf118217fc3988b1915b22e1490e8a53019a25b44a588b10d6a29a44f889a3178e25ec02883751126039c33e860294cb0e645a78bc911822edc4e28bb5141e2f0c3c88bc70b922f043f2866914ba48745674a5d97861e445db85ff0e620ff423b930e94a72e1490e80cd129626be4f88626841303f45dd8bb7177e283c5e189af178e28545a782090d62239c5de83290b8646443b88b8484132edc29a85ff00fe09ac31187e30fca27ec4748bc1135a11345de85c3248e082250aca0f29162ef24d7c6610cc619a45de8bb9169e500c68648978daa1cc43c993c7102626bc5e3484f82f22f1a194c0a717762f04084889717860ca48c48031096e2efc5dc8605178a45344848b4f0da247221c6c1e307de141a194c1091782225c5e187e505e60ca45df884f101e2f146d88bb72bfa2ee4335838d2561225e0288bc4909f0bcc782890886530bcc07d958524cd04265e2805117862f0419489050dda2ee408486b100fe2edc3a9cc8b0a6a0abe3318753144904261948907120a0bcc26286ed0da201445e18bc1063632c41578109176d0ca60288bc317821f94406884f1a720ca418d88eb001632c42d990a7176e19ac0f58bb90e5257f41798903253a2efa194c84f1782014435885b91d8a01fc5db8329170a32c47038b4f080201445e18c8b0c2614d43348a2517721d4e6988e38865301445e18bc10fca06341b58753173a1c1c90e83288ea72edc35880510ea62f0a427c0511786239c92386b1170a2edc4278b9d0ea73e748c58b4f17721d4c4fb8c952135213e9238b8500a22f0c5e087e5031a0e641a287070653213c44b8da30f3a0ca2427cbc31782))) (q (q (ReplayFast.packedGroup 6 0x14426380150b7a170c01284b5093a0224478866b1e3601fc3388661014e4664742841f04aa094c29488ad0e721cec57a8b35155a30145ae8b7917262f54021844f091a0304b3884ad1baa3fd42d1907518d1095608f841500a2466433888f10cd63c6c12a452984a6231c2a4898f2c3628c4519834706aa17e420c897113262d2c5ca8b8715122c445c680430ad638ec29480b4883f01fc5f28be126ce2e241a38990882b03dc08f84c5098e005417985c3096a12743358671082a327404488f11e363a145f68c2117b62d8c6148c2f28362dfc463854911c228cc1918b99132656748e6441587ea46cca658ef100fe35cc468878f17da0c1e29a938a823f047c0288bb10cc219ac338849d0112047c2eb83070e624d144788f1b00fe029c1a6870f082a2a4a183c05110ae23c478d80a713be27fc51585cb0da235fc183934521b2172c398807f0a921e4c31f876f0ada33ac6b781af1286107c4998bb10a920d3412f8a2f008910566bf86d10b95047e3359345093a022407b848711e23c6c03f86710cc2029c378811f18062f945ad8ba90f3a238c29a80ef069a10544d889ff14be33ec1d585cb17220f6c3688cf916ee18540558ef1271240ea20acbe500fe3454549932721de1ac4610925b1721047e053866b0ce201fc4788f1b093a022437893450cc21e4c39887170b961b4408f834d12c635cc4f2841511c6241459496bf17c1258e24e8089014e1984335867111e23c6c03f86f10f261c5c2e586d11456387ca9b411f8e6201fc5d08ba5169a14d42a488e30c7e258c4ef8a2b0ad215aca9b811f10b64e7a4b1c5350e6235cc68a89e503e64c9c90e8a4917611c5e398866b268a01fc33089ff140635cc4f18c810e1e2e8429a85492a6e15a442d87588e1f281c4dc89ff093a0224478866b1e3601fc33880a7069a279454988e312c62d5c1778bce8de34d1492f8c1d175a1bc4398834d2ce9127607b88f10cd63c6c33881e90982130c25f82f3002a24144068839093a2fe460e86f11d5654da24ec55d03d23bc407b84c3098200541798905107220342ea8025097e12bc478866b1e3601fc3388661014e1c3c38b820126521f8c69c81eb0e521ac4b56877317ca2e843cb849c8ee714d43ce95fd122603345ad471780fe2fb4610938924451c3e335934517e22f7c5fb8bf517462ff43cb820126522e2c3f18345159d1bc6a418bf886632f945f38797189503de33586710cc2156c52e80f703d2241c53689092c621b4417986f1061a0cc4387820127411c3e4788f1b12121b442e58a03190227fc68a897127ce01fc053936f201214d4877433186be0cc493f430796ba453c5d540f781ee215c0448a5d0ab623c43358f1b00fe19840538a610ee6231c183941b1852302c5158a31003e15244b88347069a18fc5cc89fd17610c1e52e877314c203dc42b855b0cd619c44838909101a1b44179870f0e2e0c1c18888e70fc629ecafe93e694f7215c5a18e7b063529d65c9873922ed1dce53080f7011229742ad88f10cd63c6c03f86710cc230845f28b5b120e242436882f30e1e0c4447387e30ee62ea45a18b91019a3bc4410c79d273d1dce0128ef1125518de46588b1221626e429f8efc81ef03dc31b8a61183918de5f4855b184a297439c8793120e242440686d1278d03de2ad8051185203dc6a985d780a2308207bc051011229742ad802511e219ac78d807f0ce2198405388c70e72175c1cc86370ee60f3c1f583f117b62e641a395d1089e268c4ee837904121e6c3b2807f0ada03da104cb57019a2f8207bc739118e2524640882112de25c467590d913ca15246e8820922161b5c04e80f68ee71d9452e866b0ce2156c01285d70c6e099402888f11e360a445a1835718f64ecc8b44637a36601445bf45d78e72231c02888f11e3601fc33085d70ee625bc458863712e226e44668bb114ea453c5a44a7580a202244728d2b17b61224a1c4773811248741a6826116d118de463876512de25c42e586d112162034468878f2c35175e39c88c70eca014404488f11e3601fc2eb863704760d344b7894912e232042e586d112162034468878f26d518de0288bb08baf1ce4463876511e23c6c03f83cf0bae0ff490e896f129222c44b88c811372172c368890b101a2ec4463823b0c6e1dca2ebc2650eca175a539c23b070529b6783830094bb156c3358bf714c22fd439c867116aa2f7c4788f1b0cc22ff4028890917f20bcc387879714ba239c5c587e314cb03349cf4a61a53a0c0252ec66b14ba2fe40288bfc94bb4a742ad866b17ee2f7c01288f11e3601fc5fa873917fa0804483831119162d0c50e934514a2252a0f4c53903d20bca529c66b1a0d28563d48cde941f38f44a8ce730e31248e33f84268413010c515820892371bbc8a4476f8ede0bf43b546559e0e346c32a48fd91920d1420e8e2891f7230c79148979bf204341e187450f19224e3d382510f150efe45a83be909f25943c5475d8aae05aa3a9c4b10966005236eccb1182d11ce23985030a02078419c806c8d330bcc48542d988c20d648dc83e50952048c1e285a5088e0c2410282d9124516962d281bd0d991696a4d81bd0031167e49a8b3b043e1d72296ceef0789015e02b85a50b3e14b480895ae8c2702245e246038cda30fa1dbc82719d10b463d391b684e31b6c24c88fa83e3) (ReplayFast.packedGroup 6 0x1cc401d88d3079e13cc2a385490a86315c5928a9d12da27941c189bf1362561a279c44f117a1cc42798c5716aa279447e89b12a6113ce05384f311c610fc5ab44f3917a59b477044b794122e7c5a888c912de25c48a78bcc86d3242c9ee86a484bf22f401d88d3079e233c12a831b045a0eec04480a70f5e014427984b7093a1bb411786571afe14fc1b48b6d17aa097c5cf4369917a113c1b489b11f090da61ce8a9311920da225bc0a707760224279803b11a60f3c45085ff0c0a12dc50b84872c2636245d08861179513ce5d28b731a762f3a25bd47f179a2e8c4308b70893b1cc43d780510af10c6e18d83bb920e241426082f2845b07a4116831b84aa4872116c22d04ab443c1619607002908b601d822d19ae095413281e901124df40538b83174a2eac5d6831b1ede18145cf914d189d095601d88cf11a61ea41e78b691a0e3e745b6825516e2424c11783ba84ab07a40448b67089e18bc2c8422d807608b446788d30f522d9c1e7937d0076233c3d48b790e66335c5bd87e5014e2dcc5668b0d150a1e3c46981e90112009445e912916e2232c302894b2076287429585330eb62a3410b8f8f04aa121c94e869884ab232c45889c301fe4f8c5a4840916d908b61168255063707a4044937d0076335c8948bf717f2443c1618ca5002a46245e64255a2522e2a116c8cb26fa00ec053822d17262e344678cd70f1e53445678b88845b232c3178265073207a4044937d004a00ec05388f1117a0954028890511a60bcc8c4840d063608b43588f1b21862f9c5ea85350cc62bbc68e932684ab232c9be80250076029c4678cd70f1e4e2460586052a3204ea08fc4b705e6241207bc4b709720054179803b0bde13cc46940c1804a238c2ae818c8077095408f803b018206b407b84c507d6451212ac66b0ce203dc243849d011200ec9be8025018234fc08f822b248e1f8c0d688f11e3601fc330814104aa1ae20a0cd95014e0c1c5f88bf7174629445b88bf90a6a010c64583db143a28945138cb719ce34c420c8927264e15bc35888eb188e11340a08427085e19fc42f91ae860f36540538307174a2c5456a8bab175a2da429a81f300861ccc4898a25144e032c0618d310832264c9938e0b0d621acc0148c47012e169c0a04307869a232c07783070e662de429a83db20ba447a183c8cb2d1908ae4788f1b00fe2f9c3008bdf16a62e845b78733069a0f6c07f411f807603dc11584b705e612e408f422b807603040d68d3f26fa23c43358f1b0ce2198411583eb06ae115c57980bf1b2a01fc5f6904913ee3254a8c8306845700ec9be80c1035a4e24b2f8d3f1b2a009424e80f711e219ac78d86710cc24f74220853f0b5e1cbc45988b50e8e1d1411585cb1b56441c90a8bed017a02fc9c48d95273d172e3798903109d08ae45a872f1a7e02244788f1b00fe198405388cd0eea3b0c48280bf0da24e7c115892b174116be330866b0ce203dc24e803b018234fc220853f27ba172c31b86f30b5d18de9ee84c912ca21243c645af81ee06e4466803b018234fc9be86710cd6029c2d78615016116be45b889b0b5e1ca4a0692f90a4902c645c8af31c4a02c496891a68c2b0d6c84b45cba7ba029c26b80830b961e244e08ff1212d172e29f8440818300ec07b80c1098a131c179811f81f60052060c49d243a00ec9be8025011203dc24388f10cd63c6c03f86710cc2029c060872f0c2a047c5d18ba11706313c29a8d5503fa050422790ec823f4874012808900fe172c6aa826f028203fc5f88bdf023e2fda30ac67104aa17e65af805116c5030601d937d004a127404480f7090e23c43358f1b00fe19c406088330f4a37fc3c383cf046217e45a68b551506232c7a645f9818201445d880f7007603043d288330f0e0c3c3c2853f1bfe0f3c028849d243a4df4012848711e219ac78d807f0ce219842e58d5510ce13242fc848723ee456c5fe45f9971641a407786368183127490e803b26fa009407b848711e219ac78d867101822bdc5388255189e172e2e583db07aa2d9a2e5c67900fe4654a9140ff9196470a060c49d243a00ec9be802501ee23c43358f1b00fe19c433083cf119a030412a80ff17be2fdc5c59031019a1f9441040ff8cc200941e788cd01fe022212ac03b26fa1274478866b1e3619c40538a8316ba1e743f2822a81ff01fc4788f1b243a030412a8ba1298a2eac5c180cd0a6a1ccc07f4255a43a121c4788f1b00fe232c077911f0c6e26c44db9069073a25c4561863f0da214fc07d8e8d097205042278ce081832fe45af8bad184a03bc39986368077127404488f10cd63c6c03f86710cc203045ef8b5517ea315c01d934504aa2e2c294c0cd083f1cc429a84159a6613aa12ac66b0182127401d8a51268a022462b8bf517be029c5f88bfd00a2491c5fc8da50fc6193201dc66b01822ff4330866b00fe23c478d80f7090e127404480c1014e2fc45ef867116aa12d45e685c317ee047cb5e80510075047e62b8ae5153a2c945c595b9019a113c3e089a31356339c4eb8d3127c6109431386290cfa19fc15182a721a1030624e808901ee23c43358f1b00fe19c433080a7023e12d42e184c5004a0bcc20a8051120a203406083f511a23fac3c7831b083e1ac412a94d12d59095677883472c36306c60e87e50ee5030607b811f098a0bcc20a8905101a)) (q (ReplayFast.packedGroup 6 0x2e04295803f0f1e3d5c5f790a50dce322c5128a270832264c4938533000619ac5b29131073e010c334820117ba15ac4898089012e10bc29f80bf0422113421f92c08a6700fc8528bb318561ccc61887e5004a194c6e582010a65159633382848abb199c505455b8076305a299c13b173514ae60b803b29ca30a2279d48f184512de22b9320894f5a1c610449d8bb21f8221fc66b0c2248bc32d86ef227d04f65d38c191eae313203dc7431db6226c09e858d0aae01ec965438d90561f6a1b4c8d9102246ba19fc4b507de078c1c6850305c20cfc8a39606864f11dc145838e860346241804307900a359473c42c586ae161a0c3c80d10c63e8c3c64177920a241c2608a04822f00f404440f7970e103407b8b8316ce558c0bb8117171505de5a58b8917062e1c33380ef1196010c2fe807f02ee2e6c0c382c514162e3401e808911ba3824afc89b5136e26cc397894112e229a431f88f90a7e20343c6878504621e3c3d280b517290b164878dff172905de01d8b8e81ef2d9c5c18b91081a2d2c5c38177171603dc3358b8e81ef235407b87ae822f103469e8b8e81ef01445cc40038cd6352c00140e19d3230f415f82c51ef903063bf8a3e80073fec05d811b0cd618bc01d822f1a1a1e3c0608f9d11a6522c89583cf01c2000c03f80f70112487482988dd022e2e1c5b38ad116222e0c4878323118a26ec40f89bd293a148c2268ae7084e273c4e589b31a1621d42538eb51ada4eaa08bc08911ba00ec829807f0f1e045c54a8add16da2e7c5e588c513920c1c226852318fe2f5434d90c2860f14d410e88dd1e92269476c918f0fe21f9443287370e6a26a44d189bf12823154213842504e621d40518fb6822f01fc487844f1392227c4628d9116d103de3359329007a4c8c020943d0aae195c7cb8116800719ac46983cf22563e741178ffb00762f745cd8b81043a2fbc00189bf01ee40e451389ad24122bbc2268bc90a4631fc9949323287a23ac2ab85b90cae045e29286eb0b2503de01d8bb3068a2d1455e8b0517ba1f8c3f887ef26520224829844f11ce269435d88a50e6e1cd498f8c0c818300ec61b8ffb1a1a03043d48bdb007608bc07b8307176212545cc93a3274a1e3c05d866b022e48bc32c853f164603940828ded136a26cc6408a6922da30a470995f70e92154c00a82bd0fc2203478e411780764e8c05d866b0da255dc08b8a68860f19ac48d895b0dd6286a08bcd5d13662f6c9ef8c2114ee14fc32d860301ca2ec434e8dec81ef00ec6868ffb01821ea45cc93a5045e02ec0449431186e2f6c55c8b4127be308438a945f14d2299c29f85470a8626cc6ae89bd0c0639e4ac38bb0818334343d7813727a600ec9d28327007634343d78137045e19ac07093a5186e2e645ed8bb1287a155c32b865b0da21b8c0728aa700c900ee06080f710920bcc08b8cb100760e7c42381ad0d4a242207bc1170076234c20088cf1a9a0e7c07b80c10f5e014441d8839105a21ec17980151de21cac0dc8a6d0af1045e060803b022e20cc424884714c20bcc00a822b810a159208bc0c10076233c08b8909062608ac41c887b10aa0052115c03b11a6233c060948b0f5e101c35280850dfd045e01d88d3119e03dc06086d10de60bcc481884510760c44a4587af07ea045c2e9822b17222e2c5a5866714e908ae01d88d3119e1ebc20383f529163bc4012878f01ee030440680a727ce0c1c0448535045622f49a287592076287466583451e6e54dc5d1431b80320c12183d3e700fe4d147788411243a1bc44a48c95190242549b7844f19165412115c7e326524e22105c4790fd10506189943481ef00ec0608d0d01ee1bb40a08849108e48ecaa38014828300ec0608d0d01ee234c37687af080208bc90640f78dda20ec41c887b002a1cac0dc899e818344a407b803b1a9a05045d880a7007603dc6a68141174a03045d18cb1169a199c56388d308020eec0448051248e241c55987e3090e01fc1838ba0828303dc01d88d30802233c6a68cb1073e0eec04480a70636082c9be81ad06d21b440a08bcf16a22f345ea86670c0a1ccc03f8e4282830eec01d80f7073e32c46a688cf11a6100418d820b26fa00940d680890912174c21f8b5517f22ff45fb87e500fe08ac3348140887f03dc65885d307760224244803b1a9a0e7c46788d30802029c18d820b035a0da4368937d004a0d343c788cb093a491c3f1822b087e2a0c306449d887e2d8a18dc7650939097e302807f01fd08b63988f4c81ef08b407b825f22522fd212fc22d01ee097c5e982551752029c601803b119e0eec044860506361eaca45836916b61b4421f431b845a03dc01d820b119d097e11680f70076233c46984070417175c3d740f78076234c4678255063608b41dd8089014e1cc412f914d080e1ebc02880f727a6156c50b802504162ec49a28bfd0e62338c275894912e232042a48a2f24b22d22105cb831696082c5b3425f8e6200ec46983cf119e09541dd8089014e097c5c68b83170e030446484b700a21eac9e98b6729de29cc29f85490bf629345c544b7970e09545c180a7171a08b41dd80890076522c5a583690da21bb45c58605087d097e01d88cf04aa0c6c11683bb014e097c3d5948b06d21b443768ea9268a22f43988089014e12dc5d28b4d1746030433390fc896f1cc445e84b7117a) (q (ReplayFast.packedGroup 6 0x30ac3998c31214a303403f8187004a1b9c4058d0127ee322c50e8a25196e358469891af264e0cac33d8b65265e0334b5e8b9a830f0c640c380990076091402c880d02b61d3c19580470606096c5d996bd071244c2181ccf90605096e1cc80990076061c61b8319004a096c100865284b7061c04c803b06322ffc465815b0e9e30ac012906504330d1432141fb920a0864483409983f6203402c824506323d5c1cd8c17014e00944828907090e071c38280870bba0264383878b0e5e1d1c100825b0ba22fcc5d38c01171e16445ac439b901a01641228f57120a241c26281c711a200541dc85dd0f150e266b38a1504a20fd46dc88b5078a0b7c88141fb80b234640fd437d8bba24120fdc05903f633e45c741fb80b20dfc1b58d95063207ec0128f5717e6029c2d74319848a01644068d0d1eae233c482890705860e8c324884e848b061c0fd857909e507ee0c385cb1861061e3fc8389048a0c645fc8c2f007e061c36a88f1044e181435c837d175a03bc31e8a071372511402c88d107360f3c5bd8fcb00862f0c0fd8201019a41921cdcd2b1aaa21aa1c4c059082d0df602c96bd11e201641be8d0d1ead0df64789065048a016405d88d107ea2bea19ec6d1245d0916408824518510c7e4618a3519fe0e82122c8f100b209141958f56848b23c4769803f030e1fe42ff82452066243c408944500b2009446888cf0cc20c645fb86d5063e099469f88090736419218fcbf7079e548c10083eb02150c6602c88cf11e219ac7ab424590225114478805911a233e41bf8d55081241945d58b791da634a43fc4059848a016213ac37d05090916295803f067a061c2ff87f8830f301c4088c0480b30cf43fc88f104ea061c1c4906508ba01641df8b5c80b30cf43fc8275030e14ac478838920ca08040448353069a22b4a22853500fe1ea43b2803f0f1e0094408882515622ce435c8c0716f62eb4334804307d64c3c00584770b2e40cc1f184ad08be262c4ef831913da27bc02c897f048a0c7a22fcd731a2a4bf43af4389867a1fe413a8187068e0e2404443bf867a23c4a2285350f522de461288ad04ea14ac3c780250cd249b40219065040202241a68bab07d64c3c22684772066513c48783e30646138c4e789cd13c24c2c42d856e84eb0cf447894450f52231411388c310222fdc5bc8bab026e3b4c9369065031e30420c3c33d0ff201fc47894450f5214ac01f8025077e419422e845f184a2bd45568b35180a2de45ae85350cd2061c6b98d1513ca086c31487350e6e030c48c862301961acc49c4187867a51143d48b7908ba2d7402186690a6a14ac01f8c05184a1e3c40680251316277c2b7856b10c6216c29f903d0e5e503c0c3823107b60f8c13a8bab2066084423b8e2288bf0cf43fc807f288a1ea4295803f0f1e0094408873315622ce435c8c0716f6279481e8669008614d44ef87ed0fd6104c18c86b521a5117619e88f119623d5a1dfc33d0ff201fca2287a906d60efc4088b7924da2d741c4833d102251143d48025293a194448786711f3640ca1c4c33d288a1ea43fc83bf10222de49368b5d0a5600fc1c484091e26119c4698d390ce245aa1c4c33d288a1ea43fc83bf10222de4478926d16ba40cc1c480031ead0efe05d8a9a87130dac19e94450f520e2405d8a7087130dac19e87f900fe23c4a2287a90a5600fc0128811121e2bd45568b35180a2fdc5bc86d507ba317ca918bab1f3a3d5a1c2c03b007e4ffa19ec4b7067a00ec6508c12867b203425b890508be28148c4803b17a214ac40684b7120e241422f8a05231205dc1df82c30ba60cf431b88b51eea00fc3d4808900761e3c6008385017e4a0c55b844d1826395c5ba869516b22e9c81b9073144a289c20c89272026217c2174385901a12dc483890508be28148c48177077e0b0c2e9833d0c6e22d47ba87a9011200ec3c7838518260e241c5c5ff17c50e2672b803b0d2a161a1c2c52b101a12dc483890508be28148c48177077e0b0c2e9833d0c6e22d47ba8c3d061e503c3d48e570b4e420c243803b007e1e3c46683850cb64a0c34a80e5156e11341c5838918260c8c42e8d89273e2dba1c5ce5700761a540db8be30bfe0e2c35c80430a6a04c21c5ce5700761a5442c903712250e262719163139d0cf62ab864f0eee0cf21c2c8cd07160e241c2845d011622e43bb865a8ba7203425b890508be28148c481770f5200ec2e58b8f011200ec5ba8c11194a2f422e5c03b1825117e25b803b182612dc01d880d0a560b0c4828705077e00fc22f820127fe1c1a22fc78f0a5612dc1df87a90076117c01f80250b5f30045ba8c11174e2e3c30287e50e66232c09d4591917a18141ea834501fd117e01d8bf2877f203425b82c3120e241401d878f2c0e12d425f8a05002a02242ee845f01760fdc7dd8f1b0af21ea46fc83bf0b0f2dd46088bd117c640dc3f28733194a244c9908b8e81db03b40d945798076328222fc52b101a2414b038907097e281425a845e8a6732945c7445f807600fc3398d4d08bd12de295803f0f1e30c461584f30f521f9439985331eae3e745b28bef214a1b9c898866907d60d5c6a689130cd612da193c35719b60c9c2598f348a673d5c618857910be13cc3d48b81185614ac3c78bef0dce14cc6458003144a2d9420c8669202515e65d98c2b186213cc39987e50f52) (ReplayFast.packedGroup 6 0x147fc8b4100a22ce44098799218a29046858a451aba263451088c104ca1cc473c892504622c5410a8b111e5622f47678d7b07ba2c643f18f13163908561008b431632121c46e88f8826b01bc038804d00e6012c0278ff90122024c01d8b4510260e6c07e8b2881ab01bc038804d00e6012c02780051ff2024404683d3226d001659e80d51622194c0268073009e01c4025806f000a319c378868509d22ce206ac29f06860134039804f00e2012c037800518ce0244049835906ae1cf458a80d5167a100c6ff807f16422ce40c387a31cae1f94592886d119617f4399827a81ab2cf434c8b09009a01cc0278071009601bc0028c670122024c42b818701aa2c743f281350f4621b209ac29f06b22c641ab8b151612226c52289b305de2c945968557087d03560028857030e0a7c44d850b06d6194c0268073009e01c4025806f18ce2b04048808d011e29e40498cf9073e1e3c33087e50cfe21b410a8a451442257464581350266035404e894e8ca70a7c3298b1106ae2c5433e83db161119f614f865316220d5c58a83d7163a2cf41e78dff167200140128343009a01cc0278071009601bc633807f16421e8c7fd8b250e661f9429a88cb28d1194e59e83cf009a01cc0278071009601bc0028c6711a237fc59c81870fca194a14fcb3d000a0a7c108867d0cfe1bc63cf86988cff0134039804f00e2012c0378c670122024c823898d148a2d040288b39030e1f94436467d809a01cc0278071009601bc0028c670e660a7c10880910126355c3c787a51672061c3f2886d148a28846648b20853f0a7c59e44e996562614426429f809a01cc0278071009601bc0028c671682014459c87e5000a2d040288187167213a45888091011a023c0498653165a233c468832b0cc20f3c5908b090f46033414f4653809a01cc0278071009601bc0028c670122024c3c7886d218e2132274c65316122d0459e86f1000a014410086a516722c6458e867f07c6292c493959b09d219f2378c68516722d043528b1d0dcf243c31b46a588ee548234ccb390d0b01445a0467f809a01cc0278071009601bc6338857030e024404987e510dd194e59e8cb1165913a6226847709d22c72002c0051681194679985a4800b194c59c80050cfe2c7448782798c6e2cf2002c651167a355c59e867f163a194c59c879f0d0a0014274844d0d3100163288743012202344e789d1131a291c13c800521891a661008b190122023c04988e90fc621cc5228a4b131a249c82384e7042219f6244867c8d0b194433f8b1d0ca62ce43cf874304ca02440498b111e56262c4a0898d073a27445228aef09d221cc8628b19089a1f8c406940511da1e143ec8c771ced19fe2e48b2c8ca7014459e465184ca19445a08b3d165a17245598b1d04a63e7490b8b108ca319443298b408cfb388c58a465395662cb2328c265167a1e9459c878f0e863cac4c68a4516822cb42e48523163a194401d890f02b519460488093218a21cc40687e30fb6239c326c2db149d105e47488eb0fc62c843588d70853f21b467e813484c31d0c2ab878d0cae25f432d41a78e861e3497583c8830330dc9e58f1c82b72fbc60c81810dce056c3d481a7079e100420588cf080e0fd45cd8b650cd62f745d9834517fe43b42278260834f060457b815b9832069c5ff866b053e056c4698bef18320604200840b07ea2e6c5b28771186d069e0d38c23118e2fbc33180fd214a01fc60c815b186e0104559948b17922e6c5b28fa70a510a7e6f9818084c3105c5e44207880e0cec3d58d3504c20a7c0ff82068c9319b49bb460d8f361ce43064643821a02f2180c301023e211cb25463f95fa2ad4622411f823e241a31ecbe90f821ae231bcb450c5b00ec596460d8a92207466941098e860422300d5f111cd175e08383cd1aee09642eb80148bc7530ca5483c68baf19b461e891a8b4f1d0c33588d31172169c1da855720d5174e75a8cab012d172e5b98b8d000e2eea27fc75309fd0efe00d874b077d169e0b588b88b3703bc50544d391ee134c47c41179b96161c5f68bdb16c61a745d88bfd11f203bc3328a691a9226cc60582ef022d1646aca8829092e1e022c3caa7007a50c22bccbfd16c619946b190ee89a7134c9c1456f99122f8a295cb7b16be2eb47248bf889e7397445c44b7860a22e222ecfa70705108e3d28a3c85570aac60b423387ba08ca155c051285508ce44f89a4830330640c08c31034f014461b418190ae056c3da8b810f46012455e8b05186e01042e48523156602245ee844d17360c8c10e88bd07ba2bbc4d489a3073a32544a08c5519ce273426c809704e62d947ce867100062ecc8298dcb17fe18b4119823709c2039407981cb02a22444004819b12e6267424081a7058e0604155842281630fac1ab84570161105e61b80510082056a1dfc7db0fbe176c2c743a198fa2ff21cdc95110e10e262218319897a12ec00a425ba86e0052122c5e3181d0866342954282b7056c5f741e787fa11dc280850903723fcc0f3415b9832056c61b8c0d214a09143c78c2b1862061c01287e50e66096c5cd830316ca3e740018bb31b960862181c66914c9096e3c78c2b004a080404487330fca01fc5a28abd160a322c29a9235143a28944898cb71a6232ec8d7862305460a9c2cd85770d6a24d448880c319622d92122cd0d17fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80460b427786b6305415582031172029c0ff82231d1e09dc66e86471a9909de15580a7029202245d38731119209da0a4c02504fe052213bcc1700fe17ec3b2821100a224ec1c388e90fc636545d3834d209d09b65e28bd916fa556c5d74245aa7e252c121d4791789083605393fe840f1344146414982922f1a01acd1b006902d623b917d005e00e628482e322f900de37586ef002900ce0198afc806b587c00a4033840e2b94019803915c2198c01a8ac90a6a2bb401d8b051186091450189e30ad61e843ce8acd15c62be201ac035079e046c023820704862bc401b8ad107be0f841ea8add159a2b543d48251041900de5708535006a0f3c1038ae50cc617f403f824315e200cc01c80b4806b081c5728ae10cc617f403f824315e200cc01a8039006e2b7429a8131019a2b441fe80b59bfe2be43ce856b13be27746b090d9145e227c22f8ad4806f046c1038ae515c2198c2fe824315e200cc01a80390a6a04c40668ad1006e2b343d48ca31a222be4339879d007615ac58289dd11863584122403795c214d41038ae50cc601fc1218af1006e00cc01c87a10ad6277c4f38d151326145c05a91cb15f1081e1218af1006e00cc01c8207159209b456e8277159a1e841f18ae10cd214d42b589e7132602d45768cd915f109de13682071592090c5788037006600d469f845502222b4456a81fd15c20d143348535019a2564450813084db090c5788d55159a09b43358aec84db1e841038ac9073e2b441f090db131635cc57082698cd20334555420784862bc401b8033006a04dc3378e5715aa2b441a28147159a0f4c3d090db043a262c65f8d73113e081a121cafd04862304582803b15d9090e57e826d0e622bf41348ae5006e00ccac78a2b146635cc4c9827705de2b3412190db26660f8456e8cf515910bbe13b958f146626e4518841915fa0bbc1e783f513e50bbe57e803300720bba13bd58f1462106457e803300722b4413b840105df234c5708661200d09de57e8ad12b1e28ac6b98a3304d22b943b28acd04ee2b541648211040d09de1348ae515fa395c56489b9132600dc019803507b60eb41d78277069a08440448e2f15ba02d424a8af90caa2c12164ce572d4d0b06375895a84f30fcc3bf427598c60afc241426995fa09a4136c79115f201445804269918e00dc01c89db146225c457082458c5e198c88e424384861d943d742438e621e3c3d58acd043a081e6648ae083f709145c740c98592133c18980c88293238c605413597a2304c5ba927b0169045615f82b702e2059c2c1806c8123020c04283891f4101ce03987f511d220ac3fa87430fb232a448f40738fea23a40288beb0a6a307c39887f519a22e5c03f885708ce2f146ce8347011e17fc471811500e602449da833b12962df450e8e58822b247c2d88fa4812300140288467178a215c48f8d9d011e238c5f585ff0fea33445cb83470b2e113460f87930a6a1cc403f87b5156a2bf4039888d186a4ed4406965d129622c45158a1d13860edc3b5876d2736150c0f7821f1f1e10ac842842680e711e448f84670fea20b4a7e8ca9058101c648785fd00fe199407783d9022a44944f489ff140e280445488ad068a0d3c1a889c51ae634544ec89b914d2188c36583af120200dc0388073011e00f45cb8c152d0230b2047cc0700a23022039c00505fa00dc34485c70b32143448c891513d6250c4c0857b039a20743db8275048609a4136875a80e313544788c33182e4e94b10803d035a302c6108689104e20742cc850d1f1901be0a48206809f134c01e8de4809b1ea4025c83d0e861e141be81fa800b2d0459e805116720014592827900de01c402680730096013c0488ff90f2e04d4596400584f201bc038804d00e6012c02780911ff22cf40028b0d011e0e1458e82ef0802102c1fa8b1116122c5446483451682014459c807f164203f43c880cd1652214458c8b2d00824ca463387e3159d0bbe1778b3c870b00145868b3d080e0bbe469866b165909e659e8005161a2d040288b390dce2c742038b2d04f234f4592427980de01c402680730096013c0488ff9167a2d040288b390dce2c7413c8b45165a172463387390f2e204c0bc8b29125e2c8213cc005161a2cf45a0805116721b9c58e840701222344469878f0cc209e45888477070a185c20b89df0ad909e60028b0d167a2d040288b390dce2c7420388d100de01c402680730096013c0488ff90e62119458c88d30cc21e3c0bc8b2904f219bc30b8b211612319c14fc5ff04f71f94181427991c601bc038804d00e6012c02780911ff21cc4592856d118e181420c84ea81232d040488279167a001458680511aaa2ce44878b1c812300145868b3d15ee09e40028b0d167a1ea4048808f079e1004205840707ea2c445848b1d162a12541a284e7139e26cc02f8b251a1a2cb210ac07d00d9035623b8d75074d00160028b3c81270d7c948408d86ae11dc9b040058c6e2d040288b39042a18b45a28b41000a0144132808d1622035458a87af06fd023613d866100de01c402680730096013c0028ff911822d040468093165a17241d98c670c1a2c9213dcd07162a03541cf8b1081ab001407e8b2911b601bc038804d00e6012c0278ff911822c842ff807f1682014459c8799068a03548bc898a842b2c74373806f00e20134039804b009e) (ReplayFast.packedGroup 6 0x2dcc6058523180a4e1c7e48565017e2f3c9988ba4811f302c1b3844d05c60224600805916e6023c23b85c9171a1b84602821d109a289c4d68ed9079e0f84469867116ad0d9e22682e3011230040ad805916e62f3c1b385b9174a2314605808f121e10bc40f89cf180a269c5598aef171916e62268c0b0ac70b8c0ad8367179e0224600805916e6023c0288f9d0646243c5ab83e309c6273c4e889a7148e2bbc5c68ab3180a061cabd41ad87d606b4658916885c70b8c605412387e2048c254865125fd11861ac83fd08c238bca5c8562887b01643d08b7285c730040ad805916e6023c0288201265201045c68be1180a08744268a27135a10f45e791d708ce16d452784a905c62e942e3897b16ad10f6487843c8a17056c0128aa700823e1a225c81906f910f642b805916e630140c38df6860301441fe8477016a496c0cc916a80b3300418087a900b22f3c5f0803b11a2233cb63866b02b634ac1fa8b5717e22e345d2853521de0d1431243019802300c21e8059179e302c028808f17c200ec180948b02b6234c5ab88c1121e204c1fa840127062e3447c877114d247fc602443d9816023c5f08c01007619ac0ad8bf11026142a02ccc0b00a2023c5f0844b0d62101c46988d11f4a2bdc602805918061f94afe843d17e1112e5f08c0108962a7c5ab444b8b722e342008c0b1802234446980ab089516e6066900113ee27ec64a89ad0b722f3c1ef8c0b011e322c6028c010082148c044844d068e3f3a2dccc0b019a40044fb8c9511ca301c6458c050b923002194c08f18150c6e01d8051096a363c683890723be281432583110d250c06012803b00823e1c0ad40a981520c0460a40a991d623a43f1870f015212bc25a82432a7e307c6138739014e302446f8c39207a2faa054cc27185a307c4078739014e302446f85b90fc62ad460a8a4f0d8a267c16382dd242230e403f8beb1d522fec18d81e30e260ca45b094811b1e2ebc05486d71c850c6e053952f0886212c18d470f8b9230522d5c5ab24ca241a383c3db0fcd15961ed84f71b924012193c549102d0a3e3ff88ee82730a94151813883cf01441f5808d03ce0a3c193405f81de26cc500805f0aca2f3a04ac09516c5044e1b081128e0b00ec47f80511db91bfe45e8b868df7088ca0f46f38462251a378c55b27491b9e45e8b948dc322f45c646cb979a2dc440f8bf68d6f1c1400a941912111a663ce86b88d0b2dd43d18c128cff092c87a467d82d60ef405e44c5898a1da2333c1871fc90606610956b0301015e46083c9078e08c402b466596fa59445d74655abee19622aec0ef17a212542ae465382b63e0c155891d0c8f29a450086ae8bf31cc45fa4057890e015a2e3c40903c656b401c45c1870a0a321d7c79b069e2d4424a85c70bf10d3e3cd85c080e30f64077849511b61b541428a0b224a27fc5038a01115a0d3c6b98d15137229a403886cb075e240435986b50ece088629a8cc90eb20b4c110463f82b6125433185c522b62d5c35c890f01a518de1208e788a172a84285462d954e4e941d08e928c1b0bf414645c7921e204c11d83d70a9228b22e0c549047603bc33383db145e43e450388ad22ad015ea2b8c58800b001431f40338066001402b459f800a167a2d8c033000a1b8224dc033000a126a09cc005006604e22ccc0050df509060198005048115ee0028b3a859b00cc00282cc8adb00cc002910c8ad700140198c5e844300141104451806611422a2c03310d114360029340863b00cc002831c8a170014b2944e980664c92269c0050d6d133e00280332bdd02a600280330151120e01980051f1d1176019800522b1115601980051d0d04be0028033025d10fe002803315a510ae01980051f5d00a601980050051106600280331b4d105e0198ffc881700cc6b443bf8066001484243b7806600144aa4009806600221d6c03312290e6e00280331fb90e1e0198918870b00cc488437d80660014621435b806600144a142fd800a00cc49f40758066001403a42ef800a24e2175c00518c90a36002893484ff00cc0028dc684ef10240a9420397da546466341eba34a16ac1df409784ee30cc1018277012e0894527925b051a544c37688e71d4e201c69c866d0b6607ac394426d983e1cc41364203812e080cb40827e84db09b460f420384ee080c1ad9513014e459a146d681012d044e1e48113078909fe6198277812e07fc111803b02b609dc13f80fd05de0bf41468bb117fa364c7548c2116fe0e845f6823b0e62198c17542fd807609fc72b866b11a635341e7838727462ec4158808917b601fc6108c0b16fe2fb411d87310bfe1172177c09704ee088c13f821105de395c33588d31a9a0f3c5d8807f18422dfc5b18bed0476010c29a818885df025c13b803b044609fc07e815b17fa3bc46c98c2118164f2c4978bec851b33745a18f9d022509fe01d815b00a2080407e8089051a3ae43d78d412d7a338c7b385c10a8a243c13f428d80a21ebc6864277812e00ec0ad8225044606b465893a504022acc5278089007e09dc33588d3070e23bc69c88070b66429a13bceb908ae170413f890f179e2db413b8b5084ff1ae45bd8c0704ef199c30286d51c91025e60b8277181e0d6c60a82ab040622e402880a7044608447478e57036e47745e88c13012e26148394097812e2d6213bcc1504ee)) (q (ReplayFast.packedGroup 6 0x6d40318a532181018e07e8029182e018c084802c80c7305c07e8029269630bc5f6853500fe156c61b8b7f00c60ecc03d8bdb1f9230a2031c0fd00524d2c61783eb06ae2fb429a807f17fa5094331806308ae2bcc05f862913ee32546458c290e8613ca031c55b186e2ff44618049182e00a41f5835701fa4d2c01e867129725144390874309e6095c1e2962b019100a6031812f00e22dfc3d080630cc2156c61b8bb1118a2fb429a807f16c60f6c0218d291732305c3358bfd284a1104077834f01d215040988c2101961c0407f808f07420a141b289ff140634544a085170d6600a4230809481ff2fb45b18bb100e22dfc1ed8063182e19aca1286610a6a010c5fe80ef0262032c2ad8c37118a0d3c61080e91a522e642c3807f157200f408b808928a60d9426a834d1f9603fc36f89b7081625844ba81d3026501c660b80710f52051c031866117622fb429a855b186e19ac0c48c0b005a00f43e88743011222e40d98d5517b506ce1a68b6317fa03bca1288c517da14d41ec8e09224a26c44db86d11a2a25c4b3b8cb3145e14f4b1d889a83132d8c5d88bfd01de156c61b828513fe345469f8cb280e3051c031866117622fb42ad8c37184203f43988793011e17fc60b866b17fa55ac1d080711d5a2394b43414780c604be3388c1680c7018c0978189028e2dfa0c4c12f00c6156c61b8bb1118a2fb429a858700fe2ae413287a1009206241b5834507a608740d981d1007a023c1048bdb0d3a088410b8c2f0de20c8c2b5871709da0e8436d86d908b2116c11789bb06fa35cc86682ea842f1e9451e8231042d088603f951921ca080a10bc21d07a60d142ad8c37118a161c03f912f136226d46b989e512824044a8c82730fc60c5c88042099f36018a0e8c189025e018c5d8808903a23e6c5ed41d1843a0f4c1a287a10ab630dc4628bed0a6a113c57789a5231e268ca8c89cf18aa3f448ea8c2f0462108a0d9c21d07a60d142ad8c37118a2fb403f88ab0bfe186c3af8c0b1362289c01e89ad01120dec5778fcb017e2f6c0728276831306cc031407580ea0742097c06317622fb429a855b0b0e01fc61b8c2101fa023c2ff818916fe04bc0d9cd4b173104be11d8731118a0f4c16a812e83132fb40c4866317fa305c0318ae3000506260318bb103122dfc0d98b9921c2530410441b397da156c07e808f0bfe30843988c37118a14d42c3807f15720d1434989e5192e252c5158c170d6628745718511185e087c10b8a770a86158a0c4cbed0ab603f404785ff18421cc40318c371762231429a858700fe099411d8d4b17324d441e982d480c72ec45f6853500fe156c5b186690ca22f6c34e83d90366308407e87310f26023c2ff822106a20ac4021823b0312018c25680290d66188c13589f70b425aba031c0630a862774665925885632fb429a8bb116c619a40d982b1173219445bf90e1041108865f685350cd20ac42ad80fd011e17fc61087930e620f6461b88c50b0e01fc55c869313ca325c4a580cb13621acc50e912f0e0e08f411042b18ab630dc4628bed019a0d14349420997da156c07e808f0bfe30843988bdb186e2ec4462858700fe2ae461786f1094e1af45348a6714d629bc51089f51aba25b43a68a47124e18dc857407197da156c04785ff17b62d8c3348c37118a14d403f862f0a920ebc36a857900e106ce5d88b630ca22f6c1ec855b0d3a2fb43348c37118a14d42c3807f15721d943708b990e02467461786f1090a2dfc52a83230e86045c04780eb178e3a640d9859b17f906ce1588c3d089a11ac10484e3101a14c2075c6690bfe010c1ec84ad118a0d3438a87170ba6154436d8271039a03ac0d98a6e8ba7231436c88190bce20c42e9875119811c5e40d8237110115462ff837d05fa0d6c2bd8cd5207a1cd420585510186172a38ac6d52249045e5b18b7f0086156c61b8bb1118a1c0424286f1185e2f6c1ec8bed0cd214d42c3807f157200f403d808917fa509408b95f90a1e0c7c074881b0e1f102c1be46e197622d8c5f68d2918da2dfa328d4c10ca11a4e2ad858717da01fc61080fd0e62023c251c5ff094519465f6839f16fe34a45cc464b88ba0a3203ac07512ed18967fb8c3f0da214fc7d988f68b9719a468b86288b8f28ac78e4309861244e20ffc1ff04b916ee4648e688a0717fc13541ab8356140a2dcc083098616ea2d2c5351a4640e22cec99706f915960c885a48ac7031c06785c0801300244c34553981e304c5ba888f27e114366378c0e887b154c764442f8c0a41dc4f243678b3a1432194c08f00763002171c8e91a7245aa13ac03b06020832104c74b04e9023e21e8329011e3004285815b085e0d9c4878c0b179e148c602873304120ecc1cf83fd0cc22f84754930e841330040478523180a10bc17180890a1601645b98b8d0dc20d1c42690c3144e26b4104866b1d51082602c8b73043a234c1e7840904120dea217c2e3011230040ad88c3118a2fc45d2866b085e2e346058d070ac6113c5e7442f82b6230c5f888c5174a063c600436786ce023c60087e5180a148c605436790ae0b8c600815b00b201fc2e5836719622d5a1b3c2e300b2056c42b807f0b9610bc5f88ea906cd10be171805902b6215c2e5808918022dcc33583b31a9a2f3c49b81871566302a1b3cbe10a6a19a403f808f05c60224600815b00b2) (ReplayFast.packedGroup 6 0x2545e980979182107a001c03b02b601443388cb100063e7405d8e9511a6372c1e78409015e023c2858097152a1bfc5cf8b6d170e2f341a2821d0c0a1b548618bd50a460104226808920a63b644d18d0b18aa252c48088751036206407a80f30e1d02be33888d3081232c402886bb007e00f463f88e7144631440ef87270e5a1b942fa409780a202ec01d815b121e522c33888d308120f3c7ce80031b960cac3c78e951962023c04b80412652061c03f87e32a5a5a9450785350daa17cc5bc40978076023c0ad890f1b960224829809716ce024c5c583231726148c015844d2355025e45e89c8812720445c3890f1bed01c665b894b0d020da2037c80d1a86061a031c5370d6638e202bca6713b229a44fa86b50c4e060c345402980521b740374029812601c45f6809717fa198c049806f00ae156c031808f0bfe00a461b8c2f182e04243388c211a0e18b204bc09300de51740018c16812700a45cc806f00925134049904d17fa305c5f68663005201bc1fb855b00c6023c29a807f186e19c404b88d70f4a1442049cb7f0f420124014806f07ee2fb42ad8063011e17fc29a807f186e2ae46178c170ce2024c09b8bfd0cc6025c866875f09b2086c39b8563201e18a41ee89f117b635840f182f50509025e2ff8a1d01822892049c06f182e00a43d78b0e80e3037c037c05717da156c031808f0bfe00a429a858700fe30dc55c8b63008e19a40388b99052249b4066862913e227dc4fd8ccb192a249c04a93df18421a4c28887310f26107c1a183490696084410f836f06da2f1c04982311cf2276c3b68c2f0a8620a403783ad059a2f6c4d081cd09320c94270409387ea0f1414d82950126121c3d5831717b61bc42714095a6360d84057407197da2d8c33480570ab6018c04785ff005214d403f8ab906ae0fac038934b263630bc60b8d9516fe010c04b821101d2294c5ed809507c612b44c58d731a2a117c81c84d90c521cdc2bd80c3070903a6014835700ae01c498d87430161025e014835700ae01c498d8b7f269636542ad8063011e305c61783eb17da2d8c33485ff0a6a161c03f8c371c464f649f491c5017e066cae0825918f618a42e5848713e227dc29f8d0b13c621f48098bfd0742230c946885f120101c62ad8063011e30dc5f68b630cd23084014807f0f260fac29a85ff0e62117c4ff8b1717fa063c60b405797da156c031808f0bfe00a429a807f186e30a4a8c8071178e0d7c02b8b7f0f4203a461080ff16c60a4433483eb05b2117c304916914ce11a459f8229294a025c8d440ff97da54642ad8063011e015c5bf87a101d2308461b93cb125e2ff49ef8049005201c45e3835f07ee19bc0838fef1f6a39ac70183c902a6121c25d8267032a07fc39081ad1c3503a602b8bed0ab6018c04785ff005203fc14880e9026e2ff207fc05716fe01c45e38c2900c600a45f6853500fe156c61b82d926964e32074cbed0cc600a41fb805716fe1e84024855b00c6023c2ff853500fe30dca268203182e287451286710183358469882850c1618a202bc02900e22f1c1af83f50182015c09585152566329c09f80ae80af030401483f500e22f1c1af95190ab6018c047858717da30dc61093cb0f2624bc5fe828901d219bc0838ff70da2015a074cc210f26156c61b93cb27be03045cc802907ea54645f68063011e17fc29a807f16c6011c33480cd060618a49c489f113ee1eac6658c9518b20e0428840c1805201c45e3887f07ea54645f6855b00c6023c2ff85350b0e01fc61b82d901d24f7c61093cb0f2624bc5fe80c116c619a422f8a2b14ce33dc62c853f046252949f484870446240461e833d182d03a601483f5269609443d48117008e0d02038d51900c62fb42ad8c3700e22dfc0748bfd074203fc69f8c2127961e4c9e34117805204bc09540ff97da03a45fe86630ab630dc4618063074201c45bf95191852023c2ff80290a6a01fc5cc81f52ba227fc4f88c1728b632cc338812a81d301c45bf841117da156c031808f0bfe00a403f8c3701d22e64144834701fe04dc3378c3f27be30849e58a930a7e1e4c2e340ff80522fb429a855b16c6044433480cd27be1a4a074c02900e22dfc1fa855b00c654645f6808f0bfe14d403f8c3725f64f7c61093cb0f2603045b1866901d2117c1118a2b14ce30f467b8c170a7e19ac529922f21c21bc4368889c81d30d5c1fa941f1c46066c71295c1234e24b2060c02907ea030460b4071805209943d08071042251341ab83eb072602fc0748bfd059203a45fe951917da156c031808f0bfe00a429a934b026e4e245b18669122503a6a8c8c2917da156c031808f0bfe00a461b8663064e4e7c610934b271101c63d082650ab6018c5f6808f0bfe00a429a807f040628745128ccb1a6201c41a188a3068e2e641f58c17031e2ff40c086630c2a4c8431440718f4201fc1018a27132609945f6855b00c6023c2ff80290b0e30dc11080e927be04dc148934b182e294c04a40638052156c2c38bed00fe30dc07e803d0112018c5cc8347036a2dfca2687a100e2080c51389ad01d204dc5b183e1125103a65fe942511860882038c55b005206d45bf87a100c6513401e808917320d1c07e8bed0a6a161c61b874300e22f6ca2883dd089e2bbc8c789a9137e273c64a84251fa240441508c2f0fc60e32038cc170052))) (q (q (ReplayFast.packedGroup 6 0x227c4d596cf1a62329421b40c197ee2d54818827a80b301fc01d815b121e022400180510182047402c812302123b3c45088c314b5048e22783470076056c24788dd0006014407e8da1011e4a9c76783f511a619840918b550a522fd2091d1c100561cc4534898916b50166044844f06d61354001803b00a21dc40fe8b4d1b962d542fe805901fa18fc5ad405980a200ec0ad890f1d9e148c1a3836b11ba1354001804713921a8c33f8abf250e0a641188e1915fe1b4402c86bb0fa2133208ec0c10f6a01fc01d815b121e113c1a3848f11ba1354001805116a62f7c7d683df2cda3b3c08e81092a622e844d889b7136603bc1ce89bd12c2273c5058c851a3e069208ec03b02b603f45f28803011d030603f803b02b6243c227834706d6123c0018d0d0cd6234c1e780c1023a0fd4a88969516dd04765a9807f121e113c1b5848f09aa2e8420688c5023a1ea477f8eb4818319ac46983cf06d6000c0338d0d00fe00ec0ad890f089e0d1c24788dd0182118c3e083f50f522d3407e93a316b626ec6c29410818319ac46983cf06d6000c033803b02b6243c2278347091e23744d5839d1a6227344dd8fd109ca072c86a808f0bfe10dc1fa87711699025601c80930112113c1a3836b0076056c46e802900a21ae437383df012a2fa431e85350ee226a48768c9517f209a433593cf16f5025601d8051044e00fc612808f0e662fa431e85ff0839024e01c84d50052000c01d815b00a208040209329007a00940c3807f0fc6023c049809503fa231424a80c1068a048c61286b917d214d439980cd0cd2128a091c495118a243c47c8a6913ea048c5ae8be70a6a03343348ce48247231424a8a6913660d144878a6f124e269c53f8a6b148e2884533812316a6207c785811d138e1e742ba857308b610fa091c3450bfe3f02060cb9517260f0448784211d75024e01d80290082080401c84d502b6014409180c1172a2e4c1e08093143a2d9c66583f515ee234c335936e824700ec01e808f00a201040c3820109aa056c5f4890f2a5a0fd457b88d317ca19843359180818300a40388039000600ec01e808f0bfe0e6499487e3008201fc0ad80510a6a03045ae8b5f1eba243c7e48a1d1692342c1fa87d511a619ac5aa40c1a4da0c0c3998ef116f2202457b407180a21e3c26f8d94807300a4001803b00a201c41008041265200f43f1808f0072042c5eb8b51170e2f543ce80c0821700f42338122807300ec01e808f26521f8c020807f0402000c0288095007222bc1a28b8716962e4c5c483c10a6a475c3348a250d62395204acbad17562e0c5a68ba10f3a1ccc0574039a65208040018051012a0f3c13788d308ce475c38e8a4f0a120cd401c4095807600f4047810b0bfe1a6c7548f3d0129042e01d815b118a00f404793290fc60104012820100a2042c0a38b9517261e74567414784020104012810b0076056c462803d011e4ca43f1800300a2051c3c78d950f3a23442038bd6828f009481e8acf1de22f545ae8d5524da2de2085cbcb028e2e2204ac03b02b623140288041030e009410080031a1a19ac03387af11a653cc20685b5048e121c25592e5021501c601480710129042e335803b02b648bc32d86d101ca3a044804071807605e404785c901120144038839f19f20ecc1fe847700fe19843c78ea90302042c1a1834d0d4a36345d094c5042202fc2d2418182f20ecc7548cf90f1e0e7c330847707fa1724001805106ae02340c080ab0f5e02d422b871d1d3647820c0d031127a2f7a085c78f0cc200ec0ad808911ba372c0859031261e2f7a085c03b1b961e3c330807f00a2061c0ad808911ba000c36a80ab021614ac39987e513ca2524915813f14ce28eca2c8027025e479209fc8dd207648ac24f94c4826722f45fb8bf916e208747ff884c80e300ec0bc808f00a217240c3815b0112237403f813317d22e245f38f110f3a0d1c399813f028e3aa43358a5311a6516420395110eb6287468580711201051e09f85c917ce1ccc0288be900fe430c4f28b6f1456101c6aa88d30cd60cc209fc03b02b623147d68a53174104ce03f803b02f2023c2e4815b11ba000c02885ff02662d2c5ae8b5f23ca1a641a387330fca40ec46188c516aa294c5a64133807605e404785ff00fe01442e4818702b6237429a86690266101c6aa88d111a63bc43c7866b1b4203fc0668414826700ec0bc808f0bfe01fc02885c9030e056c46e80031b2a04cc6868a530f5e16dc62780ff1a5206dc4e441339b2a17fc46e8a710cf2230c07f834724da2de43f28ace81ff19a42ff807f15122e4c83494d107822b3c9cf8a1d06aa032c08b40958112000c5a8809501fa00fc63f8a13179611345c380cd068e1dc4084825316da3f3c6878268812b022407f8094825f23743e287c70aea15dc2b982a5054e0a8c097894b13e204c417586b5276104c646e83bf06fa1b6c915412f91ba0d5420d83ad12021b6c1be4117996e252c3e287c706a6037e2bb857301bd03fe5598bd500a2061c01d808f00062d4454a8bd702b623743ce87e50e661a6c5e58c8b0cd24e7c50e80c3019632dc1b48cbb01d315dc2b982a701bf0a8c2e040958076023c0018b5100a22f5c0238b87012a2f543ce87e501831ccc5e580af8bfe0c0a04acb8716a200ec0ad808911ba01fc34d8bcb019a19a4936877116da) (ReplayFast.packedGroup 6 0x1d2408688e9130611c465480e3017a10cc21c83cd1b6a1f7217dc20105123b1c0018051007a0d7c17d8ec505c645ac3e790e685f71804052800302160804028803d01320bec18fd06f02b60c3409b95a085f701440018099014a042c10082fb06230c3418840a5807a00a400186c709fa0bec30080a485f7180417940a580a2061c001830d02160804132807f0522056c46d8c1317a22e3c6078c1117c62a943c887e51182029436d9073206e490450e8ee705f60d246858a29059902962ff88c100a2000c6098791154a3bdc75085f31d1229a45358a6f014a0bec5108d5d148e249c120431198262f4418f8b8e826f00a4186810b0402000c1888063026e2e3c0148051052217fc54d8003030e2f4418fcc11262a2dd2188c02900a2061c001829117e656fc38c430d8006042c15542f5868e057c4b6964c85e7014405942d980a2000c60942d582b630d2164c5770ae61702158cf150fbe1f6c7d085db071105c622d837882971d2c738411d820e047461e8d77188237e208ec10706be3fdc32f855718823fbc1e68d77029619f40b8904a8143028408e41b784ae2bcc61e8d5101b1048641681b7120d03ee8c480fb243500363a1825109a21d4c090800d02d6043c9759302853f119c2578909120e46d480c88791e25039e8fa8e7d01cd00d601a8ecb140900d68a5803485370f941ab83c4838307042dc41c5896a136c0e281f285230ca460441fd86ae1d0c0fe8c3d04ae0afc2688388830306044ad42858626071c2f0801484f73cb49b2427784ee247c36185f10ffe1ca427d888c84ef085413b805311063c5a13bc5f1247e4d94442871e842b051c47795ff00a5045615e82b7022a00542bf9183042909be2d98dbc81b712ac06d42699bf2225c43e411fa312561408f8847002909662e48cd1188e0b9c6d7425380923942123c49306f908ee8a8835a846f0d7c18683110c32110c2b283cc845f170c1dd80b31212212417942278fbe1f6c9e685db23cd088619d8501074e46dc0dc8836842f080c5d7420984364334241420380062e9a0ffc357190d07f63a18e9883e7480c6c741d391be25b41cd41d1aa1232720dbc4c30982005441c87f5193a17643ee843111d106d603f8beb0bfe007a0d9c029186506b611f84910751069660f819b8006303a0c7c1f10ce906262b986b30d11060e2028f42830309e461e415787ca17c42f7875308e5051e4a98a4e827f0cecad6413199fe23ea091ccf119d9047604e83aa822322cc32d86590dd63dca084c19d0e5903de29a87a11eb903061a2849507a226ea055c9d712bd027e7b5931c812b49cc5024093908e212498284c5002a35dc3c18c3d150e1d7432f408f898a01c62778559187a225c32f40638a2a04dc088405f813e060c0b14059a0e6348444a404f87aa13dc24f89c7118a00ee25085b0807340dc31440139f76200c5f94003805200e4049805900e201fc01d815b121e022424788dd09aa000c0278a8916962e24334879d0a6a017c5c588c30bfa0c7c2878013011e171436a88030056015c2f98b9114d229bc5c989f5124e148c0848063089a094c033c31d09c5004e0018b4b0112135402886bb01fa00fc63f88e7144631440c8819700ce394c72e87430dca1ba434f801280cf133435686d10b1a27a41ae8b8280bf000c01d806700be023c35d86e30999017e33588d3079e000c0338d0d0076056c4878089091e23742ff805f0f520fd4b1c93a3243a48e45c1405f8cd6234c00180671a1a135401d815b00a203dc5b387af1236055c5c98c870e86169c1da8206809f02240278ab3007e35343358ea92d7a00ec0478051030e01fc0ad848f012a29a402f8be71f5a2f7c40f80ab16dd02560ad890f091e3ad438c8da117ee055c69f8b7080bf35343358ab31442017c6458bf680bf27d4b5e8d4d0cd619841ab83eb00a2000c05587af08ae2bcc05f9048809f00ec559803f00a2061c03f815b121e022446e84d500060304469866b1d52372c0278a69144226cca9881f3069a25b404a805f2061030601d8ab3007e023c0ad8089091e10040608bab02ae2da2060c401079e00ec559803f011e01440c3807f02b6243c044848f11ba135400188c5069a31345348a21136638240008d95012a017c3658d0d0f5e1d940608be716f214d407540c1a3fe207c5b7409596ba322c5a9407180b200ec0ad803901260224247802900a22ac435c8227172a2acc0c3803f184a023c03f8be90bfe19a40388d0d0cd61e3c4698d4d079e10045d68b7b008612b41a685ff11ba14d43998acf027e3d343f687eb0db208dc175813080e3014435c8669007e023c2ff8c25030e089c0ad848f11ba2fe436a89e912022eb453383eb2d7a1e3c29a873308bd016601c80930052025404480030076056c0288059030e00fc04780c11de2047446093a316b62f9460d8071053d047603f890f068e237475a8fe914d2299c4b68a370bfe1a1c1b48be6818300ec01f808f00fe056c4878347091e135400180510182230c8e0802b1d9e001c3998a6915ee2d7402f8808818301440c3803b02b6243c1b584d5018254b45ef87a91a19030601d803f011e056c48780030bfe04740918d0d0f3a0302091c07f06d627243d485b6823b00ec01f808f0bfe01fc0ad890f089e0d1c1b584d5000601c40608d0d00ce04444e4825308c6)) (q (ReplayFast.packedGroup 6 0x216010819a80cf0264001802917c6080401e829100fe019c0108001004a004c2ff81fa80cf000c5f180030042303c01480030d8e080401e802100023bc40128013040644ac475844d171e0a442ff807f11fa2d6202fc7e516f100860098203002200a40018201004241bc29c86d100be1b1c2e888eb089a2e3c2be8bf280bf00840148539000641bc232800100a2080401e802500260b8c238805f01763654032c5af17e5017e87f840d1ed2038c4ea88d2804300a40288003007a0004010846705c500860018bd100520144001942b0026080c0ad88c50002061c012849511f229a401480510402000c6098a210042000434b402182b600a402880031aaa50ac6aa800317a200a40098203118a000402881870006009424a95bf11f100460018be28003000c01480211e26017c00882ab00ce00f4148805f0022056c46d80130406231403280211e260804028860111d21b1c2268001123a23dc3a1880d034d000601e807f0026080c2088a6914de269c4938c1300022e1c5b6834507a62baa000c8c5052201fc24a956309c60c8c5b38d89000100460bb801120462422033c6d100ce02f416a4067804223a4009820300423c4c01e829117a212541008b8f07a20d1455286db0db201446098be311b6231422692970b2e021447c8a6914de269c493901b00cd021623880a500be30f4028880d20061d0c45c843523d1017e02f80658d62180202fc05f0d8e180202fc021007a02dc02f8c0f1fc205ea02fc101010a036c01e8ea900a20a4403f8013040610440ad8dcb00be0004609405f80423c4c5e8400191b60d141e88d7900ca092470c8a6914ce00040fc89a713b21a2c34480a30352144c1c3896900be05c40b1410184022e3a05bc03d00423c4c1008013171e23a422680b681b700f43688f83017b24140088908816f01443b28ea90262304c1018bd116ea1cc4464855f0539021601e8ea900423c4c10080510026080ca158b8f0c0223a4363844d02024d14607873117a21f4c14e8b74804302941008051007a004c10187e318f231443fe80bd0c021ac436381990326008445c81c3089250dc2fd8c3d090e1f340428dcf02022e3c60787bf16e9021601e8013010a036c08540859f06080c37c917d081215ba010cc510c02064c63c8051002622dc08c87cd088e0c4c0088021026e02142f085df016d04de3e5830503d6214a010c03d052204646288601032631e43e684470022056c18984870f960c141a181990d8e1ff4010883f1f76036c15581c117e614fc0864021807a3e0c754829102b6236c406820100a201fc0098203268a04c4429917d081216f49158901079e4d1c2fc963914d2008422a8e408023210c008411998a2180436380a518f202f4028803d002604dc08c82370262241c482843b093a004211bc3050b6a10ec06d85890fc1046609b83050026029463c86010d8e31440c98237017a014401e878d0a361f8415e843b0232241c085c2ab021504de1828013014a31e430086c718a2064c11b80bd02ee4c0c09b423786124c742234137860a180436380a518f2314405e820100a2004c49d81370a361ebc3f088cf087619bc7bf840c826f0d0c45b8051007a004c11b825d1c623dfc155813684bb22dc38480b6846f0c1445b80a518f2314405e9323087907ae2ab81c1a6464b2a05ec8b5017904de148815b11b6080c462807f20062f8c5e88c0f0bfe12543988dd28217056c14881310406042c29f8fbb17e641e408641318522056c46d8203118a194a085d1610f0902de32b865f0cde17da052c0a518f2314479781930c01029601e82bf03d6239a008c4c30982004204cc0510051012e6ae850c802700a401e82910006026402582d917c602941798c0f02b60c3400940a580960264001803d06be029405b84bf120e41fc0e091b4816f04dc0ad40a5807a42c2025c099009602dc0018051007a0a447dd80a5090e12fc11b815b061a2fcc086937f269d029602880a50006080401e835f120e056c186900305222fcc46d8fbb1a9203941e383cd07ee08c45388307181d02de01e8099016e012c0858003014a2034098825d046e52941fb8e64846f000c01e8487097e056c1868f830c8e0a0a098c4bb046d02de747909c8097042c04c835f190e04c4025815b000600f47478ea904020144052829111e20c3438180b707ee053e5c78be316ea49b45ac40b786be02dc1e341318e86042c25e84d704c63332086c1310055042e01e80991d52000c1008051014a0a441af810b190e1d0c74780490c0204341fb8267097a12ec25f801502b60c34381883f016e069c8b58199029d099e300874306be0f140e1877d034d043604c810b06be18040018fbb0e8600f47548201014a0a44339867911a6043488a815b061a236c0e181a7101a1df47418d4883873cc48b541a7a52e31e465487d8821b00f475480030522121c25e84bb097e0ee400a815b061a3e0c41f802b20d629a429f8a010c7502de7dd874306be02dc28e8521021a040c0d392eb07861f642f187fb27f5043607288db0cf240bc9268d49038620342228c790fb1042e02880a50f5d02f63a487cf00fa112204cc09905f602f204cc0a50006042c1008051013204341798310821b0144001809902160804052803d063d02f610082891d8e0294001810b04ce00f41af8c871c26) (ReplayFast.packedGroup 6 0x249c3b5876d0fae21c427184e7047216fc2d08599039a0df201fc003007d00e604c80030072012e155803f814e408201cc00311a21e3c01c80290f1e000c609800317a200945ba88a70eca22842fd8899003e2a940008089005a056c310848f03fe284c5f19037040600ee07582908073304c45788a118221f94014803f2481009600f811b00062f44000808904ca0094317803900fe012c0ad82ab11ba123c5f1802900a2304c023804d0f52018c101834d07b2231402e804f0bfe0a4401f86a30dea0d0400a8231034644bc6e4803a80bb000c5e8801f004a046c132807f0096056c155803900520134031820307b20004044834d055a1ea40238051091e2374397873318221a8c1a08231049644bc44089b1101a01bc1ce856125ca50b4293404f8006009403f804b02b62f4400f811b04ca0aac01c8029009a018c10188c507b20004044834d0f52011c02888dd070627941188a6706821a8c09e404d97c600a40288c130002022446e8aa5181e03f4801873111820a4453185ff14d229ac5378a2113ea35744b68a47124e225473c83550481012e05382910072009400f800300520e2c0008089014e0a44471811b154a01446098be315ee234434a9037181e1e3c398804b273e09ac9038c9f0186032c3588a1d24b632dc60881870f8e03a47b1404b97c6014460980010112029c14888e30fc61f944738c110d623be42dd82028073007c08d8003000210044b58be30a4e327c4d58d310096029c14885ff0d2a00e2025c01f0236100400080030052149c4d18ce718aa342c0288c1301122f445c7844f12d656dc1fa820302b60aac46e8f5b009e25143418dea804b0264001801f023623cc012800317e6007c08d800101123e7c94589b314d2012c0ad82ab11ba4e02025c025007b000404480a70522238c0018bd1003e080c1ec834d1f3e303c5f9873104bd00960018bf3003e046c5e88aa5000202243d48025014e0a4402688e30c0a304446784fd1a7e19841018f9f251656dc5c7858101de232c4d889b7089e123436989bd12e2109421382a702c2365c24d40258052000c5f9815b118600040448bd1091e0aac3d4801f023601446098025007e181c1488a6913664a2c1fa812b0cc2282c08680e50a7e07da012c6a30e8601440018bf302b6230c15587a9003e046c5e880010112011c33f803d04064a2c2ae89b3052229a43e88a63004a22e201ec7a907ea295a012c74300a20004406806f02462ba200fc00316b2007c2e88003007a00a40288bd100020224607802502b60aac46e848f20064e040258a68807b007c001912b16b1007e014800317a200040448b7500fe0174adb8b8f089e0f7403b80a7003e1f8c0428203007a2b2c6074085810a01740148077014e007c3f18003000256dc5ac8fa9209a1e3c0128c0f005a4902042c89f00062dd45e8805d171e0f740008089089e56dc4d28be280ef000c02e8b8f00fe2dd401480510d722d645e880010112056c155862100ce2314461827d181d01760018be300fe00a402886b917a22dd41918b59154a0004044840300ee0124042815b0556237424780a30cde01748e78203206e0d341eb8717118a207c608874300f60a442ff8075144227d44d9896d043644bc947913b0e6a08c407284d102a6055485480bf039606ec31584e70cba13d435989cd0ef6435c24189bd0a3101d64e78a69030a139c6b6827100e9028e0018bd1010a056c155802900a22dd435c8bf311863eec0008089091e2f8c03f9037103e304492d8a130d620a4499383a500550216001802900a22d6403b868517c601fc35c8aa500020224053829111c617fc0168e57030e41cc6088bf31f76185481b82e3143a28943f28733001611f465b8d31273e165c11487c50f8e38e405f857705460a9c35a9417051a080c46584e880ef000c0148051255e2d62033c8c11fa2204c7ea8eb4807b000c5ba802900a21ae40018bd1171e0004044844f0646087465284ed18220b54016d1dd00ed0096001876500a21ae401289ff14561abc710850c804b000c5f98d731a2a01fc7dd8be3206e481c7c88e388043231c109401f800600042f5401382be10a2000c029005a007c0018013040602141a2802100ce4d14000802500a200fc23285b5030e0a440ad8f83090e304c4808a691aba0864302807f1de248aa016c003005a2f4200fc013040602141a2802d0042019c9a2800100fe00f4754829101462f545e9801f005228ac028853a8147000c36391d70051021600181010051017e72f828a805b1354016800300be026408086f080bf02640018be3005a000c26a82ab014e019c00980210002477c2438c13154a2fcc3788c0f18221ce438285bd030e080c1e8834505224d1445f842f136228ac3c88366805b0264001806717e600a4000805f005a0a44302808518261e44051818700423bc40098067268a00941018411040230445c7896b068a25b44f289491cce28e452289b114560bc42a787f7064245c477d80a58b3a0aa2051c0010fc64e249948c1300024e2410094d1117a004c101834500be00b41488187010a00847788067004a1f943c8899117ed017e0008187010a008477884d50026019c9a2802504063a1400180a3271200fc10082911cfe53443028345117a38fc02f8b7a814700847428001030e004c03393450aa5)))) (q (q (q (ReplayFast.packedGroup 6 0x4a9f826c8097048c3c2403f8002305201ec001186620b409087f5163623a401e84790b56247a01ecb1b007a1fd4090882d014e067c24082e105b607448f487491b664a2201ec7f5024220b499588e924b616ac005403b82ba0a3201cc001175e48845ec40298fb604543ec401f91b61a42008c001156a2f14613816102ba0b22001c34d21e23822000c0990076000c00f800107fa00e4014817919f20e7c23b8ffb1d521e3c330803d002200fc3d48da12d564c3a01fc01f000200a423b8179000600fa01ec01f000200a423b8cf902f200ec00183fd04ea45ac0ee805f07fd00ee001801f000200a41cf867300a200ec30b820c80770004001801f002200a467c81e70406056c4628179052217fc3c784770d2a0ff401c930f0e621ccc00f8179000600046078c111aaa0c02000c0030052007c0008ffb02f20a4401d8d5517c617fc0a740018076007c0148d5502f200f404c807f1f763e0c7548d950096372c6098be3171e2dd481b8000809700ec00f80291aaa02646ca81791d5200f47c18fbb02b601fc683867301762f8c5f98b75206e230c5c78001954a007c0bc8291007200040448347043a430c6088fa50d62498499387370e6a27c44fb89d7192a08244af403d80520004025921d040600ec00f8d55014e0a4404c80390112482c07d8ea90da2365402783cf081229c433c88cb00ba061c1718059089a00f407f8b4a80bb007c01d80fb2416012c6aa80a70e8620f488a82c3013e53d435b404f803e00ec07d91892416012c6aa80a70132234c339804f0972027c35b85dd23c6007c01d920b0132355446986730096029c05d8d950072019202ccb8916de2f9c7af8bde809f007c483804d03ae46d2025c01f00760fc4905804a809b06ac283404b803e0dfc25a80fb120e1df40e2403b803e00ec0018be30522007c01c8001011217fc014800300a2304c5c78c0f2b6e1e5c0258fbb17e6231c2a488e118223e943588c968097000c6078001171e007c03f82910bfe00e40448ffb0d2a327c025809702b5012e001801f00523fec34a8c0f00fe00e400080890c2e0c6c10188c9083d00fe18082e2807b0e64a82803d119638b48618b48807b2d540668132807705e401440398002022447188dd005b0a4405382d4804b029c14840218f8e04e43e2401f804a000c01c802107d600ec0008089003e046c5f9803d005a029c148860523462f8a012c03900420fac10180030132304c0008089003e046c01d8bf3251626cc0148a6911963e7c0ad82ab1eb6181c5098f828043000c01d8bf3004a0004044802102b60aac461896b0c4100860018bd1004a2dd40008089014e0a44471803b17e618145c7803f182200b40108c0e807f02640018bd1004a2dd460980010a66022201dc0030132304c01c801f17a200945ba811b0002022401d8b8f081a00fc607806705aa3be46528c10807f009401d8003171e2dd45e8809918260004044803f02b6049c7e8403f8072009400f811b0076103404a8093011e243201dc0030132304c01c801f0236000404483eb04063e7c1a6803b05561bc40538291029200fc0168c11030e420c8b58be320e611342ff8a1d00b232dc673804c807f0004044803907d6080c0018f9f003e2f440128b7507c6303c93d88c900fe2f8c2ff822c80770004044803907d6080c0018f9f004a2dd45e8809918260c8c00f83e300760b540538291007e303c812879915b626c44da89b3089a34544a089cf005204d42738129025a23ac03f8be30d62450a01fc03b05aa026401f91dd030d00fe001802500760b5404c8c1316ea2f44000802d1822433c839403b8002022401c83eb04060d34001802516ea2f4404c8c13003e0f8c46e803f0d0a00ea01fcc0f24f606fa01cc0030096000c01c815b007e2fcc461800101122f4424788dd0556007c0128b7507c62a941918a59009e28a46b68a3506fa0bf402e89cf148a0614228857b0bd23b3202ec03f000600e4155815b0002022446e8bd1091e2fcc461804f004a2dd440f8c1110ae4e043a1801f0236269c4d98aef251602c45c7404f804a000c52c8bd116ea0004044803902b60c8c01f8bf3091e0aac00f83e3023629a4537898d134e26cc4938aef2516138c5c7844d058a388c1088273046233742d4811328e900fe000808900062f4401c815b091e2374155801f004a2dd41f18aa5007e303c46087950b220264609900306463ad45348a6b14de3574523892714ee1f5c43884e7030a15ec2df81cd05f900fe001800101122f4401c815b091e0aac00f802516ea0f8c01f95b7171e25ac227821d255a0c8c025c099182500fe0018bd10072056c1558025003e37fc6098685007e080c01dcb750002022424788c5103e30443b288dd154a01fc5f1903700f600ea01fc0031bfe304c00f811b0072056c0128b7517a20d5c03f90371f9230443a18edb03fe30f43088e251b7e3c642688b4319ba050486b403980020224053829111c600e400f811b000600a402888d11826012c01f91dd0746409c608818720e601641718487098a28742268203196e339c1a6804d924646ba01fc02900a200fa025c00311a6007c08d8672807f00943d740398006012c0018039181e2284455801f17a200945ba83e3154a0004044809918260c8c3cc803f02b6123c8018eb514d229ac5378d5d148e) (ReplayFast.packedGroup 6 0x19c03f86b100ba0224093803f010a023c3f181b309e207dc36187eb0fda0b5446f82210262030c8cb968111d2184c032844d091e0d1c13082428263019c0fb85ff149e01fc358810b281a03ec0b5813d12b604c40318113002a20dc311832d13ee223444489e30bca1e3c3d39013012504f64598c3d11d2095c17294988263043c033807f0d62256c48d865f050e018c38d853f0c4627dc4f1813101260cdc6c541318f42426207dc01b0e8a155c61e852480bb019c3f1805d045201740d98d75007e06cc527833903ee17fc09384f10d62017403f829d010a1414708850909521d4c03283ef0c2617bc0a380630e56069406180cd0cc21ce4ae889ae80bb00fc101812701f60a7401f87e3036613c42338477123e09ec39e861300ca17c40ed81e3027a13e427d872300c609dc4488661019a20dc02e8047034a030c71b81c1250e30f42ff82950532479a07dc29d007e04c42f780fb007e080e11a81b2828f00fc2f78835028e06ca098c11900ee019c2fe8127007e3f6c098806508ee06ca098c0bd0262080c309413180fe049c3a9829d007e02141a395d1134606cc226891f0be21b0c394872303c604c40318ebf01250a7601f81270fc606cc10588ef149e1c4c3888147067217843a985048533176c10640ad803202b2148c5ef03f61ca2145c1f71241049e131812703660a268cb803e824f049c0d942878cc24804089428587aa018a13cc51b2141049e093803f0fc609e213ec0e9006a02c213cc20b11d109862ff873f12da1d043de87bb09061a3a121c9bf14d20982093c263036600fc3f1812703ee239a093c613011209e4032844f0256085c24481230e7a019c03f8085011e17fc12181a501fe1ce4096812705ea09244b68f4d1456268c06789bf047e08f4730842505a61ee43f5875500460a343b5854b05f9090e13e80670bfe184c044827900ca113c10b848902461cf403f803f010a023c12182d501d204640fa95d112da299c4d189bf1cc20b4c3f5826084fb00fc13c8065009f024c03385ff0c260224227873d00fe085c08c804f053a03a498b80b084f300fc0d9968104c50986213842502be05743dc82a5051a240436c82fc80e301c4130422f83a20832028c33b00a20a5a052c2f70149058e3f181628373081c0dc422991da06ca101c467036502ae05589f08373080c036412588da46c409295a907220e541f38f18836f393410b400f819a22ec1ef901b1252003c1468757082e18a20cec2a5054e00120c0c35707d20d8c0c091c7020e287c0db406b88ee02349988273037223bc0ce822f00d608a459f91c72b8109d650e8fbe84e723a44738203123d09c6032821702560d147e74267884a10b42cc826684db236441188250f6e1a340af815d0c19099e0af837c802723643dc801308b9025646f89d9012a15dc344409593b227944af8353090501c62628847012a01c2131c0850fca01ea130c0951d82243492591410029097e17e857a84bb085c1eb8092849b02c403b82170c2604643028f4c84930d1cb6642458e8e095c2964181a38e0c3c1b14055806e0602019c055006506ee07781ba83731e9c0dc424389e227e2076c1cd01d908e60358ee88053052c014418991be06220bbc03502ed05c625f8170846f19dc386422f8cee1b2200bc677002d08b633b86cc82fb19dc0be40198cee0062115c6770b29088633b8592843719dc2c742198d5a0a42106c6a705210826354829082eb05d4148416d82da0a42103c6c1052105a60b4829082df05bc148417382e60a42101c6bf05210806374829083f71b9414841f98dc60a420fbc6bb052107ce2c5829083d7163414841e78b0a0a420e8ce5d0521072e307829083871d1400d8557138100ce2d18032838322ec20f402191be00820dfc8c91c7d06ee26a893683730fe411041b5894a1c5a0d6c8bb0b4906ae45f88fc80af17fc02b41a7896a07ca076c6d701d901a603486a0833f05ac445419b81de37920c4c5ff031103de45d80f6833323240d6419391860dd2011c0230ac5063e308826081230cbc0484187838e08aa0c2c8db04e105ee4618a3482f3243c5144027804e15b20bbd197053d05c68cb822e82c723a40d9415b8e8a4c0a0aac8c520d9053e3a18206829b09e451f41498e8613420a0c8df0fe504de1f98136827b06e477a4135906e04d209bc10704f230f409b41398d560a4209bc25125660f2c45a816b0aae4c0c142865e8267041c13c8c3d12b6180c01b824d029a04cc1858313116a05ac28d87e0826b1e9c4498cdf0a3e22d44454133820e0fcc1e44001800241ea098c001031d04b600081b482570004a35412980021992054c0010151049e000824482470004121400580020012090c0010c91046e000951282330004822411580023732089c0010e15042e00090568203000480f40ff800254fa07ec00129b903ee0008f4a81df00049ca40e980024ff2072c0012789036e00090ca818700049da40bd80024eba05dc00127dd02de000937a816300049a140a780024d72051c00123b5027e00082868133000482040978002103a049c00116f9023e0008ab4811300045ec40858002309a03dc001185901de0008bfa80df000433a406780022faa032c001172d018e0008b6080bf00043d9405d80021ec202cc0011871014614c8405008d013e0008beb0bfe)) (q (ReplayFast.packedGroup 6 0x51439285b30bea173c4038087038e0acc7d041d1a34e57040a3c1d1028d080e406853f112507ce4de908883e3238c0af96b683c3122c3b141db8d9e32640cc41cf8fde3832081c7490b061f62064c10301910736471818c833b342c406819a814b029465d40f7840a089a048c4e309ca073407b40838566410c048822c8033006c86f801901063c940484153891e282a098c25d01110426398881519d103de0e7831c81bf1244123409591be1ed4009808f0f8a037c3e3404f842e23c40748613024648b2017c48f11b2240404a8a67054628dc3fb40118f6a004c35881f700fe019c2ff8011034a0784309802f0232013c3d380930092042c08480f700ee2894698862b0c4602fc33081131ca2041c04481531b860fa4032404f8f6a046401781e10c2600440d281f700ce17fc527880100fe1b0c3588013011e067438885ef009e042c110809302620cdc03b88890daa198c406842b13e2188a0cec7b5023200bc0f08613002206945278801058e019c03f86c303ee1ac444888870672203441a808904420674196803702610676478808f00ee02f40ed404f949e200403f86c303ee1ac438885ef021208840988076805f078447880e9002206940fb8a4f10022364017807f00ce17fc09187b50232252c4d1896d1472085c3098013011e0dac0ce805b203a013c406883703460082027c801111248fc19b804e83c3293c4009328833b1e3c3d3813b012500463b2806f01122074460873903ee019c2ff8a4f058e01fc35888d90f6a004c047819d12da26fc51c87c50fee15dc8cb8613091e025415386db002106de3c98ace833b293c4009329149e184c1a3802f805e0192037c1a50f6a004c0db806f0d6207dc03381130a0501beae4819d068607c402987ff08f607840f9806523ae048c708815707ca0cccaff803700dd07ce1a380d083e34784ac58065068e184a0cec07f0f26236440e88c10f6a004c39c81bf00ce042c81e95fd1eba01dc50e81f9196e56040ce41bf8f26236446087b500261ce4085903a836f1ce446c81f3123e04fc049806703c620743cd81bf11de07c444185ef08ea13fc0db8064837f019c03f81e303ee47cc2ff83ef07f6085c0328345037d07c639481f10e5907ce033807f03c61ffc3618a1904f64784ac586610cda1b440328613277601da0f8c6d10cda4f1c03b419391ce23ac174820d041232a4b1e412b83e60832084c013010a019c08582af01ed0046309808500261f1c15287c5011e00842ba801108a642dc002406f80da4adc1c8806f021104a60f587490fb1035e10181f080b706cc01f805b0256035c094820b032508a6336814b151630f409042198cda00dc61e82290ca9081e40d844a8307060c3ec4193ab5a23bc19a8a4e8307079c0364121806e0b3a02dc12b0252035c02d81b30676060a06bc217050a0192034c6eb0ab2052432b824b1879016e02d80e905aa045410b8065068a54ac3f18129025606cc06b803f0456078c0348a4f0242042c81d8fa5023103d66b98d1523da40e2079c0f501e60012073c5e7103239d40c9405b836604ac07380b1004a045410b8065068a1f8c0338acf010a016c05440e7804a045410b8065068a1f8c0958067241603fc56780e70109077639888131f8d035e46c88dd11b602143098c5100b60774103816f1e5e06840e880d703eb07ac10c4069949e07d403485b300d908be2d985f484570cd417495ac845319b43bc4203923e11ec2338053046a17c4a0992f7133209ea0faca4f0e59060e3ff8053123e060a0edc6d50129004e009826282bb07dc0e38219117223b41008ef2815701fc35a815d0156188a0e3c1f7045d07061f183e101124784032419d8bf617fc1064163a986446c1e3415b898a267a0a3c1750411004e00981b2824f1bbc322872481db27342714099868e02644d240138fc6004c47340278316134a009c127007e1f8c35880130bde06cc0fb8a4f0d861b1403385ff004e20d44468119066e0b8416f809301da01dc3319119027b5a0403240ed80ce17fc04380371e4e15648de822b187a056c160865f00c6469c1de926d072e0192013c03f036607dc03385ff00fe293c042802705aa236400985ef0b7a1ac402e80890fc6069406180010e7203b436d91970c26123c0b1844d08fa0b840328891068e07d43c7896d145626fc3b593e3084a150c0b0819c81db1ce4163808f012a03468cb8612812b17fc46c848f1202299c4ec8189012900ee36a950a802700fc00987110da21ac402e8089010a023c3f1807f00ce03440fc86ed006e1bbc46f85ff05aa06cc52782c7065a22344068837034a030c39c87eb00750346093803f09e2021401f812700ba022400986d100fe034446f806700ee17f4358808f05aa02f411b81a3038e06cc52782c702321fac0a382890c26123c1a3835506a6025403289ff14ce2c4c480951b104a208c856800481a307dc0d9403b8512184c24780952451009e09384f1007d004e033813d00ee17f403f86b100ba0224093803f010a023c0d9811909e207dc52787eb0fda0b5405e88df0daa051c1448613091e02541a3835506a6299c48087b9104a208c1368a0d142227d44e180270852004c01d40278bfa114c2cc82ef004e0df44a6862b01da03420a3c8df12da2834345868902b21edc9158487091e184c1af90e2827b) (ReplayFast.packedGroup 6 0xffc1188397017e18a468a8039136244ba022c743117230f412582230292083c1ca91a1045e1f3415d8195024e027a014c1f70396062c0fc81c72bce08240f5816d18a1007603c87430eca001c0338535022a01ec16a8089023601fc0d8801d00ca009c074821700b6003c33081130cd200a4545804500be024c0e182190646087418282bf09da11341584045951606c446d874300d208a4090880d116e30f447c82bf014a092c534820f089a08448c74029868a06c446d807b0fc631440ef802901260c8c80881b5144201d2014c7fd149e1d0c034822f0e4a1bbc01b8377049e063c25b40278e860d7c0228027012e2a2c0a58029006e30f4222811d252e11c407181030c85011625d8319107e15641348148801f01942ff82d511b6023c074821700b60d14022903b0c7222c44b7896d08261fc43f786db0db226b46988a690d6a003c18e817900e901161a285ff11b61cdc39a80451a1631540198d6d02f206146f6900f013a0012022c7350e6e17fc4f889cb134618a40bd8a7f004500ce46d8d0b18aa35b40bc81850476055200ec74306b211b40b18e9901c230f415f9224800f019c29a811500f60b54044808f00f2046c03f80bd00ee17f43318007090e03f424c848f092e184c1af8f29149e0494032801d034a204c3989537278e28ac47a8d731a2a2794015d5b31991007633185fd022a1d0c06d88db0daa143c17e802700561c6440687d9207e0074025402b94d2015c51089f502f6167a013c74306be314463c8edf088a110c0b3807d0f9a0af400a85550f0a007604f8f5300bd001e03380770cc617f429a807b05aa023c08d807f000e069440980d32a6e57f451587f10fde345471c80270c51001e03380770cc617f405e8535022a01ec16a8089011e01e408d807f003a060c30980070056054c36a810d14d202ac2a08a2113ea18a40bd809d0066019480a80e6806701dc033866300fe00ac53489f5149238e2003c07f023601e416a807b00ce045429a80bd00ee0074309874301e6019405b8007008a00cc0728087019100ce07787ef0fe201fc16a8067017a01dc00e86130112019422783470306198c2fe808f21d200cc06784d3082503be022807f05aa019c05e8077003a184c03283470306198c2fe903b0066039407a80c914ce05ac47c880d025100ce022807f05aa019c05e8077003a184c0448065089e0d1c3a186630bfa43a4067803301de021e45b816b213a07ac0ae4045808a01fc16a8067017a01dc00e861300ca0d1c0fb81830bfa02243f18c51207605fc0c88033010e03240774087916e07d40b5404580fe0b5403380bd00ee00740448045010d032604483cf07be03949598e1d0192018a077c61301120194227834700ee198c2fe80bd05aa43b48748063019e00cc12883f3256603241e240458c2601941a381f70306198c2fe808f0f6a1f8c628903b0e6e1cd40229039035a28740638d0b075a23e40a38206808b17f40c1861300ca0d1c81d87350e6e113c331821f008a03d41b98a670c5223e40a3817913e2081c6738997122d01160bf861300ca0d1c33185fd011e43b403181df01de17a487480bf018e06841d68159126202ec0229105137d03be01184d320a100ce39a87370c26019422785fd0cc6060c287808f042e016c8ad80ef105e28744f889dd070a38e4019859e81e707dc92d40ef8e6a1cdc30981831a1631540a3817906b603cc26e90810761007633185fd011e007403280db11b600ac36a810d14d2015c2a08a2113ea280480a862902f641f4073c3850b3d036e3a181f701b6063410081fb280a03bc00a847102de0af4a1b87e103d60c1200ec6630bfa0d64236801d005629a451089f51c7218a435880bf11da039c1ca401d88da0d640fb80db003a08040fd816f04b5071e0fb818b03ce56620d8c1f901b5058e23681fc821f293c0fc81cb031608240f3816f00d9025e420883f02c600542eb8097021e376a05cc1f903ee072c0c58209213a321c0f580b8824b0d7c2368125050200720c6c841107e0634100801481b707dc3a1818d280a036a0c6c841107e00540b9813903ce1f2c94c418391ba06320bdc5ff2191051e36f817b21460632077cc510305036e0fb80db03ce07ac94b806d028e05bc79740db997a071a03cc0790109021e0fb88ec80f301e439e811b00fe045403d808900260b54309806701b614d424786671f923d740498a1d144a342c65b8d3122da066c6e091af018615c409b81131c6a19ec0c5407985aa199c033807b010a004c04480db0822046c03f81150a6a04647e48f5d012628746b98cb714860da41908571010e01940c585ff015e018c03c80ef026e030a03ccf5d1ae6290c50e8cb71a16236481d834900f1062e0fc81f703960832043c08500f60b5446c86670026045403f80670a6a3d7450e8cb719760a841b48a251a62342c0448fc90126036c08d8087236217fc243916d050603bc33d814d0226188a073c7e3042240e2052c8ed149e1b14041408786b211b406d81f903ee072c145820d041216b4403823905ce56a41c7866d12b6021a03cce2b22da204403c81b10149036e08a80bd023601fc0448013010a0b5408c807700f6019c08588d91916199c07385fd0cc617cc06d8a251ae64e7c36f818b1a62290c2a24145ab8256a486f40878c8211b4476835903a2))) (q (q (ReplayFast.packedGroup 6 0x1ce424788d90026023c017922b12021ad41a9835514ce28dc04a4019810a069439c800111b20044009968100ca0d1c2278019031607e40e5857112b61f140318989147100661a381a50e72123c46c8077020217f44df8a3924564f8c3e286d102b215c409c400b801e184c0428067002a01fc00585ff003200cc044844f068e00ac29a8093026e00a2019c0670bfe0b54003801500fe02f403b86d5068e0b54044848f11b21ccc01586f72456080c0494019827a001a005c61305aa001c04280110032001c08c80892d0201942278067002a002c04c80928057022422787330131009e2ff86b52d39002e12887a703ee239c005887711063e543c5874512cd005600380e905aa03f400a82172d0201941a2805b0f6a019c044807f003a069439891970c26060c227801f0bfe13ac4b688b10706000c0d582f512e226fc4d6823f0176109401d8ed902c203e431a899b12ad007e0fb8b1a803b1fd44158743004e1f6a00ac08500ce0b5403f8015034a003c091801f00ee00742ff81be803f048c2fe81be802b046416a808511b2004c10b80fd00ce022404780e9000e01fc3b2800f0c26048c00f8077002a17fc4f2894b116225b44d889a3138628e4b40806500b6113c80e93e303e21f24010816110460eda00fc1230c26236410b85fd13ca252c458896f1362268c4e18979003e5a04032805b089e37b40aa901d15de4f8c2128aaf02ca0a948a88968803f17f4091861311b2023c36a804f0312208c412826705461f0c13f801f0d6a057c325402796361934291401d83ee00660e5801783f2064a00ad68103ee072c0fc818b0412005c13c80150cad005e511828e802b197c3368e14801f465c003400b83ee23ac4738053032e0a443948201059500262368359149e07dc7908083003203640a2400780ce01ec16a8089011e01e408d807f022a14d40038009090e03f424c848f092e184c1af8f29149e043c09288db00ca009c06181a51026002c3f1800f0cc2044c083862502220f3407b8c3c801f204c2ff88db001e077464b86d90d6a097a007c73106920d2c1668cf7145635cc68a802a80171cc4773903d0a8e150c1a4834b0009002600380670a6a045403d82d50112023c03c811b00fe002406181a51026003c032801703ee072c0fc820902b23fa4309800b0029005e398881311b617fc47c8a6914d629bc51089f51aba25b4523892719920ae41a58371043a0904315401583ee072c0c5810f03f2082409581eb08de0adc0b9801502ea0c14221831328c5003e00481a50e6201ec16a88130186001c0338535022a02240478079023601fc02081830c2623e45348a6f1442357449392071992073c15c8a7702121f8c3f8821103de08c42a181c70bfe25b40918355238e4fa41c38063079e0bbc22980908017204c3f187fd240e043c50e88db1a8d002600380670a6a045403d82d5011201e408d807f0eca1d0c00e81830c26002c0328347089e002400b803904ca003c330811300d204cc074821700b6011445b8c3d03da092c01989a31cc2084410782b5149e010c4764045889e0d1c3a18121018221040f94043889e0d1c0c18743144617d402182a105b6109403689bf137a077c4d98a6701821c943278d8280871d0c3ef87db0436210429081208073184c032844f068e02dc1198092802f113c1a381f7039607e4104815927c626fc4de89a715de1f0404980630cda04cc060821680130074309808900160194227834705aa060c3b2800700ce14d408a807b011e01e408d807f0fc61ff462890bf149e024c00b800f0cc2044c03481df026608bc074821700b61c9481e86d1006e1cdc39a8e1905da00cc00489a3018e09c200bc07900ca184c16a81830112046c00b400f80ca17fc00781330053018c06683df21d1005e3fe8a4f18a2113c0e5818b017207e4104812b03d6132c02d815902d205b49f18315137a0c5c076400b803a001c03c802900721984089804311d2002c23f847d0d86011403e80171082132c02a8180808b1bac41f857f0bda3c9a021c0290ffa3144527847f050203740ef81a10086012402f81c302a206f40be949a80874f241498779113500e600e800700ce14d408a807b011201e408d8045007207fc61e8257238e018c025844d001611fc36195c10df6017c0498c7306460704021853f13a6138a025cc3d11da293c3628225011500e6014861305aa060c3a180670112023c03f80e90246085c265804b11da5664226847f08fa00e4049813106462b9c02b819d139500e62ff818304ca01d401c866d00d2005e03e8841006e005409081d9020a30f400b81c880fb1d0c3ed810304de416c44d878d1172159c0ec812680eb1d9402b880d1102066c5348a6f13ea26cc4b689270c521cdc39a81e10142002202bc7430fb60a8482d84250f1a26fc4de853f13c22734533856909c6218c47c404b8bfe1ac45278623082627c439b87351a16275c47c8d6d02f20614406800515be0584689404580f2001c014801d0e86019c03f87fd18a21fec9918a4f08fe012c0ff8357187a011412b805f02921e243c3822f0c9e19140a781d50e49012e3f185ff0c260b540c187430eca14d408a807b0112023c08d80e90246085c025805f012604c419181bb036a03ac03a880d13661bcc3c3404b8e86011444d855701f61f2c0a1878d013e) (ReplayFast.packedGroup 6 0x6c0164023805e000200dc8f100020044006807700e6021408c88d900fe019c2fe801b042e008c0d2803f0056042c032834512de34c4877806303c6035c09f4023802200040398765007200fa00dc0670022000419d826507da008c0d280a3052e02040cf8135003612cc9438500804700040068077002201cc042805d103a57f2001c217002e01941a2805b004a237c302807b034a203c398800100fe019c0018e67129222c481d8a2b0a9a32544d685371df62a340118fcf089a02a200bc00108ee02a2008c00d00ee003c009807b00220694042880f2bfa019a007c00f007d004601f811500560194000801707da0b5c3098347023e0b540c1952b001a01dc00780130232004200bc02b00ca085c1a28001023e0b54a95800d00ee04540078013010a046446c801180ce042ca34400d801a0044000833b04fa00cc06187a7002d003601f80111142227c0008029241603a400681370056004c08a806700c60c0c03240298002030c03080fe802300a400880d50001004601f8011004d00ce01a8000804f009c16a4011802200a40198039800201bc0424033805200c603980008023004401f402f84e6200402981b91b350046000802906761e9c00b802f2a56019c08581190021005e1f68137008e36e2008c00124160b54014802f010a2364008805d00ca016c10b83452326184c24f80310bf617fc00b40318f4e25247a68c9504621d841088050805f000441587f505a100a601f80290056000455981a508ee02a416a801511b6199c0428013000e184c033807f011e06dc0178123029a044a015c081000100a601f80010b92019c0148119010a004c01f802705aa019403d8031026e04540318c8b015e00aa018c03f004e0b5404288d90232004c032807b042e0d1408a8c8b207a00ae50e818b196e15c41b44029807e009c16a808511b2004c000806500f60694033802b07da0b5c3098347005100ae03381a5007e009c16a808511b2004c032807b042e0d14014cc8b036e28740c58cb72c5d009e0008065004a482c0078061034a004c042821700ce0d140db401f80020fb46c7920b04a2071200ec0010952455200cc00102260fec0f180b4800f000400391d6802b00040fb8c46801f17240004009848a3a6a003c6c500021724004800680171eb43e34001800200fa001c1a5042e03fc1a2812c800300040058065004a01fc047808900ce17fc001817109e209542e1800f0c261cf403d8059101a004c0428119034a0d1c00c8077014e040400a8e672076283451c801e803300042e18013004a019c2ff800b00ca4c441818062802b0d1c2ff808f014e04044a589bf147227c40f880270041000e000802500ce17fc044808f0016019403f821700b60d1400187b5007a4df4020807b00b2069407f8613039a076c398894b12da12242278a1d134626fc1bc8ed9084a406c0638635099e26542bd40038002002c0328217068a00940338013010a046400c8003034a03fc0db40038cc2002c02d806701120004032802500fe29840f484870c26005422788df042e0d142ff808f00ee02c400182490c66187c0e940198002009404288df0232004c0058065042e0d1402d80670bfe0224047807f0032069407f812d129625bc4a489b113e2268c4bc8a3b0332009c0bd8141003a0a34175841905fa037c0d480f1035e0ea4348823d0591007610f84591cc1006608c80130016016c000802500ce17fc044806500fe29840f484870c26113c00c8031262e132408a8187060619b403140198c26021446f8119042e0d142ff808f00ee02c4126882f13ca252c4a482f5049226c44ff89f1134628ec067817b1db22abc04a821f05fe026c306401580624c5c00a400b807e002c00c8357005206940008067248e095400e87e3101a57f403b4029800201c40078fba80330064559803e803f32ec30e863104fd006601f800b0cc2019c00c8032801700fc00f8001004a019c2ff9681248e1bb44cf91291566420c3f1800b06ae01c4988815b098e06942ea81e50e521ac4135400b80022accb4090830016184c08c8085003e44a440692470fc601ec018899f004a019c2ff808f099200640d1866d022a018c645939f143a032c65b8020803f00fc000801f001e01fc04780671566021492387e3034a029c0b886130e7a009412a880d005d007e058803f00ce000455980852d0201ec08c807f004a237c2ff90830016048c37e401d80024c44089401980025a044cf80312106002c00ac1870991003e12a8a61108e1312005d247004a11b41ac88eb149e0b7479091b11ec2130c11680ac8003000401f400788da23a2000c07f000e005404482d500ce00043fa968100ca007406181a50e62003c3098183068e113c00580190bfe084c4588093135a04cc3e08062803307dc0c581f9039623bc59182092772197a005d68100ca184c0d2873100ee17f4b2e89ff0076007a000c06705aa022400a800700fe0214008800b0cc200ac06181a500020064007861300521b44393811303be0be200cc067011201fc00c80d08057002c003808500ce00548cb86130072044cb40813700ca00ac049403980ce00ce331807680170b5404288d9000e004c0338089011e005403f800f0c26002c06181a500020064017c5ff0e721e4c0db853504d61d641aa86b5022e2872014c5ff010a)) (q (ReplayFast.packedGroup 4 0x6c2598837003a0022005c003018600cc05340078006000413e84b51aa5001601f800300ca000413e800d0126228427880bd00ce0124728926d00c5000e00f803f00062acc00b82d50cce00346ca8015010a237c08c8013011e01fc00380670c2617fc0088123009e252c4b6903b00161b6c36c89f1147214bc15382a50042006400286b5018a189a008c03f0006005403385ff003e005c003861300fe000455982d50cce00346ca8119010a004c047808d07ca084405a875b0022078c50e8063196e044c097401f807e5a04001401d800211dc00d8157096200dc10a4003800200fc2e4801f00ce019400680931b2a01eca958001007e004c0428119109a287400e82d5004e047c03b8f1b000657440598612803b01ec0068093010a213450e8cb7002600fc46c866706d232ec2b882a1003a17f42ff818b00ed00760068093109a2874861813b2ba20d0c10b801d0c25007e00080732a560464011806700ca02142ff800d012600fc068821d2ba209d200dc00107ca023423b800d0536140419c8b3e801300041f2808d06ae003403585cd001100465348a2124790036000800d002202c405e80a7023e007a008c011007e5a040148011000200fc00d802500620b540bb811f243a01740428067036e0692014c011007e006c27882d4804b) (q (ReplayFast.packedGroup 2 0x1c00b800101d209640464007800e018c00480050006003400080c301fe0cfc01f40098006001c0318005001a0004004811f2416462405883ef096a069c0eb804c801300fc00180e9000e018c05e800d04a60002003c067000601940068093000a36546e2800f00250016001800104fa00140058007017a) (ReplayFast.packedGroup 0 0x6cc01f8003000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h36 h48 h50 h60 h62 h100 h106 h114 h122 h123 h125 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3719,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1416,(R Z4132 u48 48),Z1416,Z1416⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z310 71),Z2898,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z3903,Z981,Z981⟩,Z1528,Z2287⟩,⟨⟨Z504,Z3237,Z504,Z504⟩,⟨(R u71 Z1139 71),(R Z3975 u62 62),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1635 u128 128),Z2427⟩,⟨⟨(R u6 Z635 6),Z3500,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1296,Z4047,Z1296,Z1296⟩,Z1883,Z2633⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2819,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3778,Z866,Z866⟩,⟨Z1448,(R Z4156 u62 62),Z1448,Z1448⟩,Z2135⟩,⟨⟨(R u1 Z376 1),(R u57 Z2921 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1549,Z2315⟩,⟨⟨Z532,Z3325,Z532,Z532⟩,⟨Z1178,(R Z3993 u106 106),Z1178,Z1178⟩,(R u65 Z1684 65),Z2479⟩,⟨⟨Z682,Z3546,Z682,Z682⟩,⟨Z1334,(R Z4066 u106 106),Z1334,Z1334⟩,(R u6 Z1921 6),(R u50 (R u36 Z2663 36) 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2845,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3826,Z919,Z919⟩,Z1471,Z2195⟩,⟨⟨Z424,(R u57 Z3010 57),Z424,Z424⟩,⟨(R Z1051 u69 69),Z3939,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1575,Z2365⟩,⟨⟨Z563,Z3384,Z563,Z563⟩,⟨Z1213,(R Z4011 u62 62),Z1213,Z1213⟩,(R u36 Z1748 36),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z727 71),Z3595,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1360,Z4085,Z1360,Z1360⟩,(R u7 Z1967 7),Z2713⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2868,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z949,Z3875,Z949,Z949⟩,Z1508,Z2223⟩,⟨⟨(R Z472 u106 106),(R u57 Z3123 57),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1097 70),(R Z3957 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1608,(R Z2404 u48 48)⟩,⟨⟨Z599,Z3437,Z599,Z599⟩,⟨(R u121 Z1257 121),(R Z4029 u60 60),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1797 u100 100),(R u50 Z2566 50)⟩,⟨⟨Z781,Z3654,Z781,Z781⟩,⟨Z1389,(R Z4114 u106 106),Z1389,Z1389⟩,(R u71 Z2004 71),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2804 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z3733,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1420,(R Z4137 u60 60),Z1420,Z1420⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2907 u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z987,Z3907,Z987,Z987⟩,Z1535,Z2297⟩,⟨⟨Z512,(R (R (R Z3260 u123 123) u125 125) u128 128),Z512,Z512⟩,⟨(R u71 Z1148 71),Z3979,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1639 u128 128),Z2432⟩,⟨⟨(R u6 Z650 6),Z3508,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1307,(R Z4052 u106 106),Z1307,Z1307⟩,Z1890,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u114 114),Z3784,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1452,(R Z4160 u62 62),Z1452,Z1452⟩,Z2141⟩,⟨⟨Z391,(R u57 Z2925 57),Z391,Z391⟩,⟨(R Z1025 u5 5),Z3927,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1561,(R Z2325 u125 125)⟩,⟨⟨Z538,Z3335,Z538,Z538⟩,⟨Z1190,Z3997,Z1190,Z1190⟩,(R u36 Z1695 36),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3568,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1344,Z4071,Z1344,Z1344⟩,(R u70 Z1938 70),Z2682⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2850,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z926,Z3830,Z926,Z926⟩,(R Z1479 u125 125),Z2201⟩,⟨⟨Z433,(R u57 Z3014 57),Z433,Z433⟩,⟨(R u6 Z1060 6),Z3943,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1581,(R Z2377 u106 106)⟩,⟨⟨Z568,Z3408,Z568,Z568⟩,⟨(R u57 Z1225 57),Z4015,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u36 Z1754 36),(R u121 Z2531 121)⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨(R Z1372 u123 123),Z4089,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1976 7),Z2727⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2880,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3883,Z954,Z954⟩,Z1512,(R u36 Z2238 36)⟩,⟨⟨Z478,(R (R (R Z3206 u122 122) u125 125) u128 128),Z478,Z478⟩,⟨(R u70 Z1103 70),Z3961,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1613,Z2412⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,⟨Z1263,Z4033,Z1263,Z1263⟩,(R u36 Z1820 36),Z2607⟩,⟨⟨Z789,Z3663,Z789,Z789⟩,⟨Z1404,(R Z4119 u106 106),Z1404,Z1404⟩,(R u36 Z2023 36),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3741,Z845,Z845⟩,⟨Z1428,(R Z4142 u48 48),Z1428,Z1428⟩,(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2911 u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z992,Z3911,Z992,Z992⟩,Z1539,Z2302⟩,⟨⟨Z521,Z3317,Z521,Z521⟩,⟨(R u71 Z1155 71),Z3983,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1655 1),Z2463⟩,⟨⟨(R u70 Z667 70),Z3514,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),Z4057,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),(R u50 Z2648 50)⟩⟩,⟨⟨⟨Z88,Z2836,Z88,Z88⟩,⟨Z898,Z3791,Z898,Z898⟩,⟨Z1456,Z4164,Z1456,Z1456⟩,Z2175⟩,⟨⟨(R u65 Z403 65),(R u57 Z2929 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1034,Z3931,Z1034,Z1034⟩,Z1565,Z2329⟩,⟨⟨Z551,Z3352,Z551,Z551⟩,⟨Z1196,Z4003,Z1196,Z1196⟩,(R u36 Z1704 36),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z706 7),Z3574,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1348,(R Z4075 u62 62),Z1348,Z1348⟩,(R u70 Z1946 70),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2856,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z933,Z3837,Z933,Z933⟩,Z1483,Z2209⟩,⟨⟨Z442,(R (R (R Z3100 u122 122) u123 123) u128 128),Z442,Z442⟩,⟨(R u6 Z1073 6),Z3947,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1585,Z2382⟩,⟨⟨Z575,Z3422,Z575,Z575⟩,⟨(R u57 Z1232 57),Z4019,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1772,(R u50 Z2548 50)⟩,⟨⟨(R Z761 u48 48),Z3617,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1376,(R Z4094 u48 48),Z1376,Z1376⟩,(R u71 Z1991 71),Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2884,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3895,Z972,Z972⟩,Z1517,Z2268⟩,⟨⟨Z486,Z3211,Z486,Z486⟩,⟨(R u7 Z1116 7),Z3967,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1618,Z2416⟩,⟨⟨Z618,Z3467,Z618,Z618⟩,⟨Z1277,Z4038,Z1277,Z1277⟩,Z1852,Z2619⟩,⟨⟨(R u1 Z798 1),Z3707,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1408,Z4123,Z1408,Z1408⟩,Z2051,(R u50 Z2766 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3757,Z856,Z856⟩,⟨Z1436,(R Z4146 u48 48),Z1436,Z1436⟩,(R Z2112 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2917 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,(R Z3917 u106 106),Z1000,Z1000⟩,Z1544,Z2307⟩,⟨⟨Z526,Z3321,Z526,Z526⟩,⟨Z1168,Z3987,Z1168,Z1168⟩,(R u65 Z1676 65),Z2470⟩,⟨⟨(R u70 Z674 70),Z3521,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,(R Z4061 u62 62),Z1322,Z1322⟩,(R u6 Z1912 6),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3805,Z905,Z905⟩,Z1462,Z2190⟩,⟨⟨(R u65 Z411 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1041,(R Z3935 u62 62),Z1041,Z1041⟩,Z1570,Z2357⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,⟨Z1204,Z4007,Z1204,Z1204⟩,(R (R (R Z1743 u100 100) u106 106) u114 114),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,(R u70 Z1951 70),Z2704⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z942,Z3854,Z942,Z942⟩,Z1492,(R Z2219 u123 123)⟩,⟨⟨Z450,(R u57 Z3116 57),Z450,Z450⟩,⟨(R u70 Z1089 70),Z3951,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1590,Z2396⟩,⟨⟨Z580,Z3432,Z580,Z580⟩,⟨(R u121 Z1249 121),(R Z4024 u48 48),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1789,(R u50 Z2562 50)⟩,⟨⟨Z772,Z3629,Z772,Z772⟩,⟨Z1381,(R Z4099 u60 60),Z1381,Z1381⟩,(R u71 Z1999 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2889,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z976,Z3899,Z976,Z976⟩,Z1522,Z2277⟩,⟨⟨Z496,Z3233,Z496,Z496⟩,⟨(R u7 Z1126 7),Z3971,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1625,Z2421⟩,⟨⟨(R Z628 u69 69),Z3479,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1292,Z4043,Z1292,Z1292⟩,(R Z1874 u5 5),Z2624⟩,⟨⟨(R u1 Z808 1),Z3713,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1412,Z4128,Z1412,Z1412⟩,(R Z2063 u100 100),Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2800 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3721,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1417,Z4134,Z1417,Z1417⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z311 71),Z2901,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z982,Z3904,Z982,Z982⟩,Z1531,Z2289⟩,⟨⟨Z506,Z3257,Z506,Z506⟩,⟨(R u71 Z1142 71),(R Z3976 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1636 u128 128),Z2429⟩,⟨⟨(R u6 Z638 6),Z3501,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1297,Z4048,Z1297,Z1297⟩,Z1884,Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2820,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3780,Z873,Z873⟩,⟨Z1449,Z4157,Z1449,Z1449⟩,Z2138⟩,⟨⟨(R u1 Z379 1),(R u57 Z2922 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z3922,Z1013,Z1013⟩,Z1550,Z2317⟩,⟨⟨Z533,Z3328,Z533,Z533⟩,⟨Z1181,(R Z3994 u106 106),Z1181,Z1181⟩,(R u65 Z1685 65),(R Z2482 u128 128)⟩,⟨⟨Z686,Z3563,Z686,Z686⟩,⟨Z1336,Z4067,Z1336,Z1336⟩,(R u6 Z1923 6),(R u36 Z2666 36)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2846,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z921,Z3827,Z921,Z921⟩,(R Z1476 u125 125),Z2197⟩,⟨⟨Z425,(R u57 Z3011 57),Z425,Z425⟩,⟨(R Z1053 u69 69),Z3940,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1576,Z2369⟩,⟨⟨Z564,Z3385,Z564,Z564⟩,⟨Z1216,(R Z4012 u62 62),Z1216,Z1216⟩,(R u36 Z1749 36),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z729 71),Z3596,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1365,Z4086,Z1365,Z1365⟩,(R u7 Z1971 7),Z2716⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2869,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z950,Z3880,Z950,Z950⟩,Z1509,(R u36 Z2225 36)⟩,⟨⟨(R Z473 u106 106),(R u57 Z3124 57),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1099 70),(R Z3958 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1609,Z2409⟩,⟨⟨(R Z601 u5 5),Z3439,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1258 121),(R Z4030 u62 62),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u36 Z1800 36),(R u50 Z2567 50)⟩,⟨⟨Z784,Z3656,Z784,Z784⟩,⟨Z1392,(R (R Z4115 u48 48) u106 106),Z1392,Z1392⟩,Z2005,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2805 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3735,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1421,(R Z4138 u62 62),Z1421,Z1421⟩,(R u57 Z2081 57)⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z988,Z3908,Z988,Z988⟩,Z1536,Z2299⟩,⟨⟨Z513,(R (R Z3262 u123 123) u128 128),Z513,Z513⟩,⟨(R u71 Z1150 71),Z3980,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1640,Z2433⟩,⟨⟨(R u6 Z651 6),Z3509,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1309,Z4053,Z1309,Z1309⟩,Z1892,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u114 114),Z3786,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1453,Z4161,Z1453,Z1453⟩,Z2142⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z3928,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1562,(R Z2326 u125 125)⟩,⟨⟨Z540,Z3337,Z540,Z540⟩,⟨Z1191,Z3998,Z1191,Z1191⟩,(R u50 (R u36 Z1696 36) 50),(R Z2486 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3569,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1345,Z4072,Z1345,Z1345⟩,(R u70 Z1940 70),Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2853,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3832,Z928,Z928⟩,(R Z1480 u125 125),Z2203⟩,⟨⟨Z434,(R u57 Z3015 57),Z434,Z434⟩,⟨(R u6 Z1063 6),Z3944,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1582,(R Z2378 u106 106)⟩,⟨⟨Z569,Z3410,Z569,Z569⟩,⟨(R u57 Z1226 57),Z4016,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨Z739,Z3614,Z739,Z739⟩,⟨(R Z1373 u123 123),(R Z4091 u106 106),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),Z2729⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2881,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3884,Z958,Z958⟩,Z1513,Z2255⟩,⟨⟨Z480,(R (R (R Z3207 u122 122) u125 125) u128 128),Z480,Z480⟩,⟨Z1105,Z3962,Z1105,Z1105⟩,Z1614,Z2413⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,⟨Z1269,Z4034,Z1269,Z1269⟩,(R u36 Z1823 36),Z2615⟩,⟨⟨Z791,Z3665,Z791,Z791⟩,⟨Z1405,(R (R Z4120 u60 60) u106 106),Z1405,Z1405⟩,(R Z2035 u48 48),(R u50 Z2759 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3749,Z847,Z847⟩,⟨Z1430,(R Z4143 u48 48),Z1430,Z1430⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2914 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z993,Z3912,Z993,Z993⟩,Z1540,Z2303⟩,⟨⟨Z522,Z3318,Z522,Z522⟩,⟨(R u71 Z1156 71),Z3984,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1659 1),Z2465⟩,⟨⟨(R u70 Z668 70),Z3515,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),Z4058,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1902 u69 69),(R u50 (R u36 Z2650 36) 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3792,Z900,Z900⟩,⟨Z1457,(R (R Z4165 u60 60) u62 62),Z1457,Z1457⟩,Z2177⟩,⟨⟨(R u65 Z405 65),(R u121 Z2942 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z3932,Z1035,Z1035⟩,Z1566,Z2334⟩,⟨⟨Z552,Z3353,Z552,Z552⟩,⟨Z1198,Z4004,Z1198,Z1198⟩,(R u50 (R u36 Z1705 36) 50),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z709,Z3575,Z709,Z709⟩,⟨Z1349,Z4076,Z1349,Z1349⟩,(R u70 Z1947 70),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2857,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3839,Z935,Z935⟩,Z1484,Z2211⟩,⟨⟨Z443,(R (R (R Z3101 u122 122) u123 123) u128 128),Z443,Z443⟩,⟨(R u6 Z1076 6),Z3948,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1586,Z2393⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,⟨(R u57 Z1234 57),(R Z4021 u106 106),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1783,(R u50 Z2553 50)⟩,⟨⟨(R Z763 u48 48),Z3618,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1377,Z4096,Z1377,Z1377⟩,(R u71 Z1993 71),Z2739⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2885,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3896,Z973,Z973⟩,Z1518,(R (R Z2271 u100 100) u106 106)⟩,⟨⟨Z490,Z3219,Z490,Z490⟩,⟨(R u7 Z1120 7),Z3968,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1619,Z2418⟩,⟨⟨Z622,Z3469,Z622,Z622⟩,⟨Z1283,Z4039,Z1283,Z1283⟩,Z1860,Z2620⟩,⟨⟨(R u1 Z800 1),Z3708,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1409,(R Z4124 u48 48),Z1409,Z1409⟩,(R Z2059 u100 100),(R Z2777 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z858 50),Z3763,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1439,Z4153,Z1439,Z1439⟩,Z2126⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2918 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,(R Z3918 u106 106),Z1001,Z1001⟩,Z1545,Z2309⟩,⟨⟨Z527,Z3322,Z527,Z527⟩,⟨Z1170,Z3988,Z1170,Z1170⟩,(R u65 Z1679 65),Z2472⟩,⟨⟨(R u70 Z676 70),Z3522,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1328,Z4062,Z1328,Z1328⟩,(R u6 Z1914 6),(R u36 Z2657 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3806,Z907,Z907⟩,Z1465,Z2191⟩,⟨⟨(R u65 Z412 65),(R u57 (R u50 Z2954 50) 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1043,(R Z3936 u62 62),Z1043,Z1043⟩,Z1571,Z2358⟩,⟨⟨Z559,Z3376,Z559,Z559⟩,⟨Z1207,Z4008,Z1207,Z1207⟩,(R (R Z1744 u106 106) u114 114),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1354,Z4081,Z1354,Z1354⟩,Z1952,Z2706⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2862,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z945,Z3861,Z945,Z945⟩,Z1493,(R Z2220 u123 123)⟩,⟨⟨Z453,(R u57 Z3117 57),Z453,Z453⟩,⟨(R u70 Z1091 70),Z3952,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1595,Z2398⟩,⟨⟨Z586,Z3433,Z586,Z586⟩,⟨(R u121 Z1251 121),Z4026,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1794 u100 100),(R u50 Z2563 50)⟩,⟨⟨Z775,Z3645,Z775,Z775⟩,⟨Z1383,(R Z4100 u62 62),Z1383,Z1383⟩,(R u71 Z2000 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2891,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z977,Z3900,Z977,Z977⟩,Z1523,Z2278⟩,⟨⟨Z500,Z3234,Z500,Z500⟩,⟨(R u7 Z1127 7),Z3972,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1627,Z2422⟩,⟨⟨(R Z631 u69 69),Z3488,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1293,Z4044,Z1293,Z1293⟩,(R Z1875 u5 5),Z2626⟩,⟨⟨(R u1 Z811 1),Z3715,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1413,(R Z4129 u60 60),Z1413,Z1413⟩,Z2064,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2801 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3722,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1418,Z4135,Z1418,Z1418⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z312 71),Z2904,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z984,Z3905,Z984,Z984⟩,Z1533,Z2291⟩,⟨⟨Z507,(R (R (R Z3258 u123 123) u125 125) u128 128),Z507,Z507⟩,⟨(R u71 Z1144 71),Z3977,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1637 u128 128),Z2430⟩,⟨⟨(R u6 Z647 6),Z3503,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1298,Z4049,Z1298,Z1298⟩,Z1886,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2821,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3782,Z876,Z876⟩,⟨Z1450,Z4158,Z1450,Z1450⟩,Z2139⟩,⟨⟨(R u1 Z385 1),(R u57 Z2923 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,(R Z3923 u48 48),Z1019,Z1019⟩,Z1552,Z2320⟩,⟨⟨Z534,Z3331,Z534,Z534⟩,⟨Z1186,Z3995,Z1186,Z1186⟩,Z1687,Z2483⟩,⟨⟨(R u7 Z688 7),Z3564,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1339,Z4068,Z1339,Z1339⟩,(R u6 Z1925 6),Z2678⟩⟩,⟨⟨⟨Z162,Z2847,Z162,Z162⟩,⟨Z924,Z3828,Z924,Z924⟩,(R Z1477 u125 125),Z2198⟩,⟨⟨Z428,(R u57 Z3012 57),Z428,Z428⟩,⟨(R Z1054 u69 69),Z3941,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1578,Z2371⟩,⟨⟨Z565,Z3386,Z565,Z565⟩,⟨(R u57 Z1220 57),Z4013,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1751 36),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z730 71),Z3598,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1370 u123 123),(R Z4087 u60 60),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1973 7),Z2721⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2874,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3881,Z951,Z951⟩,Z1510,Z2227⟩,⟨⟨Z474,Z3204,Z474,Z474⟩,⟨(R u70 Z1100 70),Z3959,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1610,Z2410⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),Z4031,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u36 Z1803 36),Z2594⟩,⟨⟨Z786,Z3658,Z786,Z786⟩,⟨Z1402,(R Z4117 u106 106),Z1402,Z1402⟩,Z2011,(R u50 Z2754 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3737,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1422,Z4139,Z1422,Z1422⟩,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2909 u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z989,Z3909,Z989,Z989⟩,Z1537,Z2300⟩,⟨⟨Z516,(R (R Z3263 u123 123) u125 125),Z516,Z516⟩,⟨(R u71 Z1152 71),Z3981,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1647 1),Z2434⟩,⟨⟨(R u70 Z661 70),Z3510,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z4054,Z1312,Z1312⟩,Z1895,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2834,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u114 114),Z3787,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1454,(R Z4162 u60 60),Z1454,Z1454⟩,Z2143⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z3929,Z1031,Z1031⟩,Z1563,(R Z2327 u125 125)⟩,⟨⟨Z545,Z3339,Z545,Z545⟩,⟨Z1193,(R Z3999 u48 48),Z1193,Z1193⟩,(R u50 Z1699 50),(R Z2487 u128 128)⟩,⟨⟨(R u7 Z703 7),Z3570,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1346,Z4073,Z1346,Z1346⟩,(R u70 Z1941 70),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2854,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3833,Z929,Z929⟩,Z1481,Z2205⟩,⟨⟨Z437,Z3098,Z437,Z437⟩,⟨(R u6 Z1069 6),Z3945,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1583,(R Z2380 u106 106)⟩,⟨⟨Z571,Z3415,Z571,Z571⟩,⟨(R u57 Z1229 57),Z4017,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1760,(R Z2537 u114 114)⟩,⟨⟨Z745,Z3615,Z745,Z745⟩,⟨(R Z1374 u123 123),Z4092,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1978 7),Z2730⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2882,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z961,Z3885,Z961,Z961⟩,Z1514,Z2256⟩,⟨⟨Z481,(R (R Z3209 u122 122) u125 125),Z481,Z481⟩,⟨Z1110,(R Z3963 u48 48),Z1110,Z1110⟩,Z1615,Z2414⟩,⟨⟨Z613,Z3462,Z613,Z613⟩,⟨Z1271,Z4035,Z1271,Z1271⟩,(R u36 Z1824 36),Z2616⟩,⟨⟨Z792,Z3689,Z792,Z792⟩,⟨Z1406,(R (R Z4121 u62 62) u106 106),Z1406,Z1406⟩,Z2039,(R u50 Z2760 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z849 50),Z3754,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1431,(R (R Z4144 u48 48) u60 60),Z1431,Z1431⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2915 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3913,Z998,Z998⟩,Z1541,Z2304⟩,⟨⟨Z524,Z3319,Z524,Z524⟩,⟨Z1158,Z3985,Z1158,Z1158⟩,Z1661,Z2466⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),Z4059,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1903 u69 69),(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2838,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3801,Z902,Z902⟩,⟨Z1459,(R Z4166 u60 60),Z1459,Z1459⟩,Z2183⟩,⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1037,(R Z3933 u60 60),Z1037,Z1037⟩,Z1567,Z2336⟩,⟨⟨Z553,Z3372,Z553,Z553⟩,⟨Z1200,Z4005,Z1200,Z1200⟩,(R u50 (R u36 Z1707 36) 50),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1350,Z4077,Z1350,Z1350⟩,(R u70 Z1949 70),Z2700⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2858,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z937,Z3840,Z937,Z937⟩,Z1486,Z2214⟩,⟨⟨Z446,(R (R Z3102 u122 122) u123 123),Z446,Z446⟩,⟨(R u6 Z1077 6),Z3949,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1587,Z2394⟩,⟨⟨Z578,Z3425,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4022,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1784,(R u50 Z2554 50)⟩,⟨⟨Z769,Z3619,Z769,Z769⟩,⟨Z1378,Z4097,Z1378,Z1378⟩,(R u71 Z1994 71),Z2742⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2886,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z974,Z3897,Z974,Z974⟩,Z1519,(R (R Z2273 u100 100) u106 106)⟩,⟨⟨Z493,Z3227,Z493,Z493⟩,⟨(R u7 Z1122 7),Z3969,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1621,Z2419⟩,⟨⟨Z625,Z3470,Z625,Z625⟩,⟨Z1290,(R Z4040 u48 48),Z1290,Z1290⟩,Z1866,Z2621⟩,⟨⟨(R u1 Z804 1),Z3710,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1410,Z4126,Z1410,Z1410⟩,(R Z2060 u100 100),Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z860 50),Z3775,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1444,Z4154,Z1444,Z1444⟩,Z2128⟩,⟨⟨(R u1 Z370 1),(R u57 Z2919 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z3919,Z1002,Z1002⟩,Z1546,Z2311⟩,⟨⟨Z528,Z3323,Z528,Z528⟩,⟨Z1172,Z3989,Z1172,Z1172⟩,(R u65 Z1681 65),Z2474⟩,⟨⟨(R u70 Z677 70),Z3524,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1330,Z4063,Z1330,Z1330⟩,(R u6 Z1918 6),(R u50 (R u36 Z2659 36) 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2843,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3817,Z913,Z913⟩,Z1466,Z2193⟩,⟨⟨Z417,(R u57 (R u50 Z2955 50) 57),Z417,Z417⟩,⟨Z1045,Z3937,Z1045,Z1045⟩,Z1572,Z2359⟩,⟨⟨Z560,Z3380,Z560,Z560⟩,⟨Z1210,(R Z4009 u60 60),Z1210,Z1210⟩,(R (R (R Z1745 u100 100) u106 106) u114 114),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1356,(R Z4082 u48 48),Z1356,Z1356⟩,Z1958,Z2707⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2863,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3866,Z947,Z947⟩,(R Z1505 u62 62),(R Z2221 u123 123)⟩,⟨⟨Z459,(R u57 Z3118 57),Z459,Z459⟩,⟨(R u70 Z1093 70),Z3953,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1601,Z2399⟩,⟨⟨Z590,Z3434,Z590,Z590⟩,⟨(R u121 Z1252 121),Z4027,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1795 u100 100),(R u50 Z2564 50)⟩,⟨⟨Z777,Z3652,Z777,Z777⟩,⟨Z1386,Z4101,Z1386,Z1386⟩,(R u71 Z2002 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2892,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3901,Z978,Z978⟩,Z1525,Z2280⟩,⟨⟨Z501,Z3235,Z501,Z501⟩,⟨(R u7 Z1129 7),(R Z3973 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1630,Z2424⟩,⟨⟨(R Z632 u69 69),Z3491,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1294,(R Z4045 u60 60),Z1294,Z1294⟩,Z1880,Z2627⟩,⟨⟨Z814,Z3716,Z814,Z814⟩,⟨Z1414,(R Z4130 u62 62),Z1414,Z1414⟩,(R u57 Z2067 57),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2802 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3724,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1419,Z4136,Z1419,Z1419⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z313 71),(R Z2906 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z3906,Z986,Z986⟩,Z1534,Z2294⟩,⟨⟨Z510,(R (R (R Z3259 u123 123) u125 125) u128 128),Z510,Z510⟩,⟨(R u71 Z1146 71),Z3978,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1638 u128 128),Z2431⟩,⟨⟨(R u6 Z648 6),Z3505,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1306,Z4050,Z1306,Z1306⟩,Z1889,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3783,Z882,Z882⟩,⟨Z1451,(R Z4159 u60 60),Z1451,Z1451⟩,Z2140⟩,⟨⟨(R u1 Z386 1),(R u57 Z2924 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,(R Z3924 u48 48),Z1022,Z1022⟩,Z1553,(R Z2323 u125 125)⟩,⟨⟨Z537,Z3333,Z537,Z537⟩,⟨Z1187,Z3996,Z1187,Z1187⟩,Z1693,(R Z2484 u128 128)⟩,⟨⟨(R u7 Z691 7),Z3566,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1342,(R Z4069 u48 48),Z1342,Z1342⟩,(R u70 Z1935 70),Z2680⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2849,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z925,Z3829,Z925,Z925⟩,(R Z1478 u125 125),Z2200⟩,⟨⟨Z431,(R u57 Z3013 57),Z431,Z431⟩,⟨Z1057,Z3942,Z1057,Z1057⟩,Z1579,(R Z2376 u106 106)⟩,⟨⟨Z566,Z3390,Z566,Z566⟩,⟨(R u57 Z1223 57),Z4014,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u36 Z1752 36),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z732 71),Z3602,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1371 u123 123),(R Z4088 u62 62),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1974 7),Z2722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2875,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3882,Z952,Z952⟩,Z1511,(R u36 Z2232 36)⟩,⟨⟨Z477,(R (R (R Z3205 u122 122) u125 125) u128 128),Z477,Z477⟩,⟨(R u70 Z1102 70),Z3960,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1612,Z2411⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4032,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u36 Z1817 36),Z2601⟩,⟨⟨Z787,Z3660,Z787,Z787⟩,⟨Z1403,(R Z4118 u106 106),Z1403,Z1403⟩,(R u36 Z2017 36),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2807,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3739,Z840,Z840⟩,⟨Z1427,(R Z4141 u48 48),Z1427,Z1427⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2910 u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z3910,Z990,Z990⟩,Z1538,Z2301⟩,⟨⟨Z519,Z3273,Z519,Z519⟩,⟨(R u71 Z1153 71),Z3982,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1650 1),Z2462⟩,⟨⟨(R u70 Z664 70),Z3512,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),(R Z4055 u48 48),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2835,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u114 114),Z3789,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1455,(R Z4163 u62 62),Z1455,Z1455⟩,Z2170⟩,⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z3930,Z1032,Z1032⟩,Z1564,(R Z2328 u125 125)⟩,⟨⟨Z550,Z3341,Z550,Z550⟩,⟨Z1194,(R Z4000 u48 48),Z1194,Z1194⟩,(R u50 Z1701 50),Z2488⟩,⟨⟨(R u7 Z704 7),Z3572,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1347,(R Z4074 u60 60),Z1347,Z1347⟩,(R u70 Z1944 70),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2855,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3835,Z931,Z931⟩,Z1482,Z2207⟩,⟨⟨Z440,(R (R (R Z3099 u122 122) u123 123) u128 128),Z440,Z440⟩,⟨(R u6 Z1071 6),Z3946,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1584,(R Z2381 u106 106)⟩,⟨⟨Z574,Z3417,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4018,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1763,(R u50 Z2547 50)⟩,⟨⟨Z751,Z3616,Z751,Z751⟩,⟨Z1375,Z4093,Z1375,Z1375⟩,(R u71 Z1988 71),Z2733⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2883,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3886,Z963,Z963⟩,Z1516,Z2259⟩,⟨⟨Z484,(R (R Z3210 u122 122) u128 128),Z484,Z484⟩,⟨(R u7 Z1113 7),(R Z3964 u48 48),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1616,Z2415⟩,⟨⟨Z616,Z3463,Z616,Z616⟩,⟨Z1274,(R Z4037 u106 106),Z1274,Z1274⟩,(R u36 Z1825 36),Z2618⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1407,(R Z4122 u106 106),Z1407,Z1407⟩,Z2045,(R u50 Z2765 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z854 50),Z3756,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1434,(R (R Z4145 u48 48) u62 62),Z1434,Z1434⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2916 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,Z3914,Z999,Z999⟩,Z1543,Z2306⟩,⟨⟨Z525,Z3320,Z525,Z525⟩,⟨Z1163,Z3986,Z1163,Z1163⟩,(R u65 Z1673 65),Z2468⟩,⟨⟨(R u70 Z673 70),Z3519,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),(R Z4060 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,(R u36 Z2653 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3803,Z903,Z903⟩,⟨Z1460,(R Z4167 u62 62),Z1460,Z1460⟩,Z2188⟩,⟨⟨(R u65 Z409 65),(R u121 Z2944 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1039,(R Z3934 u60 60),Z1039,Z1039⟩,Z1569,(R (R Z2353 u48 48) u62 62)⟩,⟨⟨Z554,Z3373,Z554,Z554⟩,⟨Z1202,Z4006,Z1202,Z1202⟩,(R u50 Z1710 50),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1351,(R Z4079 u106 106),Z1351,Z1351⟩,(R u70 Z1950 70),Z2703⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2859,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z939,Z3841,Z939,Z939⟩,Z1487,(R Z2217 u123 123)⟩,⟨⟨Z448,(R (R Z3104 u122 122) u128 128),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3950,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1589,Z2395⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,⟨(R u121 Z1246 121),Z4023,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1786,(R u50 Z2560 50)⟩,⟨⟨Z771,Z3620,Z771,Z771⟩,⟨Z1380,Z4098,Z1380,Z1380⟩,(R u71 Z1997 71),Z2745⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2888,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z975,Z3898,Z975,Z975⟩,Z1520,Z2276⟩,⟨⟨Z495,Z3232,Z495,Z495⟩,⟨(R u7 Z1124 7),Z3970,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1624,Z2420⟩,⟨⟨(R Z627 u69 69),Z3472,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1291,Z4042,Z1291,Z1291⟩,Z1869,Z2623⟩,⟨⟨(R u1 Z806 1),Z3712,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,(R Z2062 u100 100),Z2782⟩⟩⟩,⟨⟨⟨⟨Z35,Z2818,Z35,Z35⟩,⟨(R u50 Z863 50),Z3776,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1445,(R Z4155 u60 60),Z1445,Z1445⟩,Z2130⟩,⟨⟨(R u1 Z373 1),(R u57 Z2920 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z3920,Z1003,Z1003⟩,Z1547,Z2313⟩,⟨⟨Z529,Z3324,Z529,Z529⟩,⟨Z1174,Z3990,Z1174,Z1174⟩,(R u65 Z1682 65),Z2476⟩,⟨⟨(R u70 Z679 70),Z3545,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1332,Z4064,Z1332,Z1332⟩,(R u6 Z1920 6),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2844,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3823,Z916,Z916⟩,Z1468,Z2194⟩,⟨⟨Z421,(R u57 Z2956 57),Z421,Z421⟩,⟨Z1048,Z3938,Z1048,Z1048⟩,Z1573,Z2363⟩,⟨⟨Z562,Z3382,Z562,Z562⟩,⟨Z1212,(R Z4010 u60 60),Z1212,Z1212⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1359,Z4084,Z1359,Z1359⟩,(R u7 Z1965 7),Z2712⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2867,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z948,Z3868,Z948,Z948⟩,(R Z1506 u62 62),(R Z2222 u123 123)⟩,⟨⟨(R Z469 u106 106),(R u57 Z3122 57),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1095 70),Z3954,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1603,Z2401⟩,⟨⟨Z596,Z3436,Z596,Z596⟩,⟨(R u121 Z1255 121),Z4028,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1796 u100 100),(R u50 Z2565 50)⟩,⟨⟨Z778,Z3653,Z778,Z778⟩,⟨Z1387,(R Z4113 u106 106),Z1387,Z1387⟩,(R u71 Z2003 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2897,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z3902,Z979,Z979⟩,Z1526,Z2285⟩,⟨⟨Z503,Z3236,Z503,Z503⟩,⟨(R u7 Z1130 7),(R Z3974 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1634,Z2425⟩,⟨⟨Z633,Z3498,Z633,Z633⟩,⟨Z1295,(R Z4046 u62 62),Z1295,Z1295⟩,Z1881,Z2630⟩,⟨⟨(R u65 Z821 65),Z3718,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1415,Z4131,Z1415,Z1415⟩,(R u57 Z2070 57),Z2793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
