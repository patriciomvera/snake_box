import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144052860663316666) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 123709890977949)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 11953868503918561476612) (lf 6913040483)) (node (node (lf 86871620378758) (lf 3375413) (lf 86871620378758) (lf 86871620378758)) (node (lf 434227) (lf 136354475212896) (lf 434227) (lf 434227)) (lf 1695823) (lf 1621361843598311524)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 120960574849172) (lf 16040911055))) (node (node (node (lf 73733) (lf 1153060609606779068) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 12080701492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260913) (lf 9298167940976811278492)) (node (node (lf 1712273) (lf 3227913) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (lf 12027736546106338197510) (lf 57731139264549)) (node (node (lf 828750302635278472) (lf 3522875) (lf 828750302635278472) (lf 828750302635278472)) (lf 33538661834789) (lf 14966972615) (lf 16712016101)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 8120967253) (lf 17248919785))) (node (node (node (lf 1630343) (lf 140204578824383) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 16644104312) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728441) (lf 123710025195727)) (node (node (lf 14161240211) (lf 3227925) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 105565599039546) (lf 4228243499) (lf 4228243499)) (lf 127556637982856) (lf 1044961022799544484)) (node (node (lf 120407194820755) (lf 3293515) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 6107603027) (lf 6644391979)) (node (node (lf 123708011454617) (lf 3506557) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 12765570287405265141786) (lf 679987))) (node (node (node (lf 1417349) (lf 141304358969537) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 14228267092) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 12986944728738600452128)) (node (node (lf 99516339658901) (lf 3162407) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 135805324288167)) (node (node (lf 6241624093) (lf 3440987) (lf 6241624093) (lf 6241624093)) (lf 136902151184537) (lf 5704933397) (lf 15906676941)) (node (node (lf 11476967587) (lf 10201636888) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 53332555816989) (lf 139654621749478)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598770236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 16644087928) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 139103053766861)) (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 102266125508770) (lf 119856968712216) (lf 102266125508770) (lf 102266125508770)) (lf 117111747289283) (lf 843875)) (node (node (lf 1677910037) (lf 3506485) (lf 1677910037) (lf 1677910037)) (node (lf 483379) (lf 136354743648356) (lf 483379) (lf 483379)) (lf 6375989323) (lf 136904835916005)) (node (node (lf 4228112407) (lf 3359083) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 778311) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 210015244632158) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 12886007872) (lf 3154452519) (lf 3154452519)) (lf 11806208975238779502624) (lf 6510338139)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 50031738724379) (lf 3375425) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 1513254010252525584) (lf 16712016041)) (node (node (lf 53330676293663) (lf 3424633) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 1794139) (lf 17248886993))) (node (node (node (lf 11342651529) (lf 9445881521099734106334) (lf 11342651529) (lf 11342651529)) (node (lf 57727112241189) (lf 17046757502) (lf 57727112241189) (lf 57727112241189)) (lf 106115288670369) (lf 140202833862815)) (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (lf 50032947060803) (lf 61029942616163)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463464470) (lf 680003) (lf 1630362445313294378)) (node (node (lf 8265006124671490523280) (lf 3408255) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399665309) (lf 121510733373595) (lf 2023635))) (node (node (node (lf 1679533) (lf 17249050873) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 15033573472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 6641530511650192507012) (lf 3424553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7315497029) (lf 135805189808295)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (lf 1116998273120764056) (lf 6241820741) (lf 139104127590605)) (node (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 4362592315) (lf 68725718605901) (lf 136905775456441)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 17046741118) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 123709890928797)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 136349643374616) (lf 7315234859) (lf 7315234859)) (lf 15369609413) (lf 811043)) (node (node (lf 101715631349911) (lf 3424567) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 138553901154406) (lf 3959840787) (lf 3959840787)) (lf 7449862223) (lf 1908967)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 5570617367) (lf 17248936173))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 14630838362) (lf 6912598055) (lf 6912598055)) (lf 106115691389105) (lf 8523620447)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 13356277897) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 1712335) (lf 7449976907)) (node (node (lf 87046200935750735069642768) (lf 3539321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311925) (lf 51133398278171) (lf 1153052362330144976))) (node (node (node (lf 630801) (lf 9445881518900173848766) (lf 630801) (lf 630801)) (node (lf 10920940888539839889416) (lf 11275477032) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9445602264933595545760) (lf 1008928926708908190)) (node (node (lf 83417800140907063963435012) (lf 3211553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 6107521091) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3359063) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 14698586323) (lf 7315693645)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 9224371956933029675162) (lf 2056371))) (node (node (node (lf 647185) (lf 17249050817) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 15436226662) (lf 1400875) (lf 1400875)) (lf 14161600707) (lf 141302345474209)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 123159932829786) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 9076843046387410583718)) (node (node (lf 12684861589) (lf 3375461) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 121510330785989) (lf 8523735143)) (node (node (lf 1351717) (lf 12885991488) (lf 1351717) (lf 1351717)) (lf 4362592287) (lf 68725987057693) (lf 136905708339384)))) (node (node (node (node (lf 1597587) (lf 141304224653533) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689374) (lf 139103053717661)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 102265856147496) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 15504007363)) (node (node (lf 6789122479188201341064) (lf 3359035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 139654889193596) (lf 12550824099) (lf 12550824099)) (lf 16040730831) (lf 15638257833)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 696345) (lf 16040927409))) (node (node (node (lf 581639) (lf 141304358887647) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 15301927012) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744817) (lf 69825364451407)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 15637979273) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3342661) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 15101206733) (lf 7315480619)) (node (node (lf 123708011454623) (lf 3391869) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 12765570287955625001034) (lf 1153052362061512880))) (node (node (node (lf 1286289) (lf 141304359002337) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 12483436602) (lf 101716168335525) (lf 101716168335525)) (lf 1597507) (lf 1843297)) (node (node (lf 117108257235091) (lf 3178789) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 13208337187768711561254)) (node (node (lf 4093911069) (lf 3490135) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 14698569875) (lf 68726792429645)) (node (node (lf 6644097059) (lf 1187845) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 1810525) (lf 1126035161941164210))) (node (node (node (lf 647199) (lf 141303956119745) (lf 647199) (lf 647199)) (node (lf 3959775267) (lf 16912621692) (lf 3959775267) (lf 3959775267)) (lf 8338874188302428700867) (lf 9445746397716005126304)) (node (node (lf 188435) (lf 3211569) (lf 188435) (lf 188435)) (node (lf 12953460909) (lf 138553095848026) (lf 12953460909) (lf 12953460909)) (lf 14832738501) (lf 66527500755045)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 120960574963908) (lf 8523735087)) (node (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 105181121531399715324264476) (lf 16980598971))))) (node (node (node (node (node (lf 286727) (lf 2072701) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 15435874309) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 121510733455565)) (node (node (lf 1695889) (lf 3195139) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 827491)) (node (node (lf 86871553228934) (lf 3391797) (lf 86871553228934) (lf 86871553228934)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 1621353597059760168)) (node (node (lf 2080595991) (lf 3539303) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 778323) (lf 16040911023))) (node (node (node (lf 172037) (lf 1139548160517701820) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 9298154428528259072156)) (node (node (lf 1204243) (lf 3260681) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 13893165251) (lf 59930162520101)) (node (node (lf 828750302635262088) (lf 3178813) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538661834773) (lf 16040714439) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 6510256153) (lf 15906709713))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 16912449543) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557105825) (lf 140202833862875)) (node (node (lf 7748434236364146507923) (lf 3277077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 127557309087880) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 5704933443) (lf 1630363545496207434)) (node (node (lf 7084274890716363292816) (lf 3539325) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 122610379350219) (lf 203416228479026))) (node (node (node (lf 1679493) (lf 17249067233) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 14630469649) (lf 101716705222793) (lf 101716705222793)) (lf 6644392003) (lf 123710025212113)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 119860995244116) (lf 35737416622121) (lf 35737416622121)) (lf 6241755211) (lf 131407143526599)) (node (node (lf 10805813403) (lf 3490139) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 51132995625029) (lf 15906676909)) (node (node (lf 12013838499) (lf 11274616837) (lf 12013838499) (lf 12013838499)) (lf 9298010295745849426076) (lf 51133398294605) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 208915598639164) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 16912449541) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 139103053766813)) (node (node (lf 1433759) (lf 3293443) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 2214797333) (lf 3522869) (lf 2214797333) (lf 2214797333)) (node (lf 417827) (lf 138553766936676) (lf 417827) (lf 417827)) (lf 7449731147) (lf 15638257893)) (node (node (lf 6375596055) (lf 3391851) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 778263) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 210015244632126) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 14227767303) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047604256) (lf 53332690034767)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 139649252048936) (lf 15906250925) (lf 15906250925)) (lf 1035941177349128326) (lf 13134550210374361710628)) (node (node (lf 50031738740763) (lf 3408193) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 14027448525) (lf 1908905)) (node (node (lf 35736342732825) (lf 3449251) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 52233044189259) (lf 17248886961))) (node (node (node (lf 6198790635083801870468) (lf 9445881521099734106302) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 10200743953) (lf 57727649128487) (lf 57727649128487)) (lf 141300197630113) (lf 140202699612367)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 6107537483) (lf 61029942616103)) (node (node (lf 981886983818403986) (lf 3375445) (lf 981886983818403986) (lf 981886983818403986)) (lf 170427658059798) (lf 679955) (lf 1630363544824922154)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 122610245066907) (lf 2023603))) (node (node (node (lf 918828892453732484) (lf 141304224751841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 15301640209) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161584323) (lf 123710025113761)) (node (node (lf 7822122132367603810436) (lf 3457321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 136353669906516) (lf 106114751783085) (lf 106114751783085)) (lf 7315628109) (lf 9076870068535266394310)) (node (node (lf 10805813397) (lf 3375457) (lf 10805813397) (lf 10805813397)) (lf 1116994424494424216) (lf 6241820693) (lf 139104127590573)) (node (node (lf 15235080355) (lf 12482723845) (lf 15235080355) (lf 15235080355)) (lf 35738356244511) (lf 68725718605853) (lf 140754200477928)))) (node (node (node (node (lf 1335431) (lf 141304224768221) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 138548666662936) (lf 3288703013) (lf 3288703013)) (lf 15369674949) (lf 15504023779)) (node (node (lf 101715631349909) (lf 3473719) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 139653412798566) (lf 12550840499) (lf 12550840499)) (lf 14027448523) (lf 15638257833)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 1540282755110715414) (lf 16040960209))) (node (node (node (lf 73735) (lf 141304358985967) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 15033171975) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389089) (lf 69825498701903)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382921) (lf 130307497681093)) (node (node (lf 87421711769747) (lf 3457347) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447589) (lf 15101206735) (lf 7449976875)) (node (node (lf 123705863954589) (lf 3187075) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 51133398212635) (lf 1153052362330144944))) (node (node (node (lf 368669) (lf 9408965512754617893054) (lf 368669) (lf 368669)) (node (lf 10920940892388331929608) (lf 12080021521) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 9445602264933595480224) (lf 1144037465621479582)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3408215) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 14295916739) (lf 7315693613)) (node (node (lf 6644080675) (lf 57349) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 9224371956933029609626) (lf 1859795))) (node (node (node (lf 253959) (lf 141304224555201) (lf 253959) (lf 253959)) (node (lf 3959791659) (lf 16643981329) (lf 3959791659) (lf 3959791659)) (lf 15235342531) (lf 1153045214564942032)) (node (node (lf 1677910035) (lf 3244331) (lf 1677910035) (lf 1677910035)) (node (lf 12953460911) (lf 125358956118106) (lf 12953460911) (lf 12953460911)) (lf 14027432133) (lf 9076870068535266164902)) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 121510330785941) (lf 7449927759)) (node (node (lf 29139809902627) (lf 14227767301) (lf 29139809902627) (lf 29139809902627)) (lf 8523358271) (lf 68725718556749) (lf 140754200363192)))) (node (node (node (node (lf 1597603) (lf 141304224653501) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287591070) (lf 9298167940976811344076)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 105564391079976) (lf 7315234853) (lf 7315234853)) (lf 56630151012419) (lf 15504007331)) (node (node (lf 720660063086346376) (lf 3391803) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 13893198023) (lf 16712016101)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 991329) (lf 17248936145))) (node (node (node (lf 1122439) (lf 141304358887615) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 15435874311) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744801) (lf 69825364451359)) (node (node (lf 12013723795) (lf 3326223) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 127557309087940) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 1843409) (lf 7449894987)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 1153051262549885104))) (node (node (node (lf 1417361) (lf 141304359002305) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 12885426193) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 6510338141)) (node (node (lf 99516339626131) (lf 3195173) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 113263389532354) (lf 13208364209916567142438)) (node (node (lf 6241394717) (lf 3539287) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 1744981) (lf 68726792429613)) (node (node (lf 3422904355) (lf 1089553) (lf 3422904355) (lf 3422904355)) (lf 139100905971885) (lf 53332555817045) (lf 17114800375))) (node (node (node (lf 647215) (lf 17248821441) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 17046683665) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 1153045214564843680)) (node (node (lf 253975) (lf 3244337) (lf 253975) (lf 253975)) (node (lf 12953460905) (lf 139652607492186) (lf 12953460905) (lf 12953460905)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 120960574963860) (lf 69826438291535)) (node (node (lf 55528357437477) (lf 15033171973) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 123709890978005) (lf 17114816731))))) (node (node (node (node (node (lf 286739) (lf 68726792364093) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 15436128358) (lf 95119098552483) (lf 95119098552483)) (lf 8523341855) (lf 139103053766869)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 95669055742114) (lf 105563317338136) (lf 95669055742114) (lf 95669055742114)) (lf 14295802051) (lf 6778806339)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 139653010145376) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 1621361843598295080)) (node (node (lf 4228112411) (lf 3211625) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 680007) (lf 17114718415))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 12483354682) (lf 2751782947) (lf 2751782947)) (lf 1441187619047702576) (lf 9298167940976408625308)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 15503777987) (lf 59930430971941)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (lf 1387141674136125476) (lf 16040845519) (lf 15638241449)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 8120868889) (lf 17248919761))) (node (node (node (lf 9739988966106397196292) (lf 140204310257855) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 123710025195679)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (lf 127557309071496) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (lf 4228276263) (lf 5704933395) (lf 1630363545496207402)) (node (node (lf 8264866511433774596240) (lf 3359103) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 138003676373211) (lf 2056439))) (node (node (node (lf 1417373) (lf 17249067201) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 14630920282) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 141302345490653)) (node (node (lf 117110136316053) (lf 3309863) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 123159530176596) (lf 35737416605737) (lf 35737416605737)) (lf 7315497035) (lf 135805726941383)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 51132995624981) (lf 16980484301)) (node (node (lf 15235063971) (lf 11275378728) (lf 15235063971) (lf 15235063971)) (lf 9298023808193998979228) (lf 68725718605909) (lf 25233924200)))) (node (node (node (node (lf 1335429) (lf 1711436585126035516) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 16912523388) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 123709890928845)) (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 6913024035)) (node (node (lf 10330320810210796666888) (lf 3359031) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 417811) (lf 139653278580836) (lf 417811) (lf 417811)) (lf 6375989319) (lf 128108608659625)) (node (node (lf 6375858207) (lf 3441003) (lf 6375858207) (lf 6375858207)) (lf 7010609527555859234970) (lf 581655) (lf 1144045712428351662))) (node (node (node (lf 1351813) (lf 210015244501054) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 14228185172) (lf 6912548903) (lf 6912548903)) (lf 1441187618913386528) (lf 69825498701915)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 14027382981) (lf 13134568224772871192612)) (node (node (lf 50031738707987) (lf 3440961) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136010772) (lf 14027448525) (lf 16712016041)) (node (node (lf 53330676293661) (lf 3473785) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 52233044189211) (lf 15638077617))) (node (node (node (lf 237585) (lf 9445881521099733975230) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 10201735192) (lf 57727649128485) (lf 57727649128485)) (lf 7121298999747529801888) (lf 140202699612319)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 5302214723) (lf 57731273252903)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (lf 170428463366166) (lf 6107586627) (lf 1941613)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 9224371956933029675210) (lf 2056419))) (node (node (node (lf 253969) (lf 141304224751809) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 15302008932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235326147) (lf 141302345474257)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 138552693194836) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 9076870068535266394278)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (lf 1116998273120665752) (lf 5704818709) (lf 1135037413527748780)) (node (node (lf 15235113123) (lf 12483338298) (lf 15235113123) (lf 15235113123)) (lf 69823350956091) (lf 68725987057749) (lf 1153058410315186360)))) (node (node (node (node (lf 1597575) (lf 139105067180253) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1187975) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 139103322218653)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 139648178307096) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 15369789635)) (node (node (lf 101715094446217) (lf 3506487) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 138555109113976) (lf 12148170915) (lf 12148170915)) (lf 14027448519) (lf 16712016103)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 794709) (lf 16040960177))) (node (node (node (lf 188423) (lf 141304358953183) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 15033491552) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 69825498701855)) (node (node (lf 12013707411) (lf 3244303) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (lf 15638077637) (lf 125909316706469)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 15101206733) (lf 7315677259)) (node (node (lf 106113677910169) (lf 3219847) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 52232909905995) (lf 1071986469257216176))) (node (node (node (lf 630813) (lf 141304359002361) (lf 630813) (lf 630813)) (node (lf 10920940892388331913224) (lf 12080783412) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 9445602264933327044768) (lf 1144037465621381278)) (node (node (lf 86321931657363) (lf 3424547) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 13208364209916567371846)) (node (node (lf 6241361947) (lf 3424599) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 14295916691) (lf 8389501005)) (node (node (lf 2886000675) (lf 1089543) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 9224362949183415074970) (lf 1859763))) (node (node (node (lf 647175) (lf 17249018081) (lf 647175) (lf 647175)) (node (lf 3154468899) (lf 16644186232) (lf 3154468899) (lf 3154468899)) (lf 14161633475) (lf 1013431976714698912)) (node (node (lf 2080579607) (lf 3309867) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 126458467762266) (lf 106114751766697) (lf 106114751766697)) (lf 14832771277) (lf 9076870067985174806694)) (node (node (lf 14832607389) (lf 3424613) (lf 14832607389) (lf 14832607389)) (lf 33539064422427) (lf 117112149942421) (lf 7449927727)) (node (node (lf 55528088969251) (lf 14228168788) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956079) (lf 68725718556701) (lf 17114833147)))) (node (node (node (node (lf 873787397950718084) (lf 1153060609606910172) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 11275395112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 8265136760400524181660)) (node (node (lf 1319057) (lf 3178761) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 116559507521576) (lf 7315365933) (lf 7315365933)) (lf 6912794691) (lf 1035953273856082082)) (node (node (lf 828750302635278484) (lf 3440955) (lf 828750302635278484) (lf 828750302635278484)) (lf 837768498751226002) (lf 14966972619) (lf 1908965)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 794649) (lf 17248936113))) (node (node (node (lf 1237127) (lf 141304358756543) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 15436144742) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557171377) (lf 8523604047)) (node (node (lf 14161207443) (lf 3178773) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 114362498449544) (lf 1062977070778040516)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 1728595) (lf 7449894955)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 95509714830349899919622172) (lf 12765570287955624935450) (lf 811091))) (node (node (node (lf 1679505) (lf 17249067257) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 12886089792) (lf 101716168335497) (lf 101716168335497)) (lf 5033730115) (lf 6510338081)) (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 119860593524939) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3359067) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 6241820755) (lf 13429788191944442740780)) (node (node (lf 87650737709102135901454371) (lf 1187973) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 53332555817037) (lf 16712130791))) (node (node (node (lf 9961593105864873607174) (lf 9482770506747171569856) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 17046839422) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 1153045214430625952)) (node (node (lf 87421443301523) (lf 3260721) (lf 87421443301523) (lf 87421443301523)) (node (lf 7084346957107568115856) (lf 125359358771296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906611405) (lf 66527500754985)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 117112082825364) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 15033475168) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 123709890977997) (lf 17114816699))))) (node (node (node (node (node (lf 548899) (lf 208915598770268) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 16643981317) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 121510733455517)) (node (node (lf 1433735) (lf 3227907) (lf 1433735) (lf 1433735)) (node (lf 102266259734699) (lf 116558433779736) (lf 102266259734699) (lf 102266259734699)) (lf 15369543875) (lf 6778806307)) (node (node (lf 18143619768341) (lf 3473717) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 126459138850916) (lf 3557187603) (lf 3557187603)) (lf 5302214727) (lf 15638257893)) (node (node (lf 6375596059) (lf 3228009) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 679959) (lf 17114718383))) (node (node (node (lf 565253) (lf 2089087) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 12885426183) (lf 56627600613411) (lf 56627600613411)) (lf 1441187619047702560) (lf 1826911)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 13134568226422340206660)) (node (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (lf 1387141674136125460) (lf 8781650092566125297862) (lf 2040041)) (node (node (lf 35736342749209) (lf 3408249) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 8120967193) (lf 15906513073))) (node (node (node (lf 9740061023700435124228) (lf 140203773386943) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 17046683655) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 140202833862863)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 1892455)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (lf 170428463464486) (lf 745555) (lf 1630363545496010794)) (node (node (lf 8265006124671624773776) (lf 3383707) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 122610379350171) (lf 2023651))) (node (node (node (lf 1679517) (lf 141304358772929) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 15033171985) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 123710025212065)) (node (node (lf 117110136348821) (lf 3408169) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 125358553464916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3342685) (lf 12684861595) (lf 12684861595)) (lf 1116998273120764072) (lf 46734814781461) (lf 16980484269)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 51133398294557) (lf 141303956299961)))) (node (node (node (node (lf 1597573) (lf 1711436585126035516) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 17046683653) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 139103322218709)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 126454038577176) (lf 4094009387) (lf 4094009387)) (lf 14295867589) (lf 811075)) (node (node (lf 101715094462613) (lf 3408183) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 136354877866086) (lf 3959840803) (lf 3959840803)) (lf 7449731143) (lf 16712016103)) (node (node (lf 10805829787) (lf 3457387) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 6376022039) (lf 16040960233))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 14630469639) (lf 6912532515) (lf 6912532515)) (lf 106115691421881) (lf 53332690034719)) (node (node (lf 3422773267) (lf 3326221) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 105565196386356) (lf 15906218149) (lf 15906218149)) (lf 15637995717) (lf 13134568226422339960868)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973740181) (lf 15101206735) (lf 7449976931)) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 51133398278219) (lf 17248690353))) (node (node (node (lf 368657) (lf 9445881521099197104318) (lf 368657) (lf 368657)) (node (lf 10920940892388331929636) (lf 11274616849) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 9445602264933595545776) (lf 1144037465621479630)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 6107553867) (lf 61029808365639)) (node (node (lf 2214830107) (lf 3424597) (lf 2214830107) (lf 2214830107)) (lf 1396149972701069334) (lf 6107586579) (lf 8389501029)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 8191345281055680184474) (lf 2056403))) (node (node (node (lf 385041) (lf 17249050849) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 15435874321) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 123709890896033)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 139652204838996) (lf 106114751783081) (lf 106114751783081)) (lf 14832738507) (lf 8781695141208057757862)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 12885426181) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592303) (lf 68725987057741) (lf 140754200477880)))) (node (node (node (node (lf 1335443) (lf 139105067049149) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 10200743943) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689390) (lf 139103053717709)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 15369789603)) (node (node (lf 101715631349897) (lf 3522871) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (lf 14966989007) (lf 136904835915945)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 991317) (lf 17248936169))) (node (node (node (lf 319495) (lf 141304358953151) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 8523604059)) (node (node (lf 14161191059) (lf 3260687) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 14027366537) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 1712333) (lf 7315677227)) (node (node (lf 123705863954585) (lf 3375485) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 50033349713947) (lf 1153052362329948336))) (node (node (node (lf 9887797121271134814212) (lf 17249067261) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 12482723857) (lf 97318121824421) (lf 97318121824421)) (lf 9445602263833815416992) (lf 1144036915530023070)) (node (node (lf 99516071190675) (lf 3522851) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3473751) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 14698569923) (lf 8389500973)) (node (node (lf 3422871587) (lf 1106053) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 9224371956382669815962) (lf 1728691))) (node (node (node (lf 385055) (lf 17249018049) (lf 385055) (lf 385055)) (node (lf 3959808043) (lf 16912449553) (lf 3959808043) (lf 3959808043)) (lf 15235375299) (lf 1153045214564941984)) (node (node (lf 204823) (lf 3178801) (lf 204823) (lf 204823)) (node (lf 11879686313) (lf 136354072559706) (lf 11879686313) (lf 11879686313)) (lf 15906513101) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 3457381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115755) (lf 121510330671253) (lf 8523735119)) (node (node (lf 55528894275619) (lf 14630469637) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 105180088500219139439820828) (lf 16980599003)))) (node (node (node (node (lf 1089541) (lf 1153060609606910140) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 12080021511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 9298167940976811344028)) (node (node (lf 1450129) (lf 3211529) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 6912860231) (lf 1876069)) (node (node (lf 828746454143238280) (lf 3506491) (lf 828746454143238280) (lf 828746454143238280)) (lf 1482805) (lf 16040714443) (lf 15638241449)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 991257) (lf 16040730801))) (node (node (node (lf 1368199) (lf 140204578824415) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 16643981319) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115557171361) (lf 8523603999)) (node (node (lf 12013756563) (lf 3195157) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 139650057355316) (lf 3154468903) (lf 3154468903)) (lf 1044949476048404616) (lf 1062977070778040484)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 696403) (lf 7449698347)) (node (node (lf 123708011454621) (lf 3473789) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 12765561280206010400794) (lf 811059))) (node (node (node (lf 1286277) (lf 141304358969569) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 14227767313) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 6510321697)) (node (node (lf 117110136283283) (lf 3309861) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 138551351017536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119860593516738) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3391835) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 5704933445) (lf 16980484325)) (node (node (lf 11208532131) (lf 10200743941) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 68725987057755) (lf 17114783975))) (node (node (node (lf 1302673) (lf 3162371) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 1859683)) (node (node (lf 83573018345606) (lf 3309873) (lf 83573018345606) (lf 83573018345606)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 8707854109071898132676) (lf 66527500738601)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 990909030104334484) (lf 17114718439)) (node (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 139103322218715) (lf 16846119099))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d465bc6130ed2207265acbdd103a207c30a8bb2996713f403586150ed932c609b85ce995f13e424b4cad8f061ee2655c05b00ba02843b687ba994b32843b4876b194932a634986c0994f32843b38765194b2d140358ca387b22082650c81d103e0f5c5a24c9f8fea1fdc58b8c9d8c5a2bda64dc191033a114a5a2c60b1689262628f85130f7116d640789b7113626244cb87430b6a1f0a64cc7850a621ee264bc35d0382048264ac3d50679324e25386ea99231f4c2be4c8f8e221bb2646c9ad0fc9318e072811c9217242c63187e4983b05bc27e8c1c9917121c3604c8987e62eaa643c7bb05a21ec25afc2af00d525ce5af8972990b269c3f24c83894e1e043754b5f96be1f92640c049024131fe2cb89f298fb124c2c04c7b87fa30d2636c74f13fd2ffe156806a979b0fcc4154b858cfe088c37649df86b61fba4ecc35b0fd925de4038903974a26da44aca07170a27644f380f713be00940118903179a1f7450183010652241c44a89770fe61bdc5cf8c6c979b03dc4ef89d913ce1fbc481c02500460d841b189ef13c60c0419489031122239c5ff87eb0fba1f6c5018a0f045a0fcc5e64bff804a008437b8bfe98ef1c843f84b85940e2e1463b887713dd31e644d89c5186931de4ec89e7004a008c18083291202226c4e28c7510ba283a63ac631181131ce4e3897098170ec45d04c0987e620b25f6c9ab12a9276607b89df13b230224a8c9c712a1276660589ef10f227ec07b89df06b616544f989d917d931be3ed87ee981703dc4ef835b181231bc50787db17db1fc45e2871518162fb2604c35b0fde1fcc3ee8a030e5a30245f64c6f8b160fcc41689c5113625c46378c7297ff2ffc1284c7381ee277c1ad87f113b227cc2ca8b8590ea27ea4ecc7cb13b2007c0728b85067a31c6156833e98b72e1c4b84bed8dee1c8438a8c5b17d931be37b870f0e3631ae6358a0298db1c844ff4c5b9406316c4ff4c6b973e27fa634c7c718cf085438f86be8a0b0e841be45038a061412632c35117e12ef61a88bbc98c722644d84c6186260efc19d48bb86a20bec226488f80fa223c45d4c5f874e0df262ec5470c5216ea62dcc33173d31660a2839698af1d8403548ed913223b25d5cbab0fc931563bd882891d326ac4744c53974a25c2628c72d0fe1313e1d8832d189b30f44054c4b92020ca2624c9710d552e7e0138025173d311e3af8c4589261af2621c7650f7531063b087ba987f1d9460e4c3d9656241261dc6810da930e634086d8986f1a2436b4c358c6220b2619cc1f11cd30c63c4884892d720a45d2896a985f0b640484c2d8e1e1faa615c6390eee20c2614cc211255309e2b789f28a0b14144144c2592460ef25f6c02500421bdc3968bec98470d543f74c219376240a60fc9bb12e530763b3806a918b25bc4624c1b972a20aa60ccc0d0fc9305e39387ea982b1dc436e4c138c1a30462478578981f24344e389289127224c4d448c79366231a606c9a9135624b2605ca03181308b44f14c078342106a602c7fd0721300e3bb882a980301f409888b3119326d44644bff845a1c3c5014bfd97e624025fdc63117f31dc44144bf7934a2fd631b8bf3913627144164bf185f611525f7c3390d852fb612889e297d714cc3db4be98af21f3c40e4be7892a01aa5f2c3a1101523ae44a88ea97c71f0c48089c7132d2f863bf87b297bf1c843f54489891215e25eec76b00d52f6e1af87ec97b31dfc4254bd78c2e20725eac9a717a726ec4dc4bd18bbe22444dc880a979f21e43f54bcd804a008c1808329068e2f2e59d890097931ff42058b38978f22444be4bc58e5a2eba5e1c72d0fd52f06316882c977f14ec33d4b9d973a23aa5dec2fb08ad2eee3b786ec9773226c4e2882a976f1cb43f64bb59132242a5d9c3d700d52ec64d389bb12060ca24a6c9bb12992ebe1ac87f0975b2d344834bab934a2ea644d89c517212e9e4d28ba5938e27125d1cb8713492e862ef880a973f1a043554b9d932a26b2471c9a311c52e6e1bd8919913624625ccc02500460ca25cbc49309892e564d589ca97270d5443b87ec97231dc44154b8f96be240a5c6c8750fd52e2e24f86890ee61b525c4c303074e0c925c3c9c712f52e163e587c90af615f419e8175170713e40354b818d021aa25bfc7db10be1fba5b1c4ef16c5041e18089c51396226c4498901125224441938427020e0d225bec6c10d7e13ec3b1806a96db148c5b64b7b8f16148c0484b7983e20d025bbc7dd0fb12dd6341874f0e852dce341874f166a1d0c5b8c9b716df271c4c44b6d85ba02425b5c7db10ba21225b4c69b00392d9e341874a96cb13c4152806a96c713c440e4b6192e62d7e4dd89a696bb03ec07c8b5696b70d1c36b8b59922626064ca898096af08bc1188b31966200225aac1f10d852d4e1c881a10ba12d460a285d0969f10241c84b4d912a25da5a5c0f706912d261168346968f22444818326968b18240354b439166221602b8885114d21fe43f80089683002402b887f1366229259fc347167b269459dc9c712192ce618983bf07212cde1fe882a966b0ec44044b3389b211e2598c07d110626d44594b2f916601f2596c8071657224c4de4b29809209aa593c0e50af92c9624985789647166c57e4b1f963e2c862cb859b15c92c7e5758b1d8b2a2c0258dc02b016605940a3807f00d5) (q (ReplayFast.packedGroup 6 0x16745264ced90ea29a442e8a7d10ee33b26a2c8190bfe18146a24dc98b2a29826e3c9ab12e937161f98dc09b8721dc6164dc1860236ec6644dbf8e4e1fc26b2c6810df635926dec6890ee233626ddc9bd12220d2248bc931122d36e61f384529b4302fc0a34d8d86ba113269cc0190172349240cc8910142027402c805d103218746d186229a63215c3bf87df1b492556050809b142a020c26184c5090a12aa40cc81914ea25543078d92999f369c41649a9863a1f62486c7e5135226ac4e58bf8903325546d08a6d112236e440c8a7d0fea1f6c42687eb1b4a1bdc3bf8d8d0e521e3c5388a51103e0e6469c8a5503fa0c0411683251a62243240cc9550c1e29a4532862d104e36e46d08a6d1b7630b453886811052272c4d5897f199e0204041878d1031333e37b8729199d30b63ee8c2c9b771dbc6b1cd630ee229c2684c09f013a34225cac7c310522e544cd4db990d225526dbcd53105135de38a87f092ab2244050809d00b20174310867b10ea29d46db86f71122028404e805900ba188433d8a6514f23684536809b0bb235dc2bb84c310c6126453e86370a8e1d3c40389bd135625542c9859f01e2046c5264db79122028404e805900ba188433d8a791b4229b42ec8875199a29d26dac2370dd933363f289a7137633326d9c3f319d136c638486ec9b5f2f946d6cdad137936866d0805d00b236ac3114dad935626a43f24dab8e3a225a6d0cda10e3a20626d4c82b1b4f2e9c3f24da58fea2122667cccf0dad368e437867a9b431d7c050809f00b201746d086930e0e1af43dd886f092618726d0c75f0142027c04080830f1a215c6cd4d9f8d26085438686c09b3b0fb44154d9b8e3a1eea5aec6830d5122d61a48b5d068d214645a807c909f213c3e288509b331c1c35e4d978ebe348a4b6c96f12d93656242857c9b27166c5344b7196e21d126c8c2850725362e25284789b13165c5304d7f803205146924d6f850a0e3a5cbc09d01360d6c6bf497b874e202a448cd891122199442e8a691137166c53a48978142026c5cb48918bb2225c6c48d8b113629d453c897b1b1e269c44889b91ade201a4bdc0a1013e026c5cb8caa913729e43ed8d910ede1dfc6c68a7111362f0c528489b845a1fac37b871b0dae29b44bd874f113626dc4034d918142027c39387b89b1f1bdc3f24d6f8e9e35ba6c6c77f0d1229c26c5c897010601fc302860f0ca1362644b808300fe19542fd865699f71a0467d4d87901607f46c2c9c3176a0c926c1c31307213606050809b0dee1bfc262849314d935fe07281229afb240c4054d7b900e35e648188289aef028404d8d469aeb0c041924d73824a16ea6b5c0c51ad52436486897b068e1b5c1f3876f109535c606f83409adf1c745364d6d86ce03941b64d6b88f615f26b4cd3d0fb1359e0fe8b8098e731cc4864d6583fa1aaa40cc0a1013e1ee440c87b49ac7028404f88691ac31c3c3dc4d5f8e9a1a9a6aec0cd0651356e1808bc7845a1f0c36b8bc7133135661f98c091aaf0d1c6aac9cb122326ac4884d53939635464d5897e9a9f0ca42b686aa9a930e6c1be4cf599ea0d1c4cc89bb121d350618089979136265c3e14d3d802e006434e4b69942a277434c8b68912f298469e8a610136225c04e8d49024235026a6c3991015352644b8a610142027404d8083142a01644ee8d450cca35242cc8a4d023603b400c8d4d0fd61f7425584c29a9b028404d8083142a01744ee8721092e1c5425584bc9a9707f41964d4986b635026a2ca611a7f1654534489794c234f453086271a8a350452a80f114c214fc050809d013601fc50a805d13ba040c1808017003202c405c80bb02460d8452e8d3f122a225c4ac85930932130c3908497097934fe040805b06920f9c1f983e914fa29643fe8d3e9a8b027404d807f142a35142cb8a7502020d6c0914d478dee13126a2c07f142a350e05881029a8316645264d3f850a0e5a69ec59714e934ee02c89dd016e03b269cc7ef085e020403f83cb082934de3b787b49a6b07943ec4d338ab2051a698c9c7120134be1cc88229a5b0d643f64d2b96c21aa2694c7f70bfe2082693c9a5138b226c4e28c089a4b136c2eb4bc187da2f02691c7f510ae207a690c7f510ae207268fc7f5103934762ec880c9a372744497c427113322644974d198f1a1ee268bc7710da934561f48d1386122d2a688c7fd1095343e5958cf69a1b18c44144d0b86120d22595cb2b12e934261f383fd08a60f1452c4d078ee21b5a682c76f0dad340e2ec857e9a030d1c123842499ff152443f4cfd8bda201a67dc22d0db133e6341875108fe1a9a67bc74f101133d618487c299e70d1c60d891099e31fe41c74883936a220a5a1cb4300f933be3e0834a99db31d452e4ceb81ee0d2a674c3010691339e3a5874509ca134a672ca5d19c71d3c59a4ce18e9a337e39587ba99bb0e6c2134cdb8ede336611686d699af0c0c1cd832499ab2694669c89b138a33463b88bcc999f08b452848a5914a015a440cb2d135121fe440887e999b26e4665c74f100d33261d8880a998f03341934cc584e609e42dd85b9025204b426884cb168124f64d9893c998711a42768496998315442e84bd790e232fc5d9876517ad32fe410881f0c3230fa65ec89b138a2cda620c53918812ece1ec8bb2997713dc27986bc99731e0c11d86ec996b) (ReplayFast.packedGroup 6 0x266e4f4899a933327844cc4995940a26524c9ca011325261e4f2898692df27b44b7496993f225a2048c9dd0121258e4ee8962924f276c493403b805200ea018c9d5006126ce0168e34809700a4025402181260082023c093008d00860198020808f00cc023409193ae024200ac0150121004e009809080230044048401d945a00724d5ca290039268e522801c934328d400e499f948200724ceca490039266e510801c9333286400e4995947a00724c9ca390039261e50e801c92df289400e4969946200724b1ca150039249e509801c810f021c00e4085810a0072020c041003900fe01f801c807700ec00e403180620072044c089003900f601e801c80af249c02b4009924e002203ec96900f9222e4b4888a928325a44a048ab932622aa446c993111922264c9888891fb264c47e48a39326228a443c9a3110d257e4d1898691bb268c46e48c193462302450c9a3114124fe4da893e91e326d447848db936a236a45fc9b5117d23be4d988ee91c326cc47048b9935622e20eec9ab03b925764dd899892b326ec4af491b9376246a498c9c712b922be49888ae924324c4490493392de258a46bc96f12b111964ca84648f8726843e148d5933e1f0a45cc99b0f8522de4ce87c288cb24cc23241dd91aa0772457c8d703b901f645c807c915722dc03e4057915e015a454c8a900ad2236455805680132234004488b91160022444c8890011221e443800896af00dc5ab4c1d813a3072060c0bf018134e62ac8d389aff15646bf4ca790e2329a5d1c681174532ae04f8caa982b1a2460a4e858ff2208271dc3631c75359e1b18bb69a231f7c6884bdb8e462f6a65cc36319012dee37d8d668a531a6c65c44a180822dea174c09705d10b9e04b82e6836302540d840d38046034a100c0250401080e0128202846700dc119448180721282022c0270901008601080448133026429440478042011a068c02301a138d61508e349d070d546304e1786a2385a657c02f195d12ae02084aa81d300ac07440eb805603aa17ec09f05f9070e04e81c2809700ec02541c9813a07220e2c09d03892db60208b6c820300f408040ff807a03fa120c03f048108f601f823c820700f408140ef805603ba110c02d0441071e04e81c6847f00fc11f4243807e090a24bc02f092d087e016821e843700b410d421d805a087210cc02d0431384e04e8e129ba713b46e94deb9bda37aa661c02f19853a061038211050939fe0d784269c3b05d43128d4380d20f92076ce7d15d6387473e8aeb01da102473f8ae50b3e350c0e08a869cff39f42cd8aea9a8728b42cf8d429cfb0d7c43b8e3a9cf70d7c71d4d43950e01246a14e798376115a73bc5250a2e1ee273ac7b30a321eea739c7170fe139c602484c29cdf0f9c6d44d118efe34424c7c995131d39b6201882a9cd701240914e698f8a2f6a482c9ab1209399e31b8ae29ccb084c35f4e638e8a269c4c5c9bb131539560b1845091671f7c68848a79cb21ddc03e88b3136a229c72a87570eaa015a730c4910d89397e0cd83909cbb14e433c4c1d903e307441048b1916201f272dc2a5050939662f88e578772202a72ac809100e0ee41db85ef00ad394e16482c7068d39462028e4f8c6a20b2726c0cb07720c9a725c15f064d22b602b8969115939262ef8ae29c8f1ecc27b87b89c8b065422a4e43837e114a720c68115cd220e44180089c7f2ba471cc77115dd38761ae8e1c9c3f015c24088a9126f268c49b4e1185760ae41a340ed81da0d7c1ae8e39150d03b60768a871c72387c71d40ed9c3e38ec02489f5163e03b47084e3d878a207a71dc72d0fe538e62cf8aea81db070409180ed08a138de3968b1e9c6b078410f4e3380920462718c2a1050938be0f481e7071d35be3e687d50d2e35ba716c5df100d38ae39287f09c5336144044e27935624141924e2580921312711c903101103b605880ec9c430a841c74e1f90ee21ec58f4e1d8b3e2a1a70dc22f0d1a1b5a70cc5350ce9385e10a8c609c2b14ec3dd4e13831e058c0e24e1195d62c7c2cf8a871c1f012464b40ed877e0f0c0764e0d8a8e2b8a705c87b1c1314ec3dc4e0789221af26b4c9cb1051315e3b18c56818303046b44e0586120ff41be4e038aa218144108cc11c031734158816716c601aa20cc4a70de1105e20c808b082d37fe2028c1b8c7e20b24bfcc1b12fd37f61c68dfb85ae0a126fccb8f064937de30c861700d537d6309861500d537ce033806907bd37c63ed885d0fd52e8e37c87e517461b626f7c33f067605c40754ded8ff61ffc5684deb95f61ff45624de9805e1b026f3c30907d20d1a696c7291a5926664cc87c29bcb1a245ad4de384121afa617c03f185d37863c384111095377e17887870f713776015802f0af9376e38d86c49bb30aa41ef4dd583fa37546b34dd79482024223ac5d10ba611d426d48b1936622c26eacbad0649374e23484da9ba300ac0b88c3e9b9f00ac017857e9b1326e453a88191b9e29a42fd8d889b9f26e444d4dcd86060c926a1c1211a86048a6a2c8550fb636924dccd4513712e5e1808b4a937326e45cb89558e4e2552596c74d100d25d6596897499db0cdc3604b979122028404e805900ba189443a867a929f26ac4a749b98e2a1f7402c805d0bb2351453c87eb10ea21dc534862514ba33b44e489bb1372332452a8b971b97))) (q (ReplayFast.packedGroup 6 0x307c61086ab1ad60ca27a5c6bf1e962b5a65ec6fd0ee21f9465e89a49e9f1a3c7a6c54d12b93d2e0f88cd69e93369c4144f479b9a07c435f4f458d821af415782189e871d7c3d843a387463d060fc83249e7f153c2a6812b1661340649e88a48c9f193c58f8d011e7b2c1479dc59515dd3ce648e8961198a0dea680cef31dae0c0c6168d010a7e16545ca8afe9a032b8c57485471729311e1fe8ed493f30c0c1b7836115aa3a7c1fe839b13962744482891111323402327c64f1dae311c4fc8aa9163230b479bcb5f16213cd644c89d096bf3a6c1fe822d1e6927e64fc8a1114fa2d7a4fcced706de27e454b8ab50b3a2a043908c2d0fe62ae41b0822d1d3e0ff479acd551da929961168ed493f33b5c18189f915e2151c5324f338ebe3b8638d86be94cb2e547938afe93f33b5c2ce8ee113f229945afc4930e421fac3e387c90d821af46ea876916bd3b8618185471e663cd41f68c3513962744482891111722264344839b06061c843f587dd084a37347708aa49e6b0c0c74d89cb12222a6c1fe8c2d068e08b456d4f33972a1c843f987eb06c21f745474f3186c21fca797c9cb13922744482891b11323cb6193837d1cfe109c0a780a702f63cae09880d31182232a794c3fd06912e56344877117293c9e3848f258fba1faa623c64f188e2c0c78ec59b1629311e5208c471d172c5c2cd8b04988f3b5c78e867f1d36272c4498e8b16021f9437b8c469d17166c53a8a090cfe1a245878a4509261c2c65486bd0ed20abc7458df701c6160278ecf1d1542166c5534f1d86063c744ae85471e472bc4790c59b15ed3c764d389c91e3a1f942cd86f70dfa124c57f875f1e3f1a4c35e4f1d90521dc4587875f1e371c1c76fc6931889193e76b864f15462bf455b8b0d15e60c0c2a38b2316123a6c4e589d1120a244445c88991dbe2b64774c3ed073634066808dcc9dc3091c1a34edf8d122c1c3ee8f011d9b1674546464f8c9e0dbc7708edf14823b5c18186831dd22bec4fb8a2f14c62a7c57b81fd0dfe3b344d389a5183e30845d286a9064a20b441487770ea21d4c1d28f1988020ffc5a14ee98606151c4cb89a51dd23b3458b4ee98606151c7744edf9dae156c76f8afb13ee28bc54f8ab303fa0c0c3418e9b1396241448888b90a92152c1fe834706923734194822501ee0e9478bc0d31112230a788c70f0fd93b7e2a38edf185a2ae43408abf1dcb3c3c74d4edf8a8e0c0c788859d1dbe0c0c7728f1715c2286448089970d0230b45894f17952a3c561b08f138e4e1fca788c303160a1a0c4ae89c910521dc46168afe9e1f272c18488b89e0b04b45a04edf9dbe2aaa771c8c111513b8677083e71dc63c1477c4f0d86022572785ca65002a004400989689e0b3c1458f4f099276269a782c3e71e0a3c1e7768ae69e0b1f6c7828a9d15ca2b8c558859d0a8e0c0c54387ef0d060d844cb8ad312022862782c7db0a7e16545508ab506061fac341871512ba2bfc4878b489e071a245834ee39df23b8c58f4eeb86062572771ced71dd62bbc5738ae3156220b42a38ee29dd73b5c7754f0186c21fba77fc9cb1dfb1a0c45c4eeb9dda14fc2ca8aa11dd62ad2771cee313913b8658f8ee10fb621343fa8efb95da16545814ee19dc23be65638ef78b2a2b0a77aced9025d3b867708ef395623bc62ca8ab49ddf1bec3a989dc9dc30c0c76b8ee115de2b9c57185471dbf24ec76f4ee19dc23bb62ca8afc9dc33b84776859515413bb62a08ed71dd70c0c2cc859515162c145fe8ad706c21fbc3ee8aff0d023ba674d8ee792ba2722772cedf1dc70c0c49dc68312b9120601c85070902002449d4ee18b2a2bc276fc9c91d353b76344895c9db718a45594bfd87da2ff450c4ed991922cba50cc39b14313b5e76b86310c6e2bc276bcb050c522bea64fcc9f16013b5618483469da72c042ef8af69da3145c29084c29d9f0fa41d084249d9b1f9459186ff1d97166c5504ec981ce0f4c19e4ec783360522762cb050bbe2bea761cb0d0dfe2aaa760c19503893afe62b806b1d7b12543614ebb85ae0b6c0f74eb984761bd275bccf716113ad638886ea9d67018c02f86211b9d3ac628e84de9d5f06bc3304ead8a4212aa683c6891a0d3a7e74d8e9e9d4f3a9c755c74f16193aa60cd81469d4f3a745864ea5810601fc32a4ea38d061d3c3534ea1961a2b841d08cf69d3f30245604e9d8d061a9a6f4c02d1bd13a6e1fe882c9d332b2c1848e9787fa0dea67dcb0d155633ec589465381161952327c653011a193a74ac089010a1952749c48f0979291665a8a449d23067c0814e8f8d321baa746c33d06860c5410d4e8b941229d40354e8995fa169c5464e8795fa177c5794e3581ee2a2265ac59b0b3e2a2a506ca0d196a201a6eac57d02e615e26bfc3170aaa1f6265ac809074e2ad42ef8ab2994f166c4d04a4992d2177c4d04a21802e0c5c5104a45960216745484a41956a166c55d4a3d987a202251cc067028d28d6020803f0de928c63408a2d845a257436c8a298b220d2a509c1e1142528960fe8b889443037c50ec33f067a0ab410d4a0d941a201a50cc30303fa0c9250ac3e90849284e1508218941b2b1c2ef8ac493bb07ec5c049d78df637524e3c873196926ee3ff8d7e936b1fdc653401d93ea00724d5c9f11355268e50689a2934327f44d0499f9412267a4ceca111339) (q (ReplayFast.packedGroup 6 0xc0c1d383fd1aca27dc5178a6315c617b44bd89b712322e941bd882b105a300c16186351f5d35962ef862d12f63276481882c830717b44bd89b7174a168464e882c815b060c056813096372c6c7dd8aef0aa22aac181864f074e35944de8905064e289458680c51f7a2bba6b2caef155615447e78b17074e25ec7ed8907169a2bbc2ec857908f62c946168b0d1aca2c4a7eec6810df61aaa7edc5d91fab0c0c7ba4fcf95de0c0c1d3890b161a3f541d3890b161a3f3c5774fd98e6e25727ddcb1b0b52193c7dd8aa107fa300653389fb14660c0c1d38b9b137a26dc4828919174a0c9c1be882b105a300c0a880a70ef2061c6004b9b86060e9c4bd880909d62e6c7eb815502be0df4193890512393f5e2fb888d12c93f4e5728303074e242c57e8fd31fab26f44828327018a3ef27e9cae5074e242c57e8fcf92f617645924fbb9636193c1fe8fbb1f9d3f4600989869f9f278c5278303074e3dc4318882d139627244828bd3123637344bd837b051a073c2f78fcd915223747e5ccf704053f26009899e9f773f1c2a88c791eef0c0c1d3897b0bb218c47bb882c9ee30c0c1d38f709f1731e42d48303074e25ec2ec85ef1f763f2441689cb13922414488891b17320df47c58fb09f93196c4bd4fc786060e9c7e38f719cb226f44db890512323dc27e3ca5f13e616a418183a70c6220b44e589c9120a24445e9891b069225ec1be81830bde3ec2726ce59187a39327b9c6330c6a0c0c1d38fc5137a26dc4828919174a0c9c1be837b1056031c7b94fc58c6618d418183a712f620242f78b9b110a2cbc3bc882b13962724482891b1f620df25cdc30317353b8e77180d29f870be43dd4fc18eee22c27dfc4930d893ef6249857c9f770e9c5398a5f121615445928a6a9f7307cc5a04fb7891a15e27d8c30307460c9c44680a7119a04c258dcb1b1f5716545824b1b8c9e0ff47d58b1b06060e9c31f882d139627244828bd3064e15ac4bd4b1b954216a47d88a6713f60c0c1d38779163620aa7d8caa114ce27ec51985a91f613ed639b837a9f670c0c4de89b71172246439e837a9f630c0c1d38faf18062c6e4e589c9120a2f4c48d8ed9074625ec1be85f31636231c4524faf86060e9c45588b1119a3ebc4bd88090be617d44528b9b87460a445cd89009f5f0c0c4de89b7120a246458d837c9f5b0dec399882a9f5717b44bd8c7998f226da7d4c0cf06553e8631986350bda25ec4de89050b520e9c2d08a3f14e63e4e59788c916370c0c76c8327019204c2327c36f0c9e2c6c52a8abd1de23db45584f33814a0d2258dc64f06de2c6c5818a691e663db45724f33960a2a845338a3306063e8456b83ed07363e4c7d18a191b9a2bf40f8853f1f5220ac4e588b90cfe3cca7d4c71b1f4a3e9e3af86be9f4b1a4c3b88afe9f470e6c1f683031202308448c8ba512560df41bd882b105a109c0c382c30a22053c45888cf0b3206c27d0ca6913fa26d27cfc9710a7e265a7cec5430a8a220a774cadf07da3ba461a4f9b91ce093a58dc59516353e1e1cd8f869f33265c4b886a89f2f1dc45874f958126025c12a4f938ab62c7a163c2bd058e093a650c7f719413e465d28e9e9f1f1d7c5004f8d8fee182c6514f8b83060d227c4c5430d1e22e27c3c0cd1cfe3e1661483269a130fb4684882c9f070e6c0d484269f0303dc53f4d099396241476c89d11132272448d830307da0e6c684842506fa0c9c03d8f7f814e04c446688fd05cd3c7629f88b89db30c0c1d280cf064d34264e888991392246c4e5890506060fb41cd837d06f60c9c21280a702620adc76c4b1b8c9e342458d8f1c9ef706542294f79802a004401f4f71864e05441be4f2f892615fa701c6930e0e1afa58dc36f0fee2c6c5088a7d15562bbc58b85510c0a208440e8e0107320ac44858b0d194a3dc41ef4b1b9e5e1fdc3028821103a0ac42a88dcf06de3dec7bc86271c0633042e6805d01062c6c6e9857e9ef33de43fb860510420e6440e836f105a0fb47bf8f8112161d7c2a886051b9e29b44da490b83fa1bfc4858dcc9f0315443028dcf14ea26d27bfc7f70c0a208440e82b10aa2373c52e83df1ee238027bec1fd0d5d3dee3fb860510420e642a883031eed3de63fb860510420e642a883031ef23dde7bb89ca9ef318142a88dcf14a23804313882d07da26d454d4f77920a3dd619380c50af5342632785a91a122c643188aa91d360c0c4e589111e5a2b7c1fe8b5f06922c443ee8f0101ee2a4a796c9d11132272448d89cb120a0c0c1f6839b1e5934261b78d0914fa3db45774d099a123cbe54e86311e5d3dce1618c009c031fdc410881d1c021742797c9f514c21fdc18185a91ee62b9c6528ad307da0e6c797882c9e57029c7954f7393ea29845fe89b515a53426181836f1a123db27b8c16702e217542bf8ea58a3a374a684c7f70c0a208440e82b107320dbc02c8ea507be33046848125186a3dbe7b3837c9edb1fdc3028821103a0ac42a88dcf1c063dac0b8806b16c617540598ea89ed71544302857a9ed31c2c6544f098dfe3c243f24f67924227421d1c30307453d960ef823c9ec72f2c50c4f618a86151443f45678d56159c1944ee993a222644e58911120a0c0c7744f5f8a82176c6624f5d819a29fa7adc54f110d3d661f68cce9eaf10044164f5594de28ec5a14935926a01127a9c1fd1ea3) (ReplayFast.packedGroup 6 0x2e941fe8d6506fa0dec4168c031056061c1618f92942b1414684818301ea0ff46b28c3510ee2a6c2ad8f2c8c6b2f4c48745059a120e9c0c1830301ea18d41fe8d6510ee3dc42f6897b137a26dc4e1891112322e9444c837d105a300c41581870a0a3d7c04b8a1514b53d7e18189b712320dec161837d137a24147af88ab165e23347d985451f3a04c40f98fa89ee335947e38ae29e5730f44bd4e4d987a0c9a31acd09074e0c0c2ad8ff71f0618b431a83fd1ee639347b88f77137a26dc4828919064e3cac1be4e4d9c9a3dda7b9c5511dad39361818e4d0c5a0e9c4de89c3120a22647af8e4914b6289c7b94f838ab60ff46b2882d13923cb45e98ad50aa23dda7afc023004a0caa79bc5df12f5392e06285d90af534260c180f51c962aa479b8a9d0c6221b454d839b07da286c4f18a4f060620b44e4891b12b20dec6848f5f153d342654d8a1b149e16a4181839b07da20b44e4891b06f6274444c89cb120a37347c1828d1a113cde318855b1c9603d40c18aa910da2a6c1f68a1b13c620b44e589c913a2241444c8fe71e6e2a7c181839b07da246c1be812d02520dec6ac832703aa3f4a803c54712b93cde181839b07da272448d837d024a15443fb86051dd317542e88ea50af1392e0c180f51c9621a45768ee90c62168c5498f37200b0d846bb50038b2a2b4a7c5c3ed0991392e181855b1f16392c5218a0b15f218b47fb8adf07da0e6c41689cb13922744482891b11323734193837d1fce07cc094812d1fa53fde0c1887701e93f4e06988bd1e9e21fa7e2c3ed10593e864ae853d1ea13e2e0c1855b060616a41fe8e4b186a272c796891115be3e2c5498361068e08b45888d778fba35da7c5c3031695392e0c1886901e92d7e75285d4941b3aa42ea44639fee17320c1cb5f141a2c041d3830308c60ff457581830bda25ec4db8919174a0df41bd882b1f1620b2231ca73147e281c5808aa7074e0c0c7258af71da618b46b2897b137a26dc4828931174a2e241938a25105207cc0628b091f7a14f44cb85b90b76118c285812d11063fb2506cb5f0b362a847e28fa114193f161fe8fc49f43156c2a88fd29f170b0c7d04f4b8ee22a92725c3fd1ee2156c1fe8f8a96bf03d472589cb120a224c5af8b0315422c043f286f70dfe1bf457e8aff0d261d7c4388f4a96bf18c4725859b154e2c545af8aa71396241407a887115ba0e6c5fe8dcd161207c47d3c7070d263e9a7fec5e11ff940063418b0896bf2d7c5874fe787da3b7e1cd8e7e9c973b7c63d8b031c963f9c76b4fff8d1e25727f3c36f0c4e3f9c5814e4b9c9603d27fec1290b753fee3b88b109ff3066c0614ff7833617527fac8ab11a53fce6e985d49fe3059405980e8967b1bf411687e5167a3b527f3c5510fee18142bc8fe58af633042e68fab82ca02cc0a38f8788d213b404684da8c9f0c0c3274edf98f628365068b009c9720b41f6887115ad28362cb8ae48c9f0e94725458789d62212282c035006e0d3a264c3031f0d03d632784c9157e2a5c55a80f51566177c2828fab1396272448885868a0b3bc45588a9706de2aec7d589cb1392224c5e98edf141903d6264864f157e294c50f89e7156a2a5c2d48fe71fca272c4e489111aa22f4c48d898b0b0e17bc2f8830907fa3fbc44288a5118e14141a48ed501ea03cc056822504520df443f8b2f100a1a3c3bb84cd0e85141618483fd0a0a3fbe1d4880905220dea282ca8107fa17c42f78a5313ce229446385050fde1fcc3ee86f71b7a2ae2282c30906c20d2455780ad0a093fb620083ff165d161e5e98be50b0e344e1fe8d128b0f2abc5408f0106c21f743f9830907fa2ae4116834f0b0e25743908681156d3fae3ad89dc9e530c247944fe78992193c7788ab11fca272c4e4889317a63fac2ec8abb0aa22a5c3f286ff1fcd3fae55d8a97100e3b7e3a68edf0fc93f962648fe5157d3fa638e86be9fcf2c9455b4fe598f62ad276fc6f70dfe1bf455b8edf15712cfe37e822d167e1f927d5cab3156a18b474d4e49874239fa58dca5500220054009899a8b5b1d3c55b44c98c9e2c6c2d68aab074e3b144bd89b712320c0c7248afb06fa04a40968fab126226f448889051b9a0e8c19381f31dae1324084c1090691132653d8a47141e034c45e88c310fe22342a384c90b713f8e3f286f70dfa3eec5894e4995563eac5778ec512f626f44828b0506060e9c1938a25018a2c342cd8b171c923f862ce8a949c933ef43e483e91e022b824fcc5ed1c9116b658d864f0b5a2a8454f83fd1ac916b658d83030c9e0e9c4fc8af107fa3f844808bb512322e944e1837d105a16b44bd4fe187fa3f141d38dcd074628940f881f315fa3f847efcaf114ce27ec5198303074e0dbc506897b0e9a13ac2f588a91dae20b42a389cb139222e448d867f06fa1afc0968709110e1a2c57f4fc595e20c0c1d38b0112162bf458f8fe112f63f7c48089191f893f864db8ba51dae20b27efc3a706060c9c0628dcd03e20dbc506897b0e9a17647ef87e50dee15ec3e986be9fbf269c4d2891b1f8b2e941be85ad10593eee2498ca89f4b3e9435f49f99636193c1fe8d650b362bdc6b28a63145e27dc7b88fbb06060e9c1b789f915123dcc41689cb13922f4c48d8a0d1eee0dec29e8737117127e663c8d6514c628bc4fb8f711eee3f143e489f90fdd3f6e0b781229f77)))) (q (q (ReplayFast.packedGroup 6 0x7fc836832712022cec08680470086227482985010b3a231458289098a76130a023c7dd20ba11ec67d8245008e0432462c467095504363ee905d08f633ec1af8ae106c62a5407b830107620c9c4808b3b06920fc481f8905137a242446287e90fce29ec5238a0f20c204340d281af160a41bc3a68759110a41942808b2ea0df1f7482e847b19f60d7c57083b10fce3474813506d87620c0406280cd15de15ec340874f1a3a26f42ce8b0520222bec833c54711713f7e4ae890e88cb03dc58c8ae107620914589868108f60c0453d8a47141e0c944838901121230845a68b3b12a2231449586ad0d560d2c81f83490e9a1d6c3ac86cd045e0fc47ef804720c222144528b2f0a024194063887f0a9211942848592a0cb04340d78599160a2bbc29d84850f7612ac13184c2a0c3032c0d5810c9fbf0ec444f88a1110a23ec0d582e7085933ee58986810d3e0c0453d8a47155608b40fe86fb1fba25c44bc8b87167623b467d86d70696094424f8e5301f603dc7ef505d86020c7c3ee8b130fd21f9c3e287cb0f8e417458c906506c60d845558ae1045a41841d88325120e2404475898116760d1c1f383e915a2419c586868113ae1bec3a6824f0dae0b843b787b2a0cf1b047a2820d14260e3c1cb906382ce0f9282ec3010fba2c4c3f487e70f8a1f1c82e8aab045a419c56890630e9a1d7c58689d716f60e6c4b88ae116760d841a580f71529418e5559061162608b4180881f0d7a0e6458683250df6241c475898120c5419e3f387c514fa2844833881f103a0f346fa8df71e79419e82e8aab06021f745898a7d14221d348338399079e275c5ee8b0ca0cf41743e387e90fba1f9c3e287cb20ce208282ec7e70f8a1f2c3e4835f06c6417457050678e9a0c7c5898a7d14222aac116906120ce2c3437d8b7b12e225e45c388ed20c733ec8318250a0cf1b045ee8a1302d20e52830c1f103fa419a82ec301063e29f45088a9501ee41748368ad120de243c1a483e720c241c2837ca9520ba0c7c53e8a1118420c9c1cc881f104241bc838c59915dd41be2be8df71fe20a941ca506d86020fa41cd906b86922d1e5a3890ea0cf1b0458650658f922a5482e80f706020c7c3ee8b1316324194480859916762bbc1a583490afa375411683e71fe22aac1af906720d32b841f48ad0a0cf1f143e58391072e0a8c1f2506586021fa43e38329064e07c41d886c115c22c341af81fd1555418e24c8043098141862be85791fe237dc82fc39105460e5a82ec0c5019a15f4577505b857e075413d50599b060e5416a8e5aa0af085435f5055876207f48284dbb87e60c046dd8b34a0a70d2481f83f1116141466e389050d52413e3df8324a09b06540e1504b89c2011271ec7d11c79402e80586a6a09329a400980111341411e3438305117141161db875b1011410e01c8885208314340c68b2ea07f0d24162834aa07b031c183832697cf15ec2be817517cd40ee02484c0a0731bfc3f250378026005401e50358382048a819c63918a940c6015802f0b0140be23d8578975b0ca45d68fdca05b1c443d8502b892a3662814c6391051312e4cb8c4aa04f14ec33e50258a7219f2811c5410b75408629d8672a03f0be43db501d8f9e21bc410501b8c1e17ec57c4b8f971e0c9a0e9c1d3040540660aa8fd69f5b24744e58faca02f07541275015936e24c42dc50139242270a5dccbb9125140462a885fb0af5403e30a88208acf159c4ae4de990f2224439087eb0f8e1f146f489c70c2a328a806c5971539402e5a688b6a01300cc01b8a3703fa09425eec76917b93fde7ca81fd14d53f8e0b5867c912322447f14ff5805600bc4fa860f0b01224604e80a1112219f27f1c09d014219ea7efc8b11fa722740104fcf8042095612a825105720ba27e3c5c10b7204b409485e316813ea62738b409ee31f3c2bd4c018bf63e4a07ac0f518022afc55a8fa91ee218c443b8aaf07da2ad44168877155e27245e98be50bbe2acc2f68ab10aa217641d08b2519ee2ada7d9c5f11f630eac4054faf875220227d4cc0101ea2af44348f709a5f17646974fa586220df27d1c27907051a3634682270dad3e0e3b88ab89ee330045204ea187da39fa600c0f5030630045558f71162e3e0c5868a25176a21dc4e18ea09f072c147c18bb5138625ec2ec8ec50bda2bbc7c9c55116493e0e5828f3b074e0c0c19380c5171207c45558f71162e3dde390849319221b027b8c3a7160a242c2d08b0d15de3dc44bd89bd120a224c5c481f11fc53dc658285a115de3b142a88fce9803060c07a8b1910d230027afc53f15dd359609283809a131a3c4434c0183063a2a5cdc2bb04a50fee1fd8b2e83070c0c07a81830a0a28cc4fd8a67154221a458183a710ee2b5c1f68b9b15ca30044168c0310561de46848d65137a26dc4e189051232226476c837d084e061c796cff5036135961f689fb14ce300441583a7146620243a68fa314322e2457e81f10e363e92600c3a70606272c4e489d1120a2f4c48d88991db225ec1be84270bca17cc0bd8fb097370fb42ad8b9b180216a476b4b9b8ab60fb453389fb105a2ff44e589c915fa24145e98b8907462e6c0f881f30b523f7a684c3a70606331c4808bb51232270c1be897b030e17947d74a15920a0c9a282c3031a120e9c2828a4f1436285454e85ed12f626f44db89051232) (q (ReplayFast.packedGroup 6 0x27f4395853b04d2382c25f82db0dce090a84cc5a713c21cac84c509b805e00ac3028dcf8aa215fa6a6c62d105a16ec1f38125072127b61de888d1249141637a89ed1a9a373c84d89e1001e0034005899f1346165c282509986ba4262282c00d0016003c861899b14220ff4184802b005200747fa89fd0a0a0d7484f834901e2047a84fca111222272c74d8f731bb9426e007800d001642426e7c00b001a003c6a689a30dea28446e789fd0b3a278481ac02b0052002c1b08123023e06d40814dcf93da0ff41848dcf001a002c0078b7f133240d4837c95d20d7243c5a5503590da394e341868914023c9c5024b7f86c22dfa6e7c53f1fe935364f686f51b9e27a47298d4d1411394e37a8dcf13d2284483d802f0056003c006800b005a394c4d287e50dee0cfc81a83510fa6261c36086ff140140d683d802b001e0034005802d067e37741a9909f13e9394e1fe8309174a2cec81a4dcf94220ff418489db13aa007c1d38dcf064e24044828ba5167624644de882b1d36300c1a48e5306fa3fbc4bd8809031622c427581551149373e1fe83091b9e25ec4de89b712222e9481ac3490b163a6a6e7c00f001a002c2ec856b206200726a2c0f7019a41aa5bfc02b005240d2419c00f001a002c2f68dcf0aa2007237ad07b0056003c006800b005a20cc6a2906f13462dfc1f3840b081a103c42280910dea27a4217c33f085e0d0237ac00b001e003432589690a8e191c524852113da189c1d3830913b6275400f8f39122222e41a3867f0d12088c37a8a04a12b142c83ac45d09a52dfe432800b001a003c837883316fe267c83a90d1109541d63e7800f001a002c419906f16fe267c83a90ad13f941d600587cf1a8a3a446ee89f50b3242e44f04b7f8016003400787db10c2212c3e787fb20ea2dfc4cc8599213541be4198d450016216c3fa800f001a42d44cf90950f9241ba85ac85b0fea1f6c425840d081e024432389fd0b3a3c044f0506f9096103420790b49a8b20cc007800d00162194869906f13463514863506f90ca0034005800f21a641bc3ed90c7a12a267a837d06f13fa200c43290d3109e0034005800f00be018c42487fb21ae267c86c89e10382431a86ccddd0b4a27d286bc80300be00bc01580630afa1fbc31184330ced2dfe1b08b7ea0df219483790d38f921f3c424506f8cb2200c43290ad14121f6c42487fb1d6641ba856c00f001a002c85650c1934a2cec1a550ab911a24941dd4833a18220cc86990aaa19f32a450250bf801e003400587c70fbe433c4ca50ab801a003c00590bf2155435632685cca1a74304419800f001a002c85f899f081e219c324884d21a31f2484a50cf805e00b437b86f9219b1b0450050cb8c92213285fc40f001e003400587db10c22134324819f032a27f485f90c98b3a266285fc02b00520d8408c48338f9e1fd43fd883320eb3acc83a4d4da0f600ac01690be907f35341a048338ff6017c41f88330fea1f3c86080630372431e33b8ddd0c4543063c390c0a18b1f944cb89a4a1830244291851921812d6e1168b5aa18741ec015802d07aa0d02860c02f005212f285fc355067d42f61df838ea177100472750b9805600a40e0811aa16f03dc4cc41598856056421250b58122191c65350b384720bbc16f50b18c862132857c0c9064d429637b853b214942b6017802b0b4215f400e4dcf801e003400585d90bda373c00e493b8a8e24ea855cca7133d42a61f98346a14f26945d28bcca14b00bc01484c4a12b00bc015857d21294266014802d2131428e29d84c49a571bfc0fe8d2b0fc942860d0819b0725427e2d28998a0cb417483281c6a13b002c01580290246064608f8191020541ee007800d00161f5c83d909b9bba007284cc2fb04dd41ee007800d001641ec84bc597133d42562cb89f4a127167c4cc50918b3e267a847c6eb211b1bc43c1823ca1171a14343887e975b07f45d6507b8f9641ec844c875182d28f651e8326984721e46115087985a2812842c6371811420e2cc8998a1033ab425e507f86b6278283ec123023e06440e3507b8fae377483a5079881621844265077932e26da83ac9f520e716544fe50718a3a1752837c59513e941b60cc8414a0cb064c426505d832a071a5aec1ff16b9414e1ad8f6d81ca0cf26f4c06700ca1db267dc727098911c6238851509552e0e24e849f16611fa61ed83dd00d51f9e40f881d07b60f745c140438fba1fa43f387c50f8e29f4508905d08f6010c6f48a9506c633ec58684910ebe2ffe40f881d0d7e05d45ff4de9808641743ee8b130fce1f146f48ae101ee0c048299071161a1a0453e8a111eda2bec2a3906315a232fc830c3cd079e4182831c3e91fbe0d22830cdf700d613ec40e4f6d9eda1814410881d079a0f3c27d806a9bd3010c82e847b0fba0d7c67d8b0d1bd2124c58284658b462bba021d05d00862c342329053152911963e38043161a1fa4232874d0d7e07c458c8301063e1f7458987c50f960d8c1b08aab14262b8411683b1064a240459d834707ce0fa45688397071e0ab483150538b32124c577446580862c3482e849315de11945708361113b166454a4465a0ba010c586849315de14fc58c83010fba2c4c1d88689021b22e4023c9bd1011010e58c905d08f60c043ee8b130fd21f9c3e48a7b148e33ec1af836315c22a541d880f708ca) (ReplayFast.packedGroup 6 0x109c21282e305ca069c0d781ab13fa281443a90a5185a26547b48a010d0227944f0801c93cb276c4ea801f0db21b5c2878b2f110a11fc7ee86a703ea13ac7ce810b0add278684d8ddc924741ec015802d005e27a419f800f001a002c3f2892313ca0d5c8494029801e00340058349005224b44498ff5133e00bc4f4907b0056003c006800b005a0cfc07b89e106ae261c3f289238dfe248c5004ff5869200bc4f4907b0056003c006800b005a0cfc1ad90b69d6717944054e5390d230b2014c34901e200bc4f483bd13e241ec0158029001e0034005802d06820e6421381a5023642da502c02f13d241ec015800f001a002c016833f06b2261c1168a0511c721d4616402f877a27c40158029001e00340058301206a27840178e5314220fcc7fa834901e2046c0d2906513a222644718cdd1d6625ba832c3bd13e2394c508802f18ea27f27fac02f13fa394c50883bd13e23d0648889cb18e93ace007800d00161f3c3fc87ff13463acc4b48c9d13e9238e017903513c20c041de805f005600a41a480f111c6046a763c3ad1e810a4e1d6832505261092471c1a5038e064c0c788e29ca7002c007800d1ca6007401789fd1d8e166c4cf4ec7805e40d44f083bd00be00ac014800b0fb6377486187cf10aa419408d81031d2206744264e53805e41ca602c5ed12f5238e1de89f120f6003c006800b084e33741cc88e296ff1c4c3764b5b8a1a1b52471c39112dd018e471823280c30b7420d402fa06a2784180800f001a002c841909d06c6261c0318a110fb6217c03087f5012200bc7298b5a805f40d44f09083001e002c0318a1110be00bc01580291d22046c616866b210102461de89f120f6017c007800d00160f9c1f4884d109625bc32386490c8602425adc85f0fb61fac37b8da50ede2d6c8434061a106018c508885f0fb60c7c1de806100be003c006800b13460f945bf83bd13e241ec02f800f001a002c1f383e912de1ff442683910c863b1a5bfc3bd13e20ec484180631422217c007800d001640d44f0909d06c6261c7fa89f50a7e0c04015802916fe109c0d2811b01e23a446e085d90ced2dfe1d8802d125a24ac48288b917a60c9433f8b3503fa1d347708a0080c7018c007800d001640d44f09083213a0d8c4c38ff513ea14fc18083bd13e20c7c030805f07e62dfc4d183e51f1e20ac8488c05068d42464878bd312ba1cbc59a4c05801e0034005903513c242741b18987044a276c4ea83bd13e20fcc7c78c031bfe2cbc1d88301005600a400f8349180a03e408d8883034a109c7c4892c9f1f0ec41f9830113962744482891111320c941a38d59848e108a64ec5e50c6e32746644b7f877a27c41f9800f001a002c81a89e1210642741b189871fea27d429f8301005a21ac6168995045a0d1c487895d0cfe1a045008f8f1dc1018e007800d001640d44f09083213a0d8c4c38301077a27c41f782e304520d1c488892d00c6284421189a31ab225a42ff8b7f08493566005800d001e0ef44f8903513c242741b18987060208a431b8d5888470ec42124063877a27c41f78301001e0034005903513c2420c84e8363130e08a41a38911125a0b8c15a8ff500be00ac01480630fb6217c211811b02063a440ce8677109a1fd43fd86228847217c83d806100be003c006800b034a06dc211839907620e6c4d1896f0fea34a40a4828507293ee60fc8fb8a1073fd44fa800f001a002c84b4cdd87d23372602c301077a27c483d800f001a002c0788103032e0d240ce83e907e625bc6028a109feb003c006800b0ab63fd44d190310bf625a42a38ddd206a278484e90310bb20ef44f883b1060200ac007800d001600b48418a09189a0c941b1898703fa3ddc50050838fa60ec4017802d199226f4482889311720c943f286f70d42433281ac00f001a002c81a909081233b1c04882d7072d40d681a859d13f940d681a85991fe940d61de89f10016003400789a300c2017c18f83e501ee41ec017802b206a17642cc801d0afa40443e487cf1b820f9c1f483f312de28441c8885f1d8e213281ac02f005616042cc89f496ff003c006800b07320ec41cd89a312de21ac74243bd801e003400583bd141242644d190351fea2dfc84150358016003400783bd141227f481a90c8a1330034005800f077a282484c801d100642d4861c05f005e00ac031857d2062154431050b5805e00ac43c857d21371f2460b5099877a28242ca859913fa2dfc4f04f69805e00b439086c11e271f1c3f546f590ee3c4a282c8790fe50ef6282907b005600b41de89e9077e0d021dec5050dea2844007800d001642644c383bd140200bc016909b1ed2281284dc923207f1f944d689811b79248e017802d0dee1bf486743bd86de003c006800b216a268c3fc83c5207e248c0fe86ff0602107c3f289a7183e3084194832502ba0ef414e8b5ca07f002c006800f134607f437f830113b6275400f87e5134e26946108959174a2cec194818b218634ac3de86870d0a21fc05380c9014a00747fa903f213627f445889690c5a20a428585c0a187002c006800f13461d34438881e831710141a4818b10593df63ac8f7d2173139c40350b58dfe427e84f8ccca15b029c097509f83fa0c0437f87e5134e3084192880514931a0c6954833801e003400589fd1066292284cc02f0052003401682fb2132))) (q (q (ReplayFast.packedGroup 6 0x1f624b1c0bd0205225e2a887d89033028404e807f0106209c40c8a710b2e167c2cd8a61149a29a4448889714da36244b186751b02195c528908310de297453c874f21ee3a440589010a1ef027404d808100fe020c090811b06ae031458d8301076228f244bc70b112d43d63a687b48de71f1c37950ef8242048c05881029033209c050809d00fe020c2cb859b14c229a48778a6d1802195c40c8674a1df43bc4484963904e020c03f809d014219d432b87e50b2e167c5308a4d0aa221ec4b18a5519cb03942bd4963904e020c03f809d014219d432b8551134e308460f809f0136339453c8f6b0af2031406c847b090a258c87981f103fa294438c823704d143ce35587bf065143be875886f14f243bc4d38bd321e3176466550ef934a2e94050809d0cea189c5fc50ed898623142624ce5934e2f4c67250eb8df21f92874c2fb0f65439e1e590e586260e3a514c7c11451438e6de8ad0a1b70cfc19d817121b54386189833b21bf0f1c1e4806aa1bb0c5434b833f06761afc360817109f6436e158806aa1b31f143e58391072e05d4151806aa1af0d641ad804aa1a324cc4e750cf8d2e1b0a866c4fd02ea01aa7adc54d1eb543260b18148a18f17342e787ff031e058c0a350c3a16e1fe430a8df5187e42fe1e6881e9deb17042dc818502aa3bd285bc7f9104220741e78c3ea16b371c482904f0d55429638982390dd9427611e909b894a1bc284cc40f1099424617d87ba8cbb197432d880a8cbb270c44c865d084d421e4158c0303560af459750838a7621ec33e5081804e0094357507f803e0c2c443507b8d46413a838c55120e233024ccca4d002600540088998a0e70c041a34471898a11c42605065868e0d2411680f7151d37be19f80b71bdd1f9e1cc842c8017002c3f35061801641823f4c00b0fd140de005903697bb002c5ee4bff80162ffa5f3c00b17cd38060058e009943002c6504f7980163de275fc00b1d7d021e00580869d2b002c74a40858016021201ec00b007902260058088807f002c01f40418016010251ac00b146930760058c1c9bef002c6fb4c578016315a6fac00b1be937be0058dee997f002c65f4cb3801632ca61fc00b187d2f5e0058bd6994b002c65249c78016271a5d9c00b176526d600589b4968b002c5a24b6580162d925bec00b16f901ae005806a9c3f2f4c4ae88071cb2117c2f785ed1c3d40d631b8828a063059c0a34ff58d1222e27b4c60f1eb321bc40e4f2b87aa10cc0b7816b10421f4419e4df982d6114a6eec16f0389347e0b481489a230c046fc87e49a0b0cf41a083590435284642c8d1e90230ec44084a059702277450242c784560b1c36b4a0983f628160fa8b4093fb07dc182832893eb3cac5c449f18c6e3d624f4c857109527963ad83b31011276e43587ea875b0eb40ff832c93ab26945d287711b3925a618189d6924718ec416483f8c7a3152419c4510f5611321dec5330f610d161fb8b42857318dc41641d78fea215c42641ab82fe060441640a58a3e136a048c8530f2e213202fc809005f2f4c495402d8e3a1b02014c2c5005100ae0eb81cd064900a615c8424803f0c342a2895c801f02945a0400d84460d32005c00b001a003c01789e900520c244b7883f13460ef44f8907b005600b402f8a1107e6007c4fe833f068220cc1cc880b137a270c44988991246109c50481af20fd007e01789e920f600ac016834107320ef44f8805f14220fcc005800d001e00a4184896f107e268c00f880b137a26dc4e18893174a2264491882d084e282431381a510ea2efa00fc02f13d241ec015802d06820e6419f83bd13e2017c50883f30016003400785d9003e28241ac835b10ea30b44c38999132a08b481086271812272c07b89110699007e005800d001e00bc4f48029061225bc41f89a30bb240c44fa85f30bea0ef44f8805f14220fcc4ed89d5003e248c4d389a513622f4c5d28899101220ac601882d084e109415e8181052e2d0a02fc00b001a003c01789e900520c244b7883f13461efc1de805f0ffa06ac2ec903113ea17b42f289fd12d2190c50283991bba267c49189ad1362260444c89e507ce0d144318d110122213c4ca90bf1a0937763fe87db10be277c42686770826070a4f2c64313c9281601789e920f600ac016834093cb0ef44f88427034a218c33b483fa0f600ac01683cb068106ae01789e920f600ac007800d001600b4401883f003a430c19f83410732202c4de89111126248c50481ab06b6281241fc02f13d241ec015802d13ca20fc4fe802f13d2003c006800b137a2444449892314121f6c42f81ab13be28165028999140303dc1a649e58016003c006802f13d241ec015802d140200bc4f4907b005600b441f4029805e27a41de89f120f600ac007800d001600b401483e912de27941a083990796268c419880b13ca00bc4f4800b001e00341de89f100520fa44b7907b005600b41a083cb218627d44fe8a01867e26f4449892314120d6c2d1899893cb0ef44f8802907e62844431800f001a002c01481ab133e0ef44f883e912de0fcc50887fd21a202424f0cedd134d06ae005800f001a0ef44f883e912de0fcc50887fd0fb6217c0484029805e27a41de89f120f600ac007800d001600b4014890f1226244448b8c1f129a260449689b11246282419f834106b20d6c1cc89871332) (ReplayFast.packedGroup 6 0x45ee6ce8903222d45e611b826aa2ef1dbc6bc517587fa45ce4ae9171939220c26bccd79199545be156838ea2db2294477827aa2d73bf44de5169a22e459e4818fc4a2cb1dc452a51638b322a028b0c0590e4e14ec37a867306c20d7c0258cfb0986119c657515f8e4e12ea8aec30922ad456e1848aaca2b314fc8abd077100d455656481fd1531454e2eb85cd02d2051a8a8c0650c49453e05c8146a27b2abc5408aad07d2392281bc059002240da4fcc9f915ca179457844b3896212cc27f510789de136a880ccc30bae17340b484f90c49439e0b883e4a14b2aa46b38a92a0ff016400980150022268a825c4ab2083130426184f3092d40ae024826e9fd701241364c5185b62d7602c8c5094631bec5184183863e060a379c75316b91bbe02c816500d5187e37986ee8c37186c033861e9f8f15047e34f798f7e41fa504c02514112e0e01c8b828307209c0c14f5594063d52780c7612055277637d89dc890311842404d178d12345a75cc6fb1fd53a163c190a49c5300e48204de18d363ae26d5c7fd1bc136263fc90e69ac3117482540438fb6010a69dc4c10a2a1312655c0590026004400a8994992701640098011002a26aa51acc931469128602c8789094230bc3784a3580b2004400a8013146930be02c8c2e98a3004c7bc4a7d878a3a1253ccc211b9929d6184834a94e31bf46de4a6d86123b72534c6890db129763b8882e94b30ec46ba4a5187e608b48394a4d86321f624efc71b1725016602c91068d9f1b3c68649b9874e28f202cc0591b5629b24b1c0e506ae0cfa448c5d9100d1ace1d38808813f0fcc839409d8e161bb204dc1e90479020e1118bba810321dc798405d8fb62184780405980ba29f453a885d00b101fe1b18c5080b72d344df8cca80b329d4655805d14fa29d43ed8a69149a277c53a805d14fa01643ed86b30fea1f645348a4d013a026c03f805b12c6046a02dca7500ba29f43fa89b9103a01643ed86b30fb2224403f80831a761fac2a8878f2279016602c805d14fa29d43ed8a69149a21744ef405980ba29f453a87db14d2293452c885500b23c0452e40598fa2296453a89b900ba29f442a8821073220743a68083010201fc58d82ff0d3e016c02c841f07be0c6410f809f14a2275c6b08a7094b329d402e8a7d10ba29e453a8a69149a017453e874f14b229741b08d8894b3020c040807f16360bfc34f805b0762453c52c8319043e027c52881fd1c51027e53a8a69149a027c04d808106c64404137514f87620bfc53a8a69149a027c04d8081222e26f44828a19064a29440f8836304de099438b81e9048545360f0821aa2970f2c411514981ca0d026c9c3b120aa011a6c4c09f013a016c02c8d8908ad29d66c98a749a170fa4685514786ae039473542bb884e10b415d82e6a28b1c9c6f84cab8e4e1a7c6555143890a15e28a0c301069544fe4de8911069544f632890d29ac321746b0513b8d0e07343545139818a373a534c8910b3a29a289bc7df0efe323a89ac74f1a5544ce3b88b3690331df441582c51ac5017602e88189a7f307c3534a6192020c924aac01901d1017669f8a6100ba25526e5cd53105d017602e8a5d112229a46bb83611b9544c66be882aa25f33ec46284c2a2530a5417350a797a6338a6b1c6810dad226e3a7868319ee1aa41cc81f1067502862ef8cca80bb226c52880a114aa29c402e8a75214e40e252ac3f30d021bec116897f0dad0176729805c8143017444d8a510ede44a44e588932072358c53a405d94f21d3c02e8a79113629441f98081104e01fc20f841b112229a4041912d225e3c2c52a8683014220ac4e48bd3131620243a28399074209c452c90e58ffe4392050c8271122028404f876f0ee21ed43db8a710e1e21f202ec69f00b601743b6512f83fa0c046c2c3b11b0a2cd244dc69f0142027c02d805d11361dbc6c98a750e521ee43da88690ed944b62ef89771b9144ae137826d03be087a6e4c62d1811364e4488d9291372244534889b07e620ac39483f3139637248958baf14a944ae488809f01360c048398b4b044629341b1826c9b93224453487dd12aa3722894c89118ea29a2883ca611a7f224469f51018e2e090c13248919122440443a8a74a20344048834b558e9a2d52893c15b084d44961d8912386020c9a890c3b50bea202a40cc81914e93586050809f0efe358288fc7090fd92d1e06683b106022d1c889511d8ab205143ff85d0a237083c1a0511987ea1df441551178742202288ac3b30849444e1f98b4aa22311cc255510f852e1092886c859104132364c08c8ca2172d843555109828a0e52881c74f0d511ace3598a752206441e40c8a7ca20b251c04c51038d6629d46c9910190c6224287dc5e5100d43de6a886d496d30e6419646b38fa626e487d8a610af243dc050809f0102020c42e8b6914da1a4c35886b322052da687b887514d2217453e886914f221dc3e989b921f629842bd910516d21d3c880510580ba1a7c39390f710ba21a4050809f0102016c041876d22071e343da510194f22974040807f0106036406f8a4d163606bc1d88b3507e643fe0178426a1f7028404d805d0ab643ec67d90fd88da125a87dc69321ee028404f809b0102020c42e871b0f1a1ed43598cfaa1f305142ea50f78f8e305a6c4c45508160f8a6c0c5471dce0ae205ec0bd0176)) (q (ReplayFast.packedGroup 6 0x4a1641592818ee22c1a6b6c7ff20e204f42a8808d0036192c94084d50a2612e43958d6d2507218c3394d6d80d6102c0e3857b1ada43bc7f8820b21c1493e393871d24c6006c3ff8cc3092e13cc927879724a549fe93f8b18a503192c3c2924ea4ff2c5c5558b0d1d5634ac55f527d86b247f293dc359067549e65858a4314ee2c445548abd058f0c041635277963218c458152758c622bfa939c69b16ed3c0e3418f02a4e309040f7526f963236dc58846e186321ffc3ec85d50dc20e2c0f7526d8ffe4982935c631160149a65918b08a4cf20b462986a6a4cb18c457e52638c822c7a930c7e10fb1497e2f68afca4bb4974543859d15c949762ca925b8b322a2a92cc7ff0ba60e14411525786022cfa92aca810b3e2aea929c673163d494659a880715a617b456b4c318fbe30c2927c5cd0aa2125c27984af0a4d49362fd90210a7621ec808919d0ce933ae1168ceaa4970b6420d5249832e02e408152479622179457a519390f6464a807c6f9191a358a5a8c71d18890fee2ac8b5087f30fe41fd49c790e6403c4e352458456490e3ba86d6a433004c90c502590f64092920c4f309f219f291fc2fb0e2609b291ec3db0ece207a91dc55120e23fca91cc06b210e481a8bcc20722f148de29d8678a46b1c7c8dc52338622265a918c7d5067d48be1088342a45b1a4c38686ec9e0b04a4782522b85b208f2913c7f5244d48a6388861ea44f215c8fc51e18d264782912c6930e164692911c3a70d66404e809837c93d31fd43c389e881d315f46ea80e8a44319942bc521f8e32099a8f6d1ed06f52f565ea911684cb0bbc1324b7f8efe2dfa90ec3b1084d3d467a889a6a4370b3c3db5219802200544ce52178f721ec415582fca42b2374454521398ae1ed2908c77f10ca213a8bed17d071d2f461d08e4917a224aa907c06b092a15e2906cbd31c59482e8d8857aa413083c19f458785e21ed215fc1cd057e0a342c3496b92d619820f4c1e903c609a27e0c7791f81481e070833ca40b01ac8cbc7ab0f420aca843c3d307a201aa368c0e300d5091e1d88029084a0c9414982470b0f08cc8cb8202801f0fcc368868b001d0a5e1d8892d137a272c2118427166a332414b908702b6161a901c425240330a4192510d8c1e1fd4886504d8cfa413433951f9997e47e440f881d0c2e1fa2007c3b1060220ac4e589c913a224144888bd311320d1c1a48cc9166a0a4c193802b02be13ac00751ff85460a1a104c2090d8136de3b88db71a0d47f6103833aa3f7208440e91f98eca1fa28fbca190d022f8a8fac20f0d8547be39a85b8a19721943e787c923de1e1c3c28013081e432a8f9c3e906f547c63078a10a3df1f3c3e490d310960684323840d002547b613881eea3d71f5c10583db068147a60d29146a3cb1e2c4254ebda3ca0f6c1ee8ebca3cb1f5c3e7834123ca15cc5ee8822a3cf1ea433b51e58fae039c1a051e387860f0403551e18e1628d21e7c3cf079a01aa8efc4cb16853af63e9806b17ba3af28eec85723ae32fc8edc3cd1bed476623d8580a3af215c85b51d5867635b41a050c390de430a5b8c68319ee1d3c5b84a61932e2982887c29d221d474e1858225215147460a4806b03320f34140838ea39f03642bd51cda39a2a8c37e8b06a39b1be437f8aa4a19b2c2c37f8aa880b3016486650d780b2435a86cc05921b1436e02c90daa1c3016487050c380b2430a85bc059216d437602c90dc80170164005506180b241823f4c0590fd12f7602c8bdc97ff01645ff4be780b22f9a700c0591c01328602c8ca09d7f016475f401380b2004a008c0590021005602c80149bef01646fb4c5780b2315a6fac0591be9374602c8dd0997f016465f4cb380b232ca61fc059187d2f5e02c8bd6994b016465249c780b2271a5d9c059176526d602c89b4968b01645a24b6580b22d925bec05916f9012e02c804a96db01645b6406b80b201aa68fc395071e066468f51cb8e221e04253861ea3932be415c8b18a38f01645ae8011002a004c020861ea38b1dfc3ef91370dd6129c61751c38d021be435351c180b2181c301806aa37f1f5c2a98555067e081c01e51038d06440a8dec0590fd2207c8ddc2af06813f2602c80151f91375e02c864b0c9a375a8dcc059042a415c36084fb21b546de1168afea36b1f1c3e491a4a1bf016486f43e182ea0f827e8c2b1055e0d0a017c02f222d397e07083531d1922fe45f88d0984b17b466548ed80b200547e8450f82d2453a210c1a11cbd0b1e11686fb0d0207f4355897112f22e1c59d88ed176a358c36c834706960b1c12783250652143c0c48295084205744588c24a3671f2c3ea86f11d1e0b6c11e51b180b21834308806aa35f354c6b151ad81fe068a8d5c0590026004400a896ea35305cc19e51a780b21d7c7038bfea34b01642498b250d7a1b046ea84fd055e01aa739c7dd1ce53fe63ea87d3033e3fe28d1c01b050946863ee87170dd9467e3c58852a29f065c8a7519d82d6070a7f5c72b1fd5466e4bb8b90a3330b840ac519791c223628cac22d045e08028c9c1c10cf542b62df85b9030e42b28c8c7851091463e207840d1635463617c8456a3170ff4418518980b21ecc3d882f90a7237d45d98824a30f06dc33d512fa25e461602c82630095460e4e48b36a30303f4042517f900e240c60440af815e04ba8bec2710e89) (ReplayFast.packedGroup 6 0x11a40444bf38b0a37845f987f7247641c47b54bf38b0a37842a883e724b24b5c20e92d325ba2fcc43c857b20e248ec3e287ef096a4afa5f9c62717e54b766f092db883a4b660478654a2ab455455652d18aa24b42933d07f13261a0c3a79266a40b189c90252d7a4b2105a96ac485010d37860468de0a5a716142a8808f0116374c968c5cf253b41c42bd529986ae0cf292cc5850ff648ec0cc907118a715442bd45858b0a330c94e925925a220f4629929910e2106a968c7ff10394a76143858518a61c9c94e83e708f61bdc968862714714b463ff8cc307f61734964c557212f425c00e52a796c23a8a94ec7ff19864a649678015002200742cb87271f91314e2c287ff19860a1c1f3841105aa0b3c96085d50b9a05141c2813d010e208c6294d35922233a2629c47b090601ac15981f10e4e1c449534a39a53a4a7c41689cb11261f9469a4585850e16149648cc32532107466192cf1472314a967c64b0b9a4b362ab85590111314e62985cf259700540088643003a165482452c98b0a4b243fd8199083928e600a80111472125a964c7fb0b0a330c2e781a108394b1e43887b6a587165c58b45859986161414392c12586173295fc435257d41c60599070a58b1f9458452238602488a961c08b059e0b7404784b50f6e20f496192a90ca94b0e41e8416a583155c2ac8086a57f10cc33e4ded8fee1fec6f692bd96322b84755929f1656445a2c2c7270b094aee57785a116094ad62cb8aeca53f3a9c58c528ba5463c0c93f87e5134e269460f8c21174a20ac9408ea30dc32b3c55e8adf14322aa22c2c7fb082e0b3c16e84b525522c7a143c2871bc2004c2c286e10d2e1ae495846e18b0a0a1c3708de1002610443ff923b070a208c2a88dd30b9a189c09e831906de101c16782d507ce11ec94f9273256a1bdc394928aa56f2b641d88ab6a51749e495b882d25164a8295bcb0d157e2aac5898ae11d560c041d889d6a56b123c035820b05654a7e2c287ff0dc248ec1c288230aa20a1c6e985cd0c4e37840098411240b0f9c5f9c47b0dee1c449518bf3199e2c625f9c7e5253a26945f98ea68b0b0a1c3708de10026124c2c24de18342066495945858e4e1b8404582d905aa4adc00b82871ba648146f092b50aa211ec2c2929ea573169c54a45858dee15442bd87f703e2189c78183e725464ae441689cb1b8e35443558ac9160e345c2cf8585151a22e40728303156d4ae61f38b0d253a1aaa95bc551002e4a7c94bc7cd252d48162a892050b9d378616e808b0dc2154400b84af1bc21f1494f52b58ff6022c3708551002e4a7e902923a8dc30a1c370929f0d2e1ae4958801302860684959cdd30b9d4ac618c82d9255b0a0c0f752ab8822104c009529f8dc20a1c00d847b092e330c03484af253e1c4439381a1002610441418c2f06321ffc955914b255a07bc3958220a55f166454852ad8ffe1f4c41183850ba94aae39586f707ce4a8c3138ccf25132c64586928914194a7e18c87ff07ce49642e785cd02860e2c3e987c9002630bc16e841103de37840f88727253d4a865518b071722354c6de529f8dee1cac9518f0325421aac4b88b4d174a2e1c4d68a0d105a4a7c2c48d1715d1283681c8aaa8dc3006c00b86e10f9a1f4c35884971986019c50685cc8dc31c74370529b95562c4c59f8b169847190c58f46e1850e12d4257801b08f6125c661929900ce1b8403480170026051c16e85cf25364aac2ea87c91bc21954956872d0442308c20b52ad9eb207c41f392a6a557004c16e83e70f8a1fdc39380131bc207c4953c6f71e064a8c95392a0a55321ec3db52a78c4e1aac4b88ba5105a4a962cb8aeea5474a3458b52a195ce2c3494fc59725194a764b88b4d174a26b441687e5162d4a6e00b81470b9e004c16782dd107a1eda370c6e1253306840cc85cf8b9e1f3c2e946e1802630bc37082d5252f1f440f746e1802e004c617814705aa17543eb81ee850f1b841439293811a023c20e513583062b3c54c9135159141c60b28146850f0a1c2a886e1011a005c3fd9071240b051c0b2857a98bf0c0c62f42878dc2023c04692050d2e1ae414385130a3a3b84949841ca52b19cc21d8674a5272c7c33988670829497e3448ae8a36f46dc55042878dc2023404782870839493e29f8ac2850f481435c86970dc2023c04680170ff6192c62985cd028e1f5c032870b0e4a0a1c93852058dc2023c046801b002e125c6618067028e314c20e4d6da4be2b9a629c7fb0c96174a370c08f0ffe0c64927907107161b8434b86b90e3e1c1c93846e18e4e1cac3ff924f20e20e1441192050a3a1bdc6b686411d16189c09e838b07ce20b44e588930dc207c43f28c529a6b2c247518b148dc315443ff847b0dee1b842478d3500d51b8634d86e0a52310d421887b6a50f0d4c7b64c5396122c54580910318a630d2902d24f0ffe41c41c288231ada04f41c5855107ce11ec37b85cd09aa144c03587110e564a44339920503e2082c781928724fd4a46035882307ce11ec745928f05f20acc0f89287a50e4a32947c08f011a106a69ac82306320f9c2bd928f05f21f8469a82b2a51f3a2c781928d251e290459187e5134e224c60f86ab004a07f450d8a4f15360a5c554528f81ca2912946cb09161e2c545c8928b98a63a8a944cb611d4d4a1e78187e5134e269460f8ba50d56))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2c23d86f71bda12bc25a87110e5619d433989a90f2e1eac11f8f8725160ff492692a7155908fe24b8cc300d2173c8638527031e005c008823f05120b7a926cac907da2b627c3c57b01be33948638f8724994c1694e930522021c4439589a908f61bdc7f285d9083a26f44db8dc71aa22e9494f90e31d464a0459b5305a53a11ec37b8ded0e221cac98c87e5135a26944c08ba521c63a7c1fe9304a6372b3c1f68adea5472b3456e83ed25454c6656683fd25454a7606087fb253a1f242a88c2301214c5e0fe8abca53b4a74690930f8c0a32ba94ec4b5261a1cac060929d10ca4c3c9898787262b0bcc3db53138c961934976530f90ca1cac25c87fb22020244427848f0f961e1c3c287991fca374c30385770bae49249879311031e115408d836aa62300440a3530fa10e4a1c7098452a61b190c4318673261717ec657529d8e221fec37b930d0c9a26a423d8b1f26164a7491d530d93521fec23d86f722023f94985c5d9261526a65678adf07d226a2985c41d137a371c7519268a60f1a740f6801303d61e1c42587ab05bd4a9e751874f169a26b44df87e50d662b3289ec3e915b11076665841c88db44f455a43898c82149a060c72701810a1e189930681834a9c24392a7090a0e240608287168a17fc3958711096a4a9c23384690aae1ffc23d90fd136a0f3498186f708360f9c16a82cf056607c42368b09162e2a9c936cb0f240b459456e446d9e064aec95086ab12e22d345d289ad25f240e42d08aa087131c4406092a708d2119c25a930308da155c3ff92050712175a62dcc5b1b790e261c4926ca40b0304953846908ce12d490293038822104c00a864b0f0a149a953c72b2606124c9535305972249d2953c287260618142fd9305238203041f3847b0dee1c4498583c1254e0c4c97852a786de49e478192a324fe1f9495392a0a6170a1c25a9305260618142fd855101821ffc43e921b2613106c87ec1a121f94c1e18c821ca60b0a1c98185fb0182102c3038413038e47042bb84f909724c1c15682a10ffe1cac9828313067a0e541b6924902354c1e960840b260b1cac1b3812314894b0618992c0a6070a1c38e8caea603067481b52ff8502425a652c86d19494bf607a8ad0a5f7180403552f995de2e4457452f782e605d41a0443581ee2a0a060c71d018110ce21984350cf54bd62ff8b1ea5df219c33d81c1255f4b6c9578aeaa5b7167c2cb8a86967b0e9c1d08aae93532b3c5888b15167a2aa220ecac917ca2b62060c287135217ec060841d03424b6a948d0870679486e16e921a883b1c9c4d484b501820a1c27c85510dee11ec30285fb1d164bbc2bb83e70e221cac78192a3226a105c5209087083a023487e878d0fa24a4419e52ef850e26a42fd84b50182470425c872705ba022c9778416a5e7421c978d28714894bbe80f9291087643bc52240c1850e26a42fd80c1096a1c9c3258847107a068490d92ed9bae4a1600a80130022329a060c9a90aa21fec87e8287238212d4060928525b21052974c59b16054b664328785203d4a1687e8dd300224b242eb50fd811a06646e985d681830a1c4d484b90ff615dc30385fb0aa2023c045840d1ba6071c2eb81470172046c87e8711018143f63ed8a4493530a1c27c8cc3195e43f400c855725924a143fb85d71352068496c841ca58f0be496352d98bfe068496c49a98fee155c00d8019107a211440f87e913514a1623d8287198612d4657872725d2176497586f70e221cac1f392851d561d3c95052859e064a12975caed0b2e2c52942c807137a26dc6e38ba5253e1a9c94252e980324b242ab87fb0bae068441e88470c96486c00a52c982d206640a352c1a1be0d026f0c551253a17422c2c49100d50a1e2c284930b0a1c8414346b19aa62e42143c2870b0a1ae435892c11bc24b249738487212d4b263ff83fb25924b863ff83fb24b21732960c7ff011e0b5416792c11ba643e42ea8087070a04f424592e0a5cf004428e90f98ffe156487c52d38056091a358c58509261ac2965c7c524754a6e8438d71862e35c25f9cb9115960c0c1d38fad0d651ac62c287210d624b4c2c283e70dee2fcc31392cb0e161c9494d8ccf25b94b2e143858525a61ac45f98de1083a023c6e992c10d7212d424890870caa4afc19d83430fa241c42ea50e39596438c54c529b95a20c2494d5295963e190400a801124a7165c00e4bf3963e12d494a46b1a5a616141438493081a1fec6f086b125962fcc3ed8845106e17346e9851324a54b368438340a597155c2ac92cd003a1c6c2cb8fc897e71fec6f08bf30c964b2a972c59500394b4e9698416a5c72b3455d830306f94b86159806aa5ab036c06152d39bc2161435882870ff64b54246855124764b4c42287d9017e021c20a52d38ff64b4a96ac5850e42308c96a52df8b3e2a0a6a4c3031a914b765758acd161e2aec181853f1dcf1a247738b90a5af4b0c57752d5850e1fec96985570ab24b040428414a5a717442e681991ba6499e047841497e71f642e885cd017e49622c2c28707ce1bdc2c285511bc22fcc3ff923b028a0e1441192590b9a4b54203840b0c4e11ec93392d2a5ab16145f987ff050e48ec0a292590712378496b92d508354b5e2a887ff0b9a10449678643108a00543ec869d194e1c3c6eb52678c82486400a9266a5a7121474a52599ba6) (q (ReplayFast.packedGroup 6 0x261c3f281fd22b507ae39581ea83db08d416f41eb83da4dcc3ff8221216a3a942ea813d0e2207ac38e86b90dee208c313847b07320f34035848f25ae3d2c55d8aa716120e245874f4b8fca269c60f8f031e924e1c7c186ab03fa3d2a0f6c72b03d93aee5868d0f163107b60f5871d0d724dcc3ff8221216a3a942ea813d08c61c4486a831901821bdc93f838f1c5e284c14081ed255a3aec035527f9e0649fc313847b261b0e649c393831a1e2c5285ac71103d64dcc86a83190e3a3c0c11087ff06de1ae4060847b0dee42d43958281071e0e641e683c1261a49fa9c1c7e5134e307c781938726973a8c84986aaa61b4a8468792789d77123c93141eb8e564dcc11090d50e3a1c4435c80c1096a3aec690930d269604f418c87ff26261e1c141838f262a0f9417682df0f6e07ac9c1532b9676450298ac78710ca4c5275dd373063208843ff80c1265642d43e3828122de3aea9aec06b091e2c7a98bcb151a1e2c2286ac71104424dcc37b92e10c4e3a9487c899f132a4354486899ca1ab4dcc11092e11d4a43e4043864326253aee9b987ff04420c643ec90d5262e192c41a84b51d754c5e18c87ff0b9a42d46e98281011e49c285ac7ff0b9a1744276813d00d535a66b4806aa12f050c1cb4d69879a208a3cbc28103dd0886393855126e608848618b1e871307f43b890b51ad1088606093730e3a154424b80690d721cac1108067095e330c25a8797163e4e2c1c45093a62e2aa21c4c7d70fa60e241f2887b26ba3aea3cbc5510ab2425a2e5c3f315b50e269c587d70fa61ffc1c88e2f0b964ab43398797071138864c587448d734dcc3ff80c106261ae484984f90aee470486f8e212581424e3939092a5432b641f992a0a7230c4c1df9286a63b1d3c56c52ff892a4b02849c0c126e61ae42a8857b01be039c67283130ffe123c86f806b071e0a04849899e8d734dcc18987ff01824c7427c8caf21be1ae4390838f1b060d040a292ff0ddd4c76393931ca71f07c4357531d8e224c729c3cb0925023d2275dc013255a3aec16687b6a70720d43ec531d963e1c7424b806926e61ffc8a584b5018211ec37b872b25064c7418987ff043607841c783bf25114c7623d937301824e0c3ff914b21f21c7424b872b096a4a0c0338313270e420c43d83bf03824c741c780eb0c820d0c22492a905ae1e329c3c6f725064a269449387251a165c9c6cae9153a4594569528d95ba0fcc9465289a5122c5a9c5c1430c8a173a9c4c59715d14e1e58493858b2e2b9a956d2ad00254a0e3219282a7070c4c3ff84ed1986437c35c838f1b064b040a286ef05024962329c08f0ca5355e1fe8d57166d4e066aa834e9f5715447b58fab24754dfe0469070a6fb2c0c9bdc59d15254de60fe89f4a6ef2c1c5528adb14322ae27f2c5511fc918d631a8be4a6eb0fa456d53738e4e02fa99acae9266a2c429b8c34106760d6c07550b18fb61fec42f90b0a6df4d9454e536da5364b3418a899ea2cf459c5f2536b97ca240c6ce53698b2e2b0a9b3c59715a54d961168de6a6c7202c59e8aad19922b029b0cb3d268e2ab29afcdad10154d763208672a6b720b43b89354a6b302e401e5357959e2b1c2f68ac2a6ab2b2c1f68adaa4d749ac58b53518c8a4d442e753538cd6114a930d2611b3a34345635351831e19e29a7c0e324154d3664991ab1f8a48629a5c7fb0ba217543258dd2a693061409850d58c9a02343fd80c101221f246e990d4a68f0ec456053459732279a72ac1671ca94d0e25a8674817f1c7405f534181ee2a2a6fcc1711bf14cfe6e993250c96213a99ec91112394cee90a8200971f2e3c3f253398b3e2a52058c0b100794cde1f48ad2a66b17b457f53339d362b2a998c327156d4cbe10281eea65b046c08f835d038d4cae42993250b994ca6108833a847f08fc95153278d662ad27f2cfe524764bcc2bd53258a3e374a991c11b14894c861f98ac0a63f06e4841530f81ea2b345648a9922aa4c3c5655319874e0e0294ec31525394c3e8ad87e4a53b082c938526195c2343456b515b96c23f727b5c5cd25e617520c8c30122b502fe23d86f7253a02fc3e785510ab232bc24b84b519861c443958191103a21bc58f42898c6236da0c8c0670512189c0c842898ba6051c0c781238cea2c7a05fc123261e0a247b584970fee330c2ea80671d521c4469e80bf253a49827b5c7f724763dac979c19b20e10a263fb828882474a7423d86f70246189c388872b03234bcc0c88b09154e2c545878c5b1d4506460c892f39e062c345688b19253e3aac5898aab061225c4116900b25732e1c59d928b94521b6289ac1c1210508fe51c87e5249a269c4d28c1f174a3a8c7fd8828832328e43f2823f134e307c0c84d0f9a1e3a8a899c7ab162e288695c8b048f574c643f289a7134a307c5d29133032220b211fc3fd159d06461fe928a82474a7411f91350e221cac091887b26164c72091cf03097211ec37b91011fca17642bb805b0f5629141a981231442064202dcb0d1632016c94f5135847e4a743e8913509f232bc985872b0e223a2c78192f30f5544d611f929d226a21ec98ec4b50ce544d623d86f7163e1c443958f031d164c6489a8a41260b339452252a78b1e2572899cacf22662c42945cea315911eae52080f5226a2b3211fd29d01824c14985823f051317347f28cc2847f) (ReplayFast.packedGroup 6 0x209267cc18f02c6070a269c71d16ce1fdc78186f727562f5c2698c8d2735134e9d685a909a6323454e8a4f1436278c3b88f491a2e143468387e5134e269460f8c21174a1bcc67c8b91031a0b148218b2f019e27f47ce8f0c89a71dc43f28f49201e269c4d689a5183e262c4758981174a345c2698b90a75b40fc55153ab8e3a1bdc3f289ad1302341c4d28ba517221dc47a48d1711d6269c4c58c1f1e0616a4950939b09a64ea61f98a9a89a71bcc162850d1fee0ff469581fd09a52d9e38e8b6716222c2c5548ffb261f08b48074b678e3a1bdc5b34e6f90f6387e2fd902097e71d3c60f8bd30de63a8c8818ccb19ee139c0b083211c3e3f5a5b3c7e517e6269c60f8b67154a2ae45838e2983fa440a5b3c7e5135a26044d3898b17a61ffc78187711e9239bc3138f4b19ee1d3c9a183990e8a1f5c98744d39c521aac3a888f1127e116c82d84d316cd4d0e4c58bd319964d0c5ba4ce395722b6c6718b06a74f1dc456553a59586367456953a3931e27329d0cb1f148a2c9e2a88b2696ab30845e986b316aa2e229a5c55101ce4d2a9cfc3a706060dea5cdc22b17354e7631f8830a1c715442fd8ce497e71f944d389ad134a224c5e98981174a438c5f98ab9273736f454b4bf387fa2fca9ccc3c1054a0e3a93fd27f162d4e5e8e08cc0a72b08b41a652cf827a0f9292bd257259d4e4e4889072a323192c8c8538b8f0a1eda9c3c3cd16892d661168dbd06022d64854538386320e5c16f81430025442618d9108a6e7437c1c8535b8dee32124bbc97710554d2e8e0857ea687176426385cca62705141fd905f0722175c8e092fb02ea13bc312530f84e20e3a6f6ca131bda086291cc35324713f260088fc8a5f717f497d530d880e28e296cc5fb0af14a8e82f91c085d322c447b82e8a5130ab48e0525789b20222902c4d9002945460349150a203360c1ca82d50509266e5888aa9162a495c55e4995933626544cf9257130d37b615683929987345c58744b58aae00540a185d6847f36b440341eb9f1e31d2060d26524c502fe388805b8e4e016c0f592f50e4e016c58f86f708f61c7402d80bf03d6176411f80c1096a4b62060c7fb0ffe48146f640bf80b61c740f584f9092e155c00c84b5198608fc88085d70c024a2405f8147031e218c33d40bf818207ac27c805b0e3a125c2ab823f220212bc9448cc30bae050c05f8863002a1e1c4275205a40a4a8a944c1eb09f2016c38e84970aae08fc88084b525124b668c992aea513016c38e872b08f61bdc94452bd95ba0ec455d529f99922ada946c3fd20d1481697593691b5e4d9a337c66f08a5456e1168a9c8d73241452c405b8e4e016a25cd2c106260a848ad405b890a016a110c3e9159d02fe3c2884f0f52149a02dc05b01821fec11f809103d613e42fd91c10aee181c9b990d9097212d40a28143249202fc0e39322817f4c5496c92851f91016e02d87ff090a02fa02dc48503d6181424985fb2382154411f85d9018211ec37b93730d721cac781805b240a0514110831905020e3c1cc931727061f9493289a7183e4d2a902c5d723ce417c18d9258a3cb478c1c9423f8e4e07ac11f85ff251a2c7a331cb0f16124814553423fa51a2c7c0f584f90c0201ac33386630cca479489e928d0bb2030423d86f705da1edc3b792bd047e190c322862725d6016c41489c917a610744058399253d08fe94681eb09f24af439591e5227a1994331860100d60bb43db878305ae190c2e385c50bb2030423d86f720be0e4c1e391e3047e016a95ec48723c94a3624291e583d603049b984f923ca1c7424b51e58b8e17148e085fb23ce417c18d91e4a3cf0c641408396a3cb021c9898e94a27b19043228014a18f0c4c3ec503186260efc1aa8f9f871e0b2c2274a3985e6114a0f5c72703d508fe1b78f0305fe49e49508ea31f3e4e320f5c1eb047e4a3400c84690aae431c9a147aba3ce19d211fc1eb08d2155c00c8a39047e1fdc2ea84632062208a11fc1eb147208fc3fd848708f61bdc24287110c4e1eac96b51338fbe479211fc23f0c864a340f54833a27a2b2211fc0c103d628e423484870aae175400c8ea902c6118c818862708f61bdc4198711047e4af456848338c4e1bdc94f88330e221cac987835322654a7e43d864108a60bcc00a5295a6b620a251cc1eb090628e26b4cab103fa2a7251cc1eb0ffe11a42ab85d5027a35a40f58a390c864a32143c287232d4a362428b1ea2b7437c1c74287850e0e3a51cc1eb08d21ffc2ab84630baa456c3888a38a4ff0fcc56e526398122b6251cc13d24c6121c37b847b073228e424191e29473189c51c5263818211ec37b848724c649fc58b8973253d49fe3ff8313071e09c42438f0308f61bdc93f8b15161e2c24751874f0ee225c45b78744a4ff1ffc189838f0906006c035827f090a4a52931c72b090e006c10e8483090a01ac8cb827f24c600528adc71103d611a42ab87ff0baa118c09e80c122b60c4c241806b21be0e3c13f829f1d7600528adc1eb08d2155c3ff85d508c6121c09e862708f61bdc25a8483090a1cac03592d7261a006c10e915b002a09fc17682b2a2b7189c292901f27064a3286ac2f700d53aee28b85250f6d28e675d931714723d243b885caa16b1f6c42641ed85de07b27a5ccd915450e263ed885d1b5507ae39381ea8443267c4cd8993132a))) (q (q (ReplayFast.packedGroup 6 0x1cac1dd82870ff64edc9e093f4850f4fd41dd8863133628b41438b1e9b1f332c7518cf70e9e440c01384e70732058414c838f114a09c449e8745212a1d22143c313077620d441e864d0c961e8405f87a90ff615443ec930708ee005467184ff0e564c3c86f827f050d338e2e392a2945b0eec4318b1f0776215c4318f030dee16a42ad8d8f134e26b44d2898116761cac5168bf3a7fa2e7e5e98c1f1e06338c8818b9f14822fcc0fe8a4e93370eec4cd87a1017e218c9d0499b8e560eec9fa885710c61bdc9e0940527ca0eec9fa88570e561bdc9e087e5134e2f4c60f886306de1fec8b687c901220f9c4cd874f220649446b48c2515694f063f289a5167626b44c089a706de3c0c3fd855122da28b65838aa3156e0c04516516da80a1f944d28b3b135a26044d393fd0bb2173426387e5134e262c5e98c1f1e063a8c6718cf70e9e440c9a1916d004e139c0b0874905321dd452993c0a80b1f944d28b3b135a26044d38bd3280a2c2c94fd29f15b150165e98ccb27fb2c4455e8aa9060228c28b6c6f319c63a8c67b874f16ea440c5cf84e707720ec43a4877503ee296c8b653f587764ff49fa94050c8617fc9fb540587761fec9fe93f5276e2c7aa01c08d011e1e1420a884e9a4b4c4400a8d24a7ef4fdc3e48e00a7ef36943c78d20a7eb0eec37b93f50e564a0c2ec89a91b5a1072941c53b25054fd658f93f70dee1f942a8855b0b52269c5e9841d27ea17646728cb4a8032a8c56c936515914ffe3b78b74a7fb0eec4318b1f0776215c6c789a717a64fdc2ad83bb0f4202fc43185a927424fd678186f70fca269c93493f5183e3a8c0138aad14ae2fca9fdc41d26ae35b43a7911715a6309456b53f995464d9456c53f78e5626a29fac74f1bc14fce321860127e306fc33c4df98aa237e42bd53ef86ba11529f6c013194d04de30381369bc32cf440441378aa21fec2e881371bc14fae2a887fb0ba241c42bf534b80ca4d2a987d30f00d54fa63e5833ca7cf103c326884ea7cb35b458553e388264aac00a801100394f8656b8be5158d314e0718c52a7bf05f40d853dd99a22b629edcab10b4a2a029ecc2d303ce090a9ebc14501114f561ab80e1037a39aa7e8cfd123814f4e2cd8afea7a3167c5464265846a09929e6c3f3052d1e8e2fe85350ce50eee1dd871d162e1e8c5868b130d021bdc3f289a7183e357c9e692d78aa218142bc47a38e561e8a055c0ab01a51e8e1dd8b170f464f4495285fb2106070499c47a38e3a0eec5558b19161a2c4c3408b1715c21e8c50689bd134e307c6108d5f25ae2c1495285510b4e2a545938abf076207f419680c51a06332296bcf1925ad4f461dd8e8aa79f168458b52339ec248cc43f53cd87764b5a9e5d2bb162d4f2641087a110454f1e8a587a1216d4f16140820b232d4f0e18c8796a783073c8b647a38e3a0eec5868b1711261cac50646638f46198c61f4f7b83423dea2b3c3010d0207f46de856712f94efe16a8390a77b0c0c4cb47998f320bcc17c8fc900d613542934d338b9a34cc2e953bb84fe0e3a9dcc7f7276f181465f881d187e37440b3923b1b9d4ed63b383d71049412600a9048a767478c20384528acf307c6108566a763005c07543bb8e560eea9d7c5510af14eb61cd8424a7072b1c1818ab4a4db056c15d4faf86ae2a42595c6f316564112737c5ef0eb2201a6a9c3c704220c4c19d4cc38eb63eba502c87b1779251e1ae81c108ad1eae5658be515b5198e0b686788a0f251c9c143bb8a0e26d438e83bb0cc5141e1dd8aa70e3a2c2437b85a9162a141c3138a050aa249b46618acd0f5639bc07a47ab8c4e1eac9354cc38b52141c3138b0f0ee21ffc9a1897d1b79141e587877114e6281c28388291aa6330a502caeb0e3a2c2458a8aa70dee281c51f8a73161e1d3c3408dbd12fa307c5e9801f1d4611fc665847d0bea28129d5cfc90286417c9cb531386364c4a1a2c3f506894e6e3bd849f0da94e0e5978099035219829adceb916562792987d1c10aa2039c2bd52d9812a025c215514d802223b2893c53709fd44563f48822928b251404c4d6384561df46b150b989d61a9a821c9b11132269c5e983b5224e202a7c3cbd3183e1d6485c91c29e970b9488a4f198aa24b626afc6f708f6357c02d4c89854245321a2d12106891eae2a885fb1f0e1eaa269c7ff270511fe23f87590d4d0eee269871d0dee32245528b071e964d6c1dd8b112086369e41689cb124b224c81c43bb940628ec537831f183e2f4c8818ea3199633dc0fd84e702c2369c4468925114a20a441687771f823c641fb83ba9e972c1c37b85a90fca269c7a58b1127121fdc8fc886f24e9410e4da85ca9e97280c51d8a6f183e2f4c4c591031d46332c67b829909ce058402b88a5128634045ba863f1f813406284907499131bdc3b88f4b261e32247a44507905227244c58bd31396371c6bc91031d4633dc5ba84e7053205842838d0120e9322682189b519122a6a821ca4f13c62aa43f289a7135a269460f8bd313022e948818ea3199633dc68b881917220a6427381612085226e60f8bd311354c3e3b8930e9e971c743b88f030dee1f944d689811e953e1e7c385789f3b21ec5b4c1c1177d2d9e1e2882489a71c745b38f030dee134c5528ab9160e34ac0fe874d0fca02fc4d38c2127121fdc3028dcf104603145b44f0d90de) (ReplayFast.packedGroup 6 0x2942eb45d382ce05b423a85d30a2619e227bcd290bfe1fdc7c68bb316c613dc9a88d329f172b645648ab7161a2b9c57e8f8b15193bfe29f8efea5eb1fdc434923d168a47ea264cacf15da2c645818a9315be2af498d84c8906f20dc54952f1913a2bba977c0850112021c69252e7854e0aa41a0529b8b2a2b1a5f9c01117e54a46393805aa51735541a6526783be00fa8cbc77124c145665768ad315862b9c5778e390e9e45ea89cc3fd158543de28d850ea1a73e0c55f50bfa5022c323b4c7690c122072287c5cd0a1e175a85cc91d06f94266206840f1f9141562f69158a0270c241d0911707d2404a6fcc76b041a1b0a6e7caa50d122a7454b853f2779363e04692669abf165c5584d3989ce42e265acab70d022ae2611c867213102e605c8d390bae13bc2e84b9f85ba103c8d58cab002a004c008801d13260c2429f8681132d2d960c9819d02412c761a89290945b176411f49d7881a103c83f499b85ea113241bc59915d9016e38e805a8f534d9458747998f0e103442747978ff6104c04285278ab24c4a257c76318ae04f49cb4473831e058c988428789aa01aa12fc4ef0bad04de561915b1da9016e1dd8137145a016a048cb450ece42fa02dc287077602446eb805b10ca190c09b87fb082236ac3e58b1f19c61f2412f93990eda0fee27d857884bf0eec3fd813701220a1c6eb841100b621946d587cb0c862c7c67187c9173d016e14383bb026e02446eb84110c861fec12f8313163e0fec02d84fb0eda437c9dd425f95ba2c54584874f0dee2aec59a89bd20aa373a048c287162a04dc5848b0f0776097c432840b0121097e14383bb162a2c3c584825f01221e8443180bf163e0fee14383fb06024e8455d442f983e2f4c4c58d8e87f70a1c58a8b090dee0fec9d084ae87f72c3c34086f70bb20fec665849f0ee643dc4de43fb8e9e2b74587868114e6281c37b85d9085e332c8ab83f1137a15242a58b5712223544945425f850e0eec3fd8137162a2c241f3841108263f243c284732322434c3e387cb04be2bac1fd8b0f0d021bdc66589bd122235443958aa7045a1b642c6834c87f717642f692831601097e1dd841108263f2458a8b090ff6149c1808abb0f320fec66085cd24ae04f41c284d500d6082c19d91d504be1e5a3cccb0f0d0217642fd8ccb137a371c6af93a08a4f0eec20884131f9214041f38b1516122c3c3fd86f7085e0fec66085cd24ae04f41c2838b09aa01ac257820b24e21e5c12f833a895f2c54584874f15764af498b8a3d08f644e2239c3bb10c62c7c3d080bf077620dc3d48287026e10442098fc90ff62c545848b0f0aa212bc17f830115764d2c3ec84730d3a149c8e0806b09aa1732293c3c7278911ce23b8473260512be3fd841108263f242a8874f0a020f9c21783fb1982173492b813d070a0e2c26a806b232e4f141028abb257a275c553442f8e9e1a045398a3f140e17646659157137a152448888b4826f0a1c1dd813710ae1fec9db8aeb085e190c58e442f8776215c3fd93b725ea4fda09bc287161e2c2434083bb0dee2c549738865026e2bac29f842f184602463fd80910f9212ba217c865159a2c543fd840f081a3f246eb83090f0a464445c899721a61f2c4de89710e9e332c88186b30bb207c455d85d120e210ba09bc28707764b9c4328b1516122c3c2a88137095e190c1438acd07761fec9738b0f16122c544328551026e12bc6eb87870612212c3e586810dee1d3c293890f12fa1cac553822d260e1b6455d879907324bc23cccb0f045a2c54584868119ee26f451488b88a4f0a1c584874f0776375c5878681183e2f4c6af8cf7100e0e642ec8cb4895f1a049778df912f904de3958287162a2c2497383bb081e10344328dd7026e1d3c5668b0f0d021bdc553822d260e2aec2938499095e1b644cd897c8a4f3f2429883bb0ff621948c887c70f961e146eb85270f32481426a87b70eda2d94157927125360222983c309074e275a951c86325454bbe37b884f0ede1b5c1168dcea5cf0a1c58a8b09159a2b741d08cf7137a2444587872b26ca2a9a6e7c72b154d0a1e1dd828725ce190c6e7853b25dd4b9e58f8dcf87760a1c4328dcf254649a26e7c3bb050e219495186f7190a0a1c1dd8dcf0e561fec43293b71e06307c6af92e917a6307c1dd840b06de1544432841f0dee1d3c8818ea3199633dc84085d909ce05841cc82991bf2192c3268cb525ce005400988ed124e07f48554df98ff64d0c3b7884e9b9f1bdc64283bb0ff60a1c43293b725d20eec14388651e06307c6af8bd3199633dc4cd85d90732192c3269285196b0eec432840d05e637e422784531d82044c6e7499b97a6332c2ec85510ff64d0c3b793e727d50a1e65a938507761fec9fa930f050e266c9838cb50dee4a0c2ec8ccd25694c3e65a8b1ea60f48f45a293c6996b0a1c1dd8cb52547190c70f4cb5a7ea32d44cd516d81f62e0a65ac551196a4e8467280e500b613ec8e09095855e4b025f9c013002a264a4cdc3bb27ea1bdc3958bf313364a0c2ec94049337266c58f4bf3877628b68eb8b450ece0f34691499b8776266c32183bb0dee1cac3f289a5167626b44c089a7050e1fec9db855b0b5228b45f98b0a945b1bdc395855b0fca269c5e985510b5228b456c8ab719922cd42ec874d173f02fc2bc4a2d8fca2e7c4d3499b8dee)) (q (ReplayFast.packedGroup 6 0x338e2e28ce2a063101c8184d638df6358a25ac7ff096912e603484b89f5715dc7d552ad86324ab2922c689248946ce00d91b2a31321ec8c444a18fbe12828e2c71123894c6643393f298a7181c6294c238c92308a8c8c7fb2321495e3fd9256a58f1d9c963527d86064c628e7c31524f92dfe3ef8b7ea33f15548e7409d8d2602728afc7df233d3cae29d915e887710ec79550618ff24182946c36f251937e643893b48f3321943cc4d018d2e37e2270c4e11a0144263ff9108994b1fdc6525209862a48228a5c7f9229541d627090749e031a4c78050c9831e432202cc2b100b140ae1ae902aa813025404b842ca80f1dd41188c36a62f41dc9b14f67832222e277bc3ed1b3a3d9c6a44e698b2a2b5a700cad31a2a2a1a694cad1152a2b847af83091fbe34523b4cacb158e493c73445d38a36130a09bc137136a4bd443487f70ed217fc694881d1be6174c61f4769826e4bd44349317252238043f587c70ed238ec2b38ef7280b38ec07a45678ace2bfa700c13725ea064498b89b510d24a44985928d1c024d2e78987689c034bd44348e0101ea26d49a58fe69c0321a43fb881d1c02208461f87650f92155c0b387ed092e173c23a89890a36144c8c284bea6973c0c3058b45187e0bdc3d9876f26954f1655a936f8b3a2a029a5d2f127ea20aa76fcae515a62ac45438edf181e2e5a99ec327277a240298bc13725221f6c42a87ea8ed31fdc3b4875f17fd4c3e1f0821504de09ac1778242a1bb4d94554503da6ca2a8267fc4f10d791b4e2a58cfe87c3083c86e434f8da60d3a09bc3e1278a04da430c7db10c21fb209bc3e1252204dc798883725223cc481e930b958641ae2cc8a82a07b4a447988df125e2064481e906b15722a3c1d383fd1a8941ae9488f311be24bc481e853f03224c2c54083fd1dba41aa985c3a70a7e4a4479883fd1a8a3b744878e7d20ca29fa81ec19115d227cc52f8a2b156244e471c8a87074e2e5c48789111842246c76e89cb207a2e249cf85491062073c13b863d0c7e2cc209bc13723532ba47c6c59515fd04de94883e1032246a409b8ac7249e2b44734c631172904de948813707c246a404080f517b721dc5ed82fb06be39a43e387c91f1a17342e889891c26374c22b86bd02ce315a8d4c8770fb61fec85a87990fda46442078361002a004c00889990b3200728cbc35b0fe50f861f08137252246a47d64b9f87da2e7a7d6c8750a761fac3f9867b0ce61f1c68c81bd25f62df462b8f91854e1eea1f0cefb07c246a49874f6fa61633221f0c137252246a47b78f9125364a4409b91a91ede3e4492e835b0fe21f1c3e487cb0f8a46e41f081250b2a2b5c5828aa10742381499e936487c30f842e84f9195862b945698aef07da30d44e589111f220d6c3f887c70f9646e49b74f91a2c22b0a7b7d1a91ede2b1c9ab8ad126c618c47c889b69edf46a494880f511da0d8c3f887c90f8a3dbc59ec191167a3fd440493630bda14fc56b8b0507d21a2445c8fac9feb26f44db8ba5232e3d7c7fa4f6f95ca4d2c2ec8f6e91db3f9c98b859527062cf44fd8a3314ce2b5c55a88ed16094c5e5458a85152a17b498b4fe795ca2b4c5778ab1150e0fb47f38f3518694ff61ad8c76a6173fd44de530386c631da8b0d33722c146a69488df0a2c32b945698a871c92303c68a512f90f2458280cc8750fe6406468c4f3190f23cc2852c3a1101226f44888d14973f0e841818b6296af1f6c42f87ea826f04dc43a9161026e2d5c9488b9f203321d429d8bbf0ce6045c67d84c308ce4c2a5cfd291173e346643a853b0cf619cc0b781c3011a022c8978d18973f21d43fd90b116d61e1c20a8193177d2d5e09b88752605275e340890f122624444ae8981139615242a5939b187237fc5ab48ed87da2d8a3d5cfef20320df21f0c5d722a213bc1f091a90c4904de3d587fb0fb64a4442e8b6b216a46443c387ed026e0d541af89d7081e463c5cf8011002a46ac009890111da28944c941378f561fec42e90b50fb60f9c7818137159e2c445768adf0a7e0c243e1891716964d9485241378f561fec42e90b50fb62dac94887ed07ce1dbc9fe8359026d45761848fdf26c904de781813715962ba458393350e9e14fc8ae41379e064fec4de89b71222354409b853f132e0c2454c8cd90df62b229fec7ab0ff6217485a8b6b0f0e1dbc78193fb0ff626f40c8841527fa22e40cc84c70a7a175a9fec9bd137e22e44c7853f27ef2dd457353f59e3a272a4dcc30313714f961819054a78f22e414b4b63819a285650a82968f571eac5828b0315fe2d8c8cb890327f54c3e99a930e9e1f14fc63ccfc51dd627223d5cb631e1e2c44589933526aa31e43d55351855a01aa787cb6326a22b3c5768b0b163249dc56f86810a7e3c3c7e2535196c64d442f691589edf17440928f6ea6a32d8c9a84f6f8bda2bbc5699337061231d41d08f6e96c74f149e3835f16c62c0c57e8ac7160a2ad455091b7144a0ff45e58ed496c716545b153c790ee4c0a9e2c87725224f061aa87f281d702cc0b280eaa76f1bec88153518b2a2b0c9a5caed15de2b4c98bc63122cd4c4e57e8b051542459456b530f95962c44589927522ce2b6a2b3cafd15ca2c1455a8aa10df6159a7c6cd331f1a1892699c4fd1a654c0e94887f29f1b05d40b784569a6713d43dd4b6381ea2b0a052c0190ab2) (ReplayFast.packedGroup 6 0x381c3e393fc99cf0d6c6734ef38e460d648dc4ce78626437c870833d042e03840354bcd8d8602fc35f4091979a3e340484bcd8fc613dc3ff8bcd0ede50143b88b050fb60e2442e8b6b232219348244bcd8fc613dc67389cb179a2b5c6868ae10fb61ffc1c4885d23223bcc649864d10992f3667389cb280a1f8c27b87ff179a2c143ed940aa81f417c1424ce781223bc46738090a8170e2442e919127c64122a02c5950121003e180800f278d4f8e326939b88262132700ca8b198f0c046634ce78a7e1a2492840918fc613dc0488ae915622b4c5728e6915de339c4e58e391a19339e7348e3915ca39a45778e0115da34346738f8f1539339e7008aed1cd22bbc68689c917a633242f78e59166a1a7c6738757048a297c4f987e3110a26143824ce79c022bb47348aef1a1a27245e98cc90bde396459a898b1aa218c452f89f306de16a43ab88ad00ae23d44a186891b6e345c9cd905b093a339a734c7ff0fb60e2442e91911cd2373c32690b4a70f22642154ff79fee293a9a6c7ff103a4e1c40f524f9c764972779c4110826324a734c41127c502463f184f70ffe39a44348091216d3bb618d842120be439c0614b3d920a2cf2734cef31df6493c8a2934d1dda3e3429f86811cd227ec5198a6715ae4f1e18083f3278d39a63188e68a49f45149a68ae9249e2b9a9a6cb1315c22c343408aef160a17b47af8cc9265b49444de51a9974a2fe2734ce69076246a45fc524f95ca2b4c71c83b11a1a46a64818cf6a3472bbc5828f5f16323aac2f6918b8602455a8accdcf1ecf16548244f0f8ffe022c0a185d10bae13bc70e9151072a468c26d4ef995ca2b4c5768aef18ea240c6644d298e421fca09bc1371a5219049274d299a522ab409b86410e4e3bda694cef91a5204dc320871b1def21d429d87f321ae43b2694c1370c86189c6948ae9162614fc7818ee49a533be43448f0f026e190c313853f1dee21d45708d290612465c4ae8729121e4cb2787d2f5026e190c8ac4ef995721a2455781370c862afc1f68ab10a7e189c8698f6710613bde29f8ee498f321943fd8c792322375c84c8f0e98f31fec432884d232242623d5c21507c209aa27bc4f7163d09ae137826b059a090a27bcff509ed1da61aa86f48b23164436c44f7a3521a248d48ef909ee04dc8a28627251a0c2429f88b9139620b479e44f787762ac48a292f5026e2bb45698aef0c4e3f144e5891122c24d9477b8a9c877713dc02e8aeb161e2b343b487ab0d12190c1dd8643162e19143208fc90c4e14fc77589c905e6382c3b7918a8f57017427b87690c862b34575853f161e189c3448b1718f22b723b4cb1f00bb13dc02e87ab0ed21a2456547698c82493c3b486430c4e1a245898adb16224d548b4882d1392246c8d5c737273d21ae43a87270fe614ec64387bb0d7e004c15382610431003e00790a88f5713dc02e86430c82191431387ab2356493c435534b9396494618088b890d72b4418f92510fee17fc435881d10420ac41ef816d10d6409a7b3cf67139549465608acf190e1d3459a89b7174a4a523d5c05d0f5626d49284e779cee1faa99bc3650fe54cb69b28aaaa4a321ac3fb85ff10420c7c40e82b107be05b481347ab89ee017432286410c86189c3d5924f9ede1c9c76fc53b1cfa391602590ec8f5719642d48e450f5539de02187f29c8b14fc181831f1dbe265c4ae89b7139237849a6874d190f21d4393853b190d1eae1818ad314be27cc5778aed0736459c1f691691f8a13ac4e48bd312361eaa02ec05d0d1246a2476c87706be0bec73b8655034239123b4ce011e0501768d484f711da01743b4805d24ba0c7c77b80f480bb017492e4ff5a4ba3dbe1b086f49e2f1f6c2068f169b9f004400a8dce9e2f2174787c78710953bde024872d1da219540cf81951971373e009801c967b35d419381f71e2d23b647691450ed32b4418f81910ed123b627b8b3d11da189c18f914501ea373c76f88691c753b7e56f8f0f1631373e1818d2927ea3a7a59ec8ed15da45146e78b3c9c0321a438d934a9b9f21a418f9404967b0c7c99b8ede91db200c476924f15824d5c1808f6e91db0c0c401831f1b9e3fd49fd80f50e3623b41b18b3d10060c0c7fa93fb063e4d8c2ec92510e9a03d43138ad315de38e45ca8ef71c5614f409287c70f8a175475286bc9b9f373c38d8df09b9f0c0c40193fb137a26dc4828911117214fc42e831f15a62b9c50c8dcf1c76380227bc137161e1a2427b528385ea084c81544f7a5064cb409b8acd281621cc27b4ca1931e22da27bc4f71941502e1818b15074e2bac29f8997120221ec5b48cc715214a0e996940b250550360db8676a81717fc96ec86f20414a0e09b8b0f0d124a0a738c53b1ce142be45290af10fd4a0e09b8add026e4a0c58a43eb87d63522941c137159a2bac996831f25062c5c1f692dca50714fc1818997136e2f942ec9282a65b04dc58f4c438a6e310a5b1c3b116c5229e3bc88a6a34f0124996414b802e052a6a2c3011a89198e3d086629cbf1c748d343d387a6397a91ec7ff0a4d32de437923d1bea47ea4e3c873138e32dc5d9529d8f8e4a72930c82724c1003e01b800ea3a31bfc6c9414ba3a2052a331c0590cc50ba604b82e89f3f101c7cf5101862644028dec0692379397e0328e5ea7e71be440c5059862641629dac8572805)))) (q (q (ReplayFast.packedGroup 6 0x3e3462c820f0c4a05cc9604ee186321c3c3ee86eb0de21dbc0ef81e7072a0e641e48b7d1cd33cf441589c917a6329477d4cb9895210fc6b0831910be1f743878b6d0812064c0ce814307ce1ffc77f839503c2079c376876f19723b847838ef9105627245e98efb184a39a2770c70f1dc21e447924eff9c3a11d46a1c0671a853be656b8aa116062ad47c7882a8953217c38787ff0fba320c77c878119fe1bac2eb84a927ad3be66b0843f10be1f743878b6d0812050c1f387ff20323c3c87e85d70ba20bfc18d85d9010a11bc37591b30de21dbc77c91971dfe3c1e55f8b0d0d06468a77fc82b1dfe3c1a8cbc70f0fba32a435e82590f221fb28bbc625050a05d488449bb85020e5212fc25f13753c3e3ff885f20323c3a641c5570ab249ba5b6cd19185e2db43764a358e864e8c415443f9ac248f442f870f0fba00fc641843e89df1e0451a403f8d321a6c349899d1342007401f80411346264c2f6863122ee187a21fcd61247a217c38787ff0fba4b3c43b84ef063214a4009814307221fb41b0843f235913be6b0923d10be1c3c3ee926f0aae465c8a884ef094a3462967cd61247a217c38787ff0fba4b3c18c85290026050c82f83912842019c0ba8474a8430f946df835b266f03fc0e481a2a59f358491e885f0e1e1ffc3ee926f0aae465c897846f096a175c3c1813d0dda189416684fd09ea1ed2937c03f00821bc28cbc7ff0b9a17440a18d1908de0102897cd6122a2217c38787ff0fba1bc4375803f0f0631442ab82850286406470e8392a12f0c649394b3389522cca80cc31316ed32e665c925c9f5b0c0455b4ef99df22ac276fc4a5236539163ff86ed0476079c84b91c69a331bc462886ea99ff147c28d86ea98b3173c23a84ed19fd217e02e80910f471f6c42f8c1689a721d471d42638a3612ea09bc3190ffe134c1c7839705524b3a02ec0910fc6098c02e813684c7024413186f51ede1c9c29d83551dbe190489784330f452d1e43c8e7b1e623912435c7ff18b11e8e43c87210fd61f2c3e38e7b0ffe1e8c8f192f5071e04f4509806b27323b82131c09110ea1c9c29d87f310d6098c77b91970c823462435d26f0c8a064c33d426381221c9c43a87eb0f961f1c3f990c30a761ffc43590190c82191487693370e4e38ec1318b470f721eec16b8de909ee0e3a435c72710ea1ffc7d686410c8a21ac3b18c5725f604f4813816d072149be030926f08354cde99b8117204e17f42e390d8a83f1a243a2541d8d2a1a5c0434c5986363162a0dc5330c821ee417c843725f619e2a0cc27105bd50167218c56870b437c1c2805909e2173a711ce2310594f8e1f9931ca77f2c6c8a68c9316b232aa9a6c2fd053e0aa41c75335855e087a97ac7c90ffe43642e8529f854a13dc1ca527b80862afa937c2cf0f712d1e649907f1b9e48644cc8b4716350bae17593b2a36f441c35e84f100d545660d58426a20f1b0415786bca1bb0c04144505596222aa4116926ea07b27fc51b8a6b16852ede1af8877176d40c6121826c89df1ffc046808b0286021425a828509de4792778cb191de23d9e6aa8e9e9e2f2b1c81e8ad69de32b3c86e8ade984b17b46124e838d2e2932740d3bf072929465888abd15be29445544e6995a62a747c78ab09c731eec3d882d105f93586434934d216e182c61f4ca5901620243a78d6c984b309494f4bdb97f2172c41649df85a60b641c749b581e222761a48f29264103be0b980ee90c3175c88385d08d631ac468b45678c162d145ee8e6489ef0ac41f242899c9a202a048c28901220d543f184f706260efc19e87ff10ee40c474188610ace0e547b780ea8acf3a046444289812221dc3f184f70ffe32944308091136a3c0c1448ae915fe2ae45838b110e9e277a144c09110c21f8c27b856701da2b945738a9d15de456c37d82888acf227473e8566913b3c0c5ed8f6f11392f6e29f8ef10ee24d2c68649df86024152430c0910fc613dc3ff8bdb1d060efc1aa820f042e1c6c4ef887710c21f1c8189101280a05143b08cbb0d7a1ec424580890f192f6e04887e309ee1ffc43b8bdb194b1f6c7348f171c712f6e0488bdb194a2ba45728ab115de456c1808bfb0c62272c5ca89111aa228a460a4ca58e3614fc2ca8aff156a46dc1808edd121e450407b808115152f6e048871b194a23b40408bda99cf0d8463b40918fc613dc6738d6101222b9c734938d15dd02463f184f701221f6c1c4885d1c7346447b38a558ffe4f8a048cd6119ce024497a8a551c722b6c5839335162538e62ca931294ab2c647fd8a549ac3339c04892f51e061f8c27b83131a5a456457489f314be2b945698ae715de38e457686311a1a1d3c6bc89cb139217bc2f88dc717a6262c40489e527ee0e64454927b126e07c46b086ac9a5b1f6c42e8d2ca2b3339c04892f522b22b6c5838b1316224cd699a9275282f1d3c8bf515981224bd429f8ce71e061f8c27b859513f628cc5338ad715fa2c1458183f30ee21d3c4158ee713920c341858bd31316201c404912113ca1d0c2ec85f3073222a426390f9239e221c22c9158a82b0c344434a5596222b7c5858b1914aa2aa2a09c0d701fa030a8acc087011202148ac47978c9a1e5aa08c0c327fa0402673cce724b9502e032821716f9501686f87ff00d604f48804f8d8ec2381a673c7e309ee024467387610e36) (q (ReplayFast.packedGroup 6 0x219420687b300b2113c2298ec1022615f218ec551275e170c11d8f03228a016c8e085d927ae192c2ad87fb286e0c745038a3f15762b345848b15266e2b746658303262e15242a589bd12220c0c68a8b3c863b08ec1768787063a29128d3d1cd0fca1b844d3431d8bb20c727fbd1a706ce047218ec1910afa0314a188ff70092130424c8ead22224e8c00d8223063a09a43ec89b3108a0b7aa18cb0b256e4fda11dd431047550de9d791c105da170c2e385d90f0e4f5c8a285510ff6104413f8ce328720e4c16f87d505fe50dc23c8399044612642be80c527ee4e8ca27cabb162a4cdc51e53f7956e0a2458553a397464f4a7fbd3f7239a3212217d1cd0fca26b447589a718423c0c9988ff7085e4e8aa26cabb162a4cdc95e830114794cc67d693309fef3fdc529423b9b1644dc11d8086a897012487650c1a1821f92277c4ef156d46ee02c91baa8932c2c61d8b10a88f0da413342098e4a0822a22c70b0d26441aa21c51b08de2182a20c35d1901433e10790cea77710449dd4bb197621f92a1fc7fb0826050c82f53eda28a29122e4c5c9028612d49f6543da1be4aaaa1dc31319c550e62e391c10ff6479c8d153a1a28a4e828a8d15127d950dea188d8aa86b152c4ae54338d062c2a277c83309dd50c634c869b010d1106220844721dd4d269a48380a85f1f041be53aba28a31e43e588650f321fec205884f0f0a4eaa7d7c7a91a2a3ebc553542b85ee08441374d718c06470430385d90aa21074405940b042e1a5c34a83991ae24bba052c14504be02942eb85130f6a0a7c1549108a7ef30845e98191135250ac9fb542d8d2e083435f542b8e9e4cc2955c31900260a0c955838ea8530d5c8dc542796162af46958aa8a84b050443051778fbe02348bb542385ea113412c82b2a8431a6434d80848d6f1adc05f540f90ca3912370cc2117a610743708b0aa7ef37845608ac91532474455653d790ae4ee29d9cde715ad4c9e9938ac6a7472af48498d1096671a645998014a34710448d18086a6ef1a4c2468e8326ee1f6292bc7df24ad4dde18d926ea4af33fc34d92569b1b06d46c6533796121d3c58a533196164adc99852f1847248b2967c59d150948f625284baa29f143c26d886100ce453a8e3c2390c3d46ce4088ab4a35b06b421351a38636338a8cbc31325820f1c1508394a2ef1fec429819910c2175c2378e8e9e231f6c42e8f1096d71dfc5b5515fa16243ba8a8c64b0c9a0052726c3b121b920461d888110602393289ececd15f944be0088015007542c60e3816b02de15ea6b5cd6b14793dae2a88f6aa14b03642be4b3d87421acc51e9013137a054459e4fd18aa23394072835b1fa20d6c59380bf0fe13dae7b5857aa13b2b1c8528a8aa0f316745414eff832226f44e1890511323bfc236501986b2354a792c349181e4872724cb4b181e3922787d37715953bfe1d883249ddb1fec3258c309c8b10348994d91862e2dda3cbccff08de3462293c85f0fba1ffc01f8e45011a1934209814314aa41e485888550a4e1e5c18c83911dfe0f2465c93368f2f050c209864d011602343ff87971dc2155c18985d11dfe45446c84e45807e217c3ee870f10ba0e248c8877f238d358692e8cb986b635da4d5c4a51d1d1896208915e807f1ffc42f803f0c4a1a6434d89ab0286068478349ab90be189434d803f0fba320c4d58bb70caa194c11e91ca9357320c6b0885f0c4a1a6c3ea803f0c4e1ffc4d581450ca623b24d5c6930d361a644d0899d003a264c4d589a30bda505a641c8e310bd29369d1874a91db106c7704625807e189c3ff885f0fba18943878d6110ee3be465c86450286068447687d719061fb421083971c8a0d841cc91e304e21dbc97888371f1a35f45b88d6c91db217c3ff86251972022c01f86450286068438788ed1dda1f745268f078116021418d8ee09ddb1c3c3ee801b2139387629480129973189442f870f10ee1f7401f8ef90caa3be470e8013197138763c182f3195a391c33593b29afb35f44144625807e189c3ff885f0fba1c3c6b08ef90c4a0c6429480130c8a050c0d08421072e39141cc81e10ede3cf441489c917a63bec6528809184b1d34701486b87e62b7a312c85f0ffe1f743878c832032358401f8625011619140a18eed24de21ac237846322a2387414290a090d71ffc42f803f0c4a022c0a181a11ac21f743878c8320323bb43228ef90c4e1bac378912f0ede088c11e85d5098e3a948cb8f071052272c4e4891117a6262c43593f7194a309495b8ad716e62ad2435cabd013e2b7a312c7dd0e1e3be45b6862524de004421f886a8c4b1f743878ef9002a19543c18c5910ea18943dc4ef98a4214943754eed833e06847764ee1a81e0e5a65cc645227a00449374c5985a20b3437646258cd21faa21fc2d305ae1bb201fc85f0fba10fc01f44ef972e2a3226acabf172e2a52254cf3110f2130c73d804a88eb1c5442f443f8e1e2e321c2c879185900fe3ff885f0e1e35841c287d30d3600fc0a2911d04be175c8a8808f09aa45da12fc7ff028a097c88e438590be1c3c3ee84a90a520e1404684ee870b217c3ee870f095214a46b0843f07ce1ffc5b68409028632e47708bc50c4a11d486f83c7070a14dc17e8c591cd31b9c3da4c5987321f74376876f1cd111d618c80170ffe0e540f0937100ce4bdc23a46258ffe) (ReplayFast.packedGroup 6 0x82c0a281c706da00ec01e811a84774e8405240b9a28a154498280a58176451414193d70aa21fec05c8493090a123c052879910ca04440f685cd0bae181c8e082f919324c44239813721fa021422a9211109a114c3e387cb23fe0ab4938835d148907b643293251ba614c464c87b105f21db2088c8650f3215443fd93ab0816213c99f87850bae050c94240a58172124c05d93d7228a15443fd80a51f5604443bf93250f0e1e142e685d70a1e11cc2ec888127da051e024811a82234fb405c81110c0e1fec0528fab090a02ec8a28551028e214c87e85511b1e453c0f641478172181c2ec87fb014a3eac24284930176451414193d70aa21f7c4408049028e023429881ed21ee130a0a3c55110c2453c0f6818f0235044605c87fb1fca029605c80bb228a15443fd80a5264a1e1c3c285cd0bae097c0a1827c814b02e4247914501760a0c0888607238215dc131823b27ae15443fd924902060c6c94f80a4822302ec1b780b9092611ec8a293d7050615443fd85cd0ba244746e9851b24ae050c09e8531249229140f684c3018a012493c944d239a1f944d38c1f18423a8c99840b98176451414193d70aa21fec05c814702222194217877f0f0a4ebc2ec86072382180c17c8d25081e21343e391070aa229147818191036a15f422a8453018a0d741cc93f7289e0c743a792e8885f21942a887fb27ce4fac30391c10c060be464c8d24826f50946924111a7da4ebc30191c10c0e051c05d9145050615443fd811118ae50b488390a50d2a4bba088d3af0bb2051c8a2828327ae04443bf8785026d04469d786030c0e17640a380b90176451414193d70aa204440469177026f220481d8049026d09fea2185d6826f4ebc8e0914527ae17640a3888105ee064405c82830aa212ac00d857d04860314134813703e24ba420e89bd120a0ca452041118aa21fec6928111214a454a0a3c0b90176451414187fb085e051c432840b04fe213c42687850f964ebc8e083c1287e4aac00a912f00821302217d145050615443fd84af275e3c6c3628c452382180c1508213055a08343ea8695014a0e3c1f38994828f45140a38a4484ff15443fd842e828f02e405d9145050615443fd81470c0610bc13f81430826098c2eb90d9109a510c3cd84ba885f097c0a281110bad09fe05d87fb228a0a0c05c81470c0e17649eb855104fa14c426284bb020649a402484a703da031409b92e9239a333213ec0151f92172443042638ff6050c20990d910a5051e2a885cd0ba244740a192050222004c26d8041225e14dc74941118a62098a05cd145017615443fd808f01161e649d786070222051c00c80b910c241c411dca4503db071c7fb414782224ebc30186070116023c05d9145050615443fd915309b611dc8db914505061e1c04793af0c06022c05d87fb0aa204448a984db0c0e051ca2181ed0bb21e649eb8881207629120f6c7df1d1d04469d791c105da176405d87990f0e451414193d70aa21fec2d48625082209fc42982df0f8e1f2c111910727760e64522857d018a04dc217804924d20444260413795762c5499b881115b9044624c93a28177451414187fb0c96193409b80110f0e170c75280bb062e037c0f691c102220bb48dd88650f6504468a28111148907b687c8f6a822304dc05d80df062e45149eb85c30926192c32680110f0e0a0c2a887fb19ca42c42ec91c10b8e07b48a382ed2376030c3da87b301e212b441a8d7f1a7a08ec111926902222b3458a8ccb061244fa088d2e9083a26f44498e908177170c325864d026e00443c39145050615443fd827d0c0e47042e3857705da02ec432840d0f66212c02c87cb08a6113c06181111d8102ee8a28a4504fa181c82e93d7026e005c325864d002200648d191c105da170c2bb85d909261e1c8a282830aa21fec370869d1fee03c405d87d9106a21143d982a505be088c7548abb159a2c5456e83e91b813aa60c890c124d21be49e946e19d521b845538abb159a2c249bc8b148dc31b849344ea985da08e46eb861f055e12b43da46e18dc2269c748d0391d95375e11c8d43809209a2141c71100b509f6325864d026e00442e187fb04fa0a0a59ec90f2281220637091a7121e2b3456e87a9154d170e09b91450aa24294522427d80324f5c3fd814521f20c6c208839109b614dc27893151a8504de326864b228a4bb413e848f090a04dc326864b228a1fec3c38087062a50f47d585c30c0e4704176820b23764b3405f87b520ba3a4425b93228b871fec325864d091e1214043943d05073a947b5427da74204da11dc77f245108d662b8b5083db1044a1d41378c9a192c8a292ed04761214249914527ae1fec3c38087026e176430391c10b8e15dc176827d050608d4a078865081a07b402d8f030f661d3418e8abb159a2c2458a8aa7260e2c3a18ed1cd0fca2204a134235a0ba08d452242838822479a09bc78704763a94247849327ae45143fd8137281e2194179840d00b6212c3d987cb0eda4e647b54137a28a291411d87fb247612140439145026e3eac7548163046b3a4408e811b00920d9a09bc7870c9a192c9eb91450ff61044955813d050613dc1f2905d026e02fc17682350f6a0d9c25b90ee847719343259145047645446eb423b8aa208ec38e941d234908ee3c391450aa24ebc30391c10b860bb411d805b063a))) (q (q (ReplayFast.packedGroup 6 0x34d44e54ccd8ffe330264bcf8519b92c7659b9321105522760c8889c942b2ad46d98ad693770c644dd49f9a65201aa4cdc555214924de10b806a91771d7c5a847a589262c942c087d3018a1b040f8832c8d3b24146638aee8cab21dc60b4007926e001c02245db93f22be458185db15d919463fc881f103a0f346fa452b860a112e348895c888f0ec450a4441891e1602135cad120262b82132ccff09b5095e2528487097d0466024835d1c660bec91f902b16ba06d408c82af05420ab45b294228233012407e82fb06ba48fc815823704ae06d4035821f04ca499c2528487097e09ac6668457033a05c408c426b8f4a3662132c35d01aa370212bc06700d214dc10f849118ae39a425f413786ba012434e826c81fb03f41ae8049023e325c12b80e5088209941358265088203f4a2081b500920d7408f80e50e3204dc7198015208109ae71b90ed098213cca15806a84cb03f4024835d023e039464b8e3701fa5104024835d023e035c12b8441036a099402084a521da09ac108853700d51106220825700921c6425384c30a5601ac10882f52055110604780fd288206d41ae8049088e1cb471d84410896473c818444781fa01241ae811f01ca325c58f4265840e099400942ef8ca200f432a425786ba03840ddc1bb1cd503f639580fd06ba012412b808d036a4c3c8a382ef0036412a177c35d04ae06d473580fd0092067413583391175095e07e835d0092266c7358257163a07040dd8bc505de40dc28a8103098a005c135821126b90bbe58e80fd06ba0124177902b04da081c22340fd86ba012438c8e3301fa40dc2538b1d1337035c08140fd8e320d74024917901fa06740da80851cd6129407084c3098213cc843899b00d538ce11c82ef04d93896253852b097d2c761ae80491cd6130c26081bb09e61ba6843922f00d5111e121808f0116389212bc35d27d2012412b826d088639aa12bc35d1cd60d743e58b1d067e081c12b81b527d2111c0248e3304721ba45ae852b098538ce12182db1c8d38962558dcf8032040a6e0c0fd036a38ca379cc1f220607dc3798bd30d06332c67b8d3906420ee44ae8da991523d6c7eb4d998d2636626d0c5190a4a19ea4cec0e709263ddc6ea820f1339356662c87b4933b154c2aa899c9a8b1c848da486d988a124c3e98dd485970bf416582cf071d11961ea886d103d010e0218e7310bd010e1af8043007e41a45708359157e2bbc1b18a9515a20e6c6a2404386b22afc0218aef06c62a54066835f15c22bec2328b0513b62c641d885e521b911962328a949a7b135454a8911125a39fa692ce9f12064d8a63cc3b107e6332414b89c3120a244444c83251ab242a223ac3f322260a1e488829682ff0fcc6d4417d82fe05f41a441378d261c341ab91b90f96346201ec03d026e2d5c143403d850e00f423a4c6585560ac422946438a5e38921ddc70d20ad0a1e09b864307763494776828694ab09c4a0f47fb82f6053c79643bb9b4234f47e48d2514aa2b34184803d15d604dc29f87fb25222c3c1dd86891dba2aec4be8dc115ba31e484c81b927ce1f1c632876f154e336437d8b090a763e34a05931900d537066d08d3d1f92349452a8acd061200f4575853f0ff62c3c76e890f026e190c68a8dc11521368609b86431a4a373c77692911b421e14a0d884e9b43368409b86431a4a500c6e74e918c024bec747c21316f9373e6928d3d007a04dc32185971b9e4b6c6e0c1b7177d1fee69287fb026e190c3ef877f1091368669e8d251b4229546e081370c860a1e3fd805b0a6646443c287b10f721f2415592fb0cf217342e88163050d38263aa87571151368652a803d1dda36826e0c03d1b41295609b86430ff6104c0a18a5525ea1f242fe85d09b43165c6e74d71841e1afa5c2c95d170a0d1a69ec1370c8634943fd878b25221e1c42782cf1c111e2e3ef878b109134964318136999b06d49f746b98d7226f2631c9051ae929b69fe925c943b4bdc9b8499582862182440c7630f69214e34987070dd5211611b8b7e906b3c5c57f481183ce08f2370c22d04a51a76815864d83be090a325c69b143918963bf87df23c1172636e8347093a3de22e3c27b0e91170e57490eb15cd146e56383e915ad143e02487aa895f29b4563447396fa084c035439d873a22121f1c44f08aa478c84382b102da0f8a09bc03d026e217c217c85d18590a0e2f6936284fb2b0c8b08aec84c70e6c485423ba13a2c0a0f6d3b3158d04de01e8b1e82230b84a0c40bb8e32471a01ed2a30079029680592b912e100f69eb91450aa21fec14180bb014a00f43cc88650476124c242848f0222421c0f685cd0bae181c8e082f9193204dc23992c908a502e66ee8452807b451452280bb014a02e430391c10c0608ec2428577007a45149eb8493050615443fd82630efe4c943c387850bae143c2398c63228e26a46b889bd1222224c13e831da39a1f9213ecacd1f5e2b72131c0bb014a02e430391c10c0608ec2428577007a451414187fb04c614c46c788530f9646ec97387b484c702ec05280b90c0e4704301823b090a15dc01e9145050615443fd886104c6022c87e91770282063c0428853228e0c54105929d23fe0d02131c551090a453c43085770c06470430381c71b42349408d91bb05da12dc3da403da28a1fec18990df2582465ca1f833d0422) (ReplayFast.packedGroup 6 0x25bc7e48f0b13320d6c1b1898710ea30b49df4fc99e1626644b7801d130e00540098011007640dc6bb8121023e03940b581c709a64efa785c011002600544b78041007616747854f4187e60c042234c779a8a31da00ec96f002600540088041007600742ca8f0b994e412274ac56d0651329e393890897e7038c0de811a96f3443430782b11421267e307857a92df3f2400980150022494c7e48f41133e3f2400a80130022016c6538013002a0044020803b12de2d7629d84bc92df25bc2cf899892df11ec7858cab002a004c008803b206e2de45ae87cf0aea046c38e872b091e07040de90c913264534649806b1fee00540098011134e269460f8b3b1fba07f458d919726ca25ba5bcc47b130e004c00a8011007640dc2ec860f0aee1cac83f811b229a070464985470e3a264c3f2935f0d02269c1cc83b1183e257458d8fdd05fe2de25aec47b002a004c0088ce516361c743958993229a07f47ee8b4d135a3fda4cfcfc90026005400880410076130c29d8ca6930f004c00a8011008200ec37b899f1956261c5f98fc8930f004c00a8011008200ec37b8b5d2082267c65589930df6261c73e84c30a764124326859d13312d7600980150022010437b803b098614ec82484c109264b924cfc6f700260054008804100762d7430f8f41133e1f7474a87ea9fef1f9437b8013002a0044020803b17e71be45f984c10986124c29d801d0b4241227a0c013002a0044020803b194e14ec38884c29de33cc443c93c11fe129463af8d20933715247ff44f389e62c0a3d7c9cb172113ce9bd8b190c621964279899b0e5a1936024807f1c760d8c3e4915f011a022c87687af1fd61934137499b95be2c647a08a5089e703941ad84f30afa1f246df44f389e632e4588835b01ca121424789a3062a414c19f90df040e3bc2279c35b01ca0c5c8cf899b20a60cfc27c817526a10e4e27984f90cf10e361c987d1071938663068e189fcb2bbc2f68b18805f00bc7674faf809613127d4cb4b1222272c61a4f858f8a1f2c9b94f79a1da02347688f6b8ce619ec0b781c29def1f74390853b10ea3bdc694808f06aa435c90b8f5f8a46130a796c4cf0ee61d0a73dc8791cf53c5e2a9848d0afe3bb602c86c29aa70d446a94ecb94c600f453d4ec58d6e3c62310c4f90c413aae82880468437238c387821b1d5637c45824e0d95a20c247064eab843635dc1ad870f0b3a37c454a421b9aee0d6c0b3821b0c623b346bb821b06b6099438787dd17263aac6654ec180ca1882755c9b7174a30249674ea984ee0dea1cec39f0739392656b8a8b1a2a2b1a706cb77160a2b8458c8a951c922b426cfcec516310cbe3ee8bc484cb45147298d7706b6086c9bd821b1aee0d6c2ef826504d7167454442658bb2358410d8d7706b61c3c3ee8b9311c6394c0b385510af615e406f832f090a123c706869b24e609943ff8b771d9a09ac09285cf0c4e167454a8a8515060e846cf426b9d9a2ddc13592cf0cb6367c1d090789d2b1e6c2614e0d8aa2496474a808525c24b42703c7cd1f55364634c8d9084371c3c0b3821a84d72d041354d9f8e9e388a6c8c467211d35864718d609aff1a0c6c04c599ebe00f44ef4061872a0e3c0cc8060975f0f9c1c78b77a0d24a349904b4b9daa10d41a64b419d562c6213ecaf30e9e2be211dc3f315a9059e616887502ce083c70187610ebe1d3438783e106b61a4c5be83150fba2e4c42e8791013a088c97b925d01ce26742bd834125823dcc1cc8e9f139627244e8891117a622640f688090475059e0b387dd0e1e09f24efc53f1c1909f624384a51b3e09f24d0cadf0bca2b4a436d28d1da9059e38787dd02ce1faa429cc59195909f6349908d10a508ee5498adf1d422b3a0b3c70f0d261f7493781671afe21d43ee8a6c82cf21d443486930e1e1f7493783171de6502c5c987cf02ce022c4ef81331342504c0ce823d0dda1e44142886d135609f42ca823a93bf1a4c387940b13bd059e349870f2816059c4efcc571c0e01aa0b3c70f0d261f7493780db0f9e2174434831702ce0d6c08080c3027204ec400416781b61f3c18b87dd067a059ca0849ab87920e324d0c31702664b5210dc23b0fba26ac10d423b8fba1fac43a8e5316061fc41ad8a8b01ee37c4582835515ae0fcc5d78aa114ce28cc4fd876f0f2220ac4e589c913a224445e9889923a62d2c7a5830d04762bf410d8ea9199633dc22c81611f5108ee34986bd0926497210dc7dd0fd621d47298b030fe20d6c54580f71be22c141aa8ad707e62ebc5508a67146627ec57e821b0ede3aa441589cb13921d3c341891117a625dc51a91d31696279467b816109ce11741868b4084371f743f588751ca61fc41aa8ad7175e37c486b835b24ba2ddc3e9869b1342037c2be89df15422c0c58283f3151603dc57e847b1d5212b42478b770d36086c020874d0eda037c84a823a96ef2a2c07b8b0507e61f743768223069a24444e58c091ee63b5c7608d9116ee0c544d04ec195fa2c0c3ff874f04753aa63b7882b13961d3c3418e699b8e244474e86ad04920d3210dcafd16061f5434d86e300821ed43a780df25ce08ec10d92c093bf2bf4581904109861304247879b0e9e1bac30f823b0f9a1f5434d823d21be277a64bc3010736325a71bc9b9268e28f2719d05f21ce0e426e0c6410a5e19ca6d9cc0907e6)) (q (ReplayFast.packedGroup 6 0x26d63ed8ed70fba20c43b88adb15fe372457a44f99e06064445c87c31396245c92e8f6f229912de1fe8a5c88cb0d6419e443d93be32cc3ed8ed70fba1f2c0b9816f02d2016465784b70032006c3f9808924f63fd49278f0306ca046c081819d21b206445bb8cab132e272c48088310ee23c3a005c869103a207c0ba929f0fb61f7421e800b09f201ac5d983cf055a0aa40c88b770f761ecc73a876f08ca4ee430785771dae4aac3f9927b096e1e3441882690116272c1b281c7122226d408d446589f2017429d861c887b21a440e881f254601a469986130c2e13d421e84651c724ace1ac87f2887b21a4959843d0fe54ace0ba8e39233e0f7a951d29f10d2207440f8175073201ac3f48bb3079e0aa43dd853b254532ae0c8890519563c3a955c2cd0f194a8e43487b30ede06443ed8b770fba1f2413092a30c3a3b5c3f9857d24f6031441889cb120a2444955801d064e2a048898aaea55706447878b49064e2a5a951c7dd10d24ee4048529f90d21faa4a0c91116950986434871b0ebe250494f87c70f9a1fb440e881f02ea0aa421e806b09f213d46ed82611c714a7e3af871b10d21af47898d059a0a20724a0c75f0e3621a43dd894119762ffc789c7c50fd5250638d88691e250b3616d82cd0f651426284827b11ea250403e863b09c14a760e0887b08ad3e3638e8f8ca5230bcc2068454a51b1fd465b44458f6a11143d852858e9e2a8a8a9c4fd00b2454a8c6cdf507ae46321e9c1c110e20d4c1ea8bbd08ae0f4c17c8c3f1bea49c293cc1c10cf949ce31b8fc49e1b183c786520f8706483c2df527187aa49be43988249db73b6c318803d157d3f6e0708fdaa1a343442dc5267891601aa92bc1a105dd0c5e18a83170109494e4378df51c72209429c87e8942337d450840db81b6021290cc647243148fe3fa89c6a45f149417752298c6e20c2903c35b240d48663248010a41f24cc48f431b863602128fbc713176e2b84946832f157e47241cd91f7240b0d8c6bb51f7960a34f457051eba56615e28f3c521033e00428e4c8751ced405680a8806a38f2c345898c73155540c6395903098e70c045bd8c73169146f6189839499eb0c2467a44d5937a26dc4888ba5106213528dcd34b181146de424884b1b56469e0d08010a347038c0ba857a8e5b1cb48d18abf10d239da8d1c72d06b221a43f9519f8a4e186c8c8c869249d06661ca838f0332106a8bbc413082200428b0c62d1af5457e303885ea2a70e449cc816900d5037606e8084a2a315e42bd848f1fe2478c1c84cf1878a33c28a7c5fb1999453674f913f96262b84555936515a144be3498ca90d7e13ec86d511d8bbe405471650f99d362b1a7a6c87b27e11a2e3458f4ca1ef103c2068010841315542a980850fa6124c1044927840a249c99750eb894a121425d50e7962a2c5c56e936b1599432638590c8a1bb46c490750c9a55e3eec91250c18d7e1af410b849500d542c607390a58c2215ea7ddc5550aa602141078fba9a333be468c4def8fae37ba84ed08113fd42660cf90eea12b10241c7508d881200421f1c5590aae0212133c3e313f213ec27e909506a2423411b82070e260bec133509581be15542bf508d87c627e427d84f1010a1a642a98d8a93f30d44764908713f10f8e3ea87cb062a0c5c38c926f090a1c643e58317062a1f5493787d7211a425438c82fb0f960c5c18a87d524de1f5c1a89087094a362c37587970f220f8a84ac7d117ad42362788d8a87c7115c0c983e2a0ff269c4d28bd3174a201c8e450718b2e167c577934f152926ce4d98268a0d3478c2048452a0bb1e0c3c08010a0a318dc57c4fed9fda4e74597504b894e3ad2824cac920722a62820c599151940de29d8dde9c8b219c72250319a86511a815c7cf0af215ec2478fff81ce01aa163c049058d3fde3af8c669fa703944cf4fc98a82455a785d1c119c93b8e0fb800513fa0c940ae8ee29c632b8401e8ad48f570d5c0248725042a50a41f087ab19521f2c18b848724dd347e8f7880699db00d401b9140859320a4164882c97e30d745f8450586aa1412336c72118ee124c6a28bdf21ae13143368b250b021f4c6764d0589f22ffa655c91111721a04a004c939b1e212c292884c97fb37dc2b991ea97373f845824a1d8a8e16ea043c869010d1dae2bc857b09f61bba043c3cb0ff220843b58087007a181401f476b87961fe440f882109fa1dac1898017011201ac82c80b32379022603281731a09021e1e587f9103e208427e876b0626347c1528df700d628740b981e11a0902160448087010a004258dc39513db3a044d1c1e11c611dae18983cb0ff2207c4108bdd0ed605a497b820f2201266637f8e2893271d5c1db8808930f17cc36dc755100d1b5e194832502ba0a744f6450d98aa1dec28686da8313269459d822d135a260437e86d70f7e0d2c1a381890d161b6c34688eb01ee03e45c1887f1fa62e6a4b7c5bf09ca201a493c29f04d111d63fa8bd6858f14ec39584c280830bec3958e0a80770c046ae4031860647da00ec72700fe1f743264015860211d2009c0c51eed00464b780130022451490c40139e1626647b7896e80230044009801512de00747858999008200ec6498fc906b60d8c58d914d130e41243188727098211ec249899317fa07ac4b7801500260044493803113460b1c7298caa930f) (ReplayFast.packedGroup 6 0x3eda06fc5530291021606f8084827304e404241338266021209fc13f0109035606a808481b3036404240d781ae02120a2c145010902d605a8084816f02dc04241498aaa0212059c0b30109028e0518084803300640a440ff803203fa00bc0170291040e00b81029ce7268456a4e5b84122c9263ec0e30c2231f2435c86b163102f605e80fe97a30fa45e84e37841e07ba719d24715d137767f28b04827704ec042431b8ffe00f4740930886330c6418d4d87890e48f22b1c7bd100e158c3534d3d8bbe4582286c3010d021bec7a9418b8df608b4473890f12fa2724127818b1ac614341744287850e41ca658c681057236044e5830b061a24446a8834d22da30e2530c30114c131362c58e22976f162c4164b6d87e63272530c1fd0ba526ce18081fd14c1265618081fd1f31250638a8f30913b102c228479b8fba447a3b9c3b10602361a377cc4d0649174e14b83b11c4d17160d08b6c8ab315448e085790af648ec24786ee89e7039483e414182821dc4363885f065e00f47f041418d8e217c73e801d0d8e217c73e803d21a642fc00584f3048a16a426a87750ee61d3c7658a47028203a454a8ae107e2270c0d78301076201f444c8d8511fe10b40ff82e689ef13e457f403f8e5221d43f9803f0e520d8c1ac84f689f31dc458244f7a0223c642fd88751fe24b2c3f544d58e5202c401f800b1ff61dc45018a6f1476135457f901110ea39f406287f315b60d647a08f8289ab02c43b88e7d15b602c43b8803f083e1964394864d08db1674547432f86b215447e880e519ca1f2c94c9289067d0b7e6e985130092174a12fc48f21bd07a682e861e83932abc1f98abe82832b8455f8b19160a0ec469e40b1807e072405887830f020b7a074cae1157e2d0459a40c38aa215642eb925901d102c60e487170fba1fac739879b0162097437384c281631c5c01f81c90fba1fac005803d1ce60d7c12f879b21d615443ce905d0f0248149be876f065e1bc426a84ef03d21f4427b808501620504258846d04d217642bb81f126c6030c4de8eff01e2244444e8ae089ef154400b80e9264a123c2588927238232c403541e98aa21f642ac808501d212c40f444ef8ffe265226ac717007e07243ee87eb001600f4739835f0f3643ac3ce905d240a4df43b7832f0aa2189c0d0819b08da17642e284d5212e3c1a26acb7709aa4d8a236c03d0aa215e42bd923b096203143ff8269032207c4236926115c22afc5a08d8488db06444e589d1120a2264194846c84bf1c5c3ee8b8c839300fc739835f065e1c5c3ee92050aa2097c277801105be1bb43758223046e096c2528085028207242fd864523d50726042803d00164df405884ad0f6a1d346f484f71cb644245bb81c9264e37847d48ad083932ddc4a089bc816302140a08551007a15e42be8dd5016202d40e487d90ffe171420b81a289df129c30f825d099314c426142df8f9a0cbc902801109f2132212fc03f0e2e39cc1af832f240a1544005803d011e08e405d91a10f9a1f5478984f926fa194c178825f082e13bc16f84b1136513e62a890111e3217ec7f88ff289df15e42be85d9018a3fc47199363032226f44e18911113213bc236874f1c6d1326789869b0faa1f34005803d0fba39cc1af920526fa0cbc2a881410ab2189c0d084f91dc23eac2bc85d91a4a47dc568403f90be481442f87dd176e002c6ee885f007a00fc4718f8b09924fec4de86830e9e3fe485a8fe7158542d629f88b90b464e0a7fcca8715062a2c9f28a80808700f402145598ab2006404694249bbb0cbc42f445788ae113c0c98ddc9e271a6434d8084986305c4156833907bd1e2e85a8c310f16104c0084f0f872a3a041424e8d85b20902729c30118f10a0e56f8ad305062b5a5ecc7df17b1369626791de80171c9c0054d338606235252ec613176526d61f48cf490d3151c57d472da2722bba018cae715862a745748ab100622b4a005c00b10d23c4a130c08d01161e32005c86900161faa044cad507da2b1202ecc351541002e396800b187e21a4044882102da37441ec91fb216e09843e4857b03221f7478187db16ee01744ef88b90f86272c48b89b5227d1cb60058c3f10d20224410816d1ba20f648fd90b704c2064494f87db0fba2ddc7818a5d00ba277c45c89cb0e5a26d681389b494bb1f242bd47ed8186021227ccff9284110c64f4921903ad0226005876704c221a46598df701121e5427c87db1096369452e87ed08620b3c17782fd233e324a27cc00b0ece37dc1308cb323220984005876719662d146fb80890f4e30fc0b9816900b21d944348e5309f23a3486b835505fa023c87644f99dae277c3f584f90f96436416584310fe532ae3418ab6811321a404487ea94bb212c0d08da4887b103c2294089801630fc0b987671bee098402c87650f9610f452e8089240e119400d804b092e33ea52ec869087a1ee400587671bee2d144ef826119661f6c76b87dd0f9630fc0b480590eca1d348c88a5d09f2023c2918395050a006c24b84ba887b002c3b38df7168a098461f876510d210f400587671bee2d141308cb30fba1f2c61f816900b21d344348531249e297404492070036012c25584c094bb277c3ed8ed70fba1f2c27c8391072a3a041f382710022102452e91c7157d29763ee8f030fb626d44e589c91172262c18090d30e89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187a8f7ccaf0ce547ae29387ff0aa221828efc8652715471e3d98e750f1902068a28080a2ab1d3c583408181020c7c32c80f48103200c8aa8081168145561d38303100600f413e8ba1136e24c44de85df0a8e18a48f788b8810319644019155238e177c13e83fd1d36272c4888b970e9e02028e3c729074e1d346be91670ede4c7443b90e8a12337c407a4d0d870a127473e804b10ee1d34393853b194e2d1c29187b0893f1bdc84891cc893b1f8c24f84d306c645b424e8c6f8b2a44fa24fd28510064cdc583849f045a0d841ad85ad0b9245145a045c995b229ac4ff8a3727c60a1a24fc803266e127c5a0885d18dd127e40193371ede4a045839285100608b499b849d227e217c13e85e51e0629ac4ff8a3715b24f8c5c89131139627241da89111aa21724704449d900635dc6df87db1682127443a84d31ede1fcc37b92a0893b36fc6bb87db217e200c5a0916d1a1a272c4e889111aa2226424e8e7d003912765838a6b13fe28dc942822d0dea305456c93e3093e127485491d3069a0c3444180fb110e2cbc70482e302b135b607a82648103200c01e8b4114d627fc51b91390e9a17646b685510af215ec67280bf018a16b40408f4115b1467e3a683bd037221ec29d87bb0cfa0be48d843bd90f641741de919ea343103c908519fa0ba004417987b288970c2c2255191a0ba1ed28b6c74f15f945863ab874f207945563a79264a29b176489a513f8e9e2b9a89cc74f1519436617c806aa0f34864427506b8e2214c43d848b390ca1dfc20588b2a0931f7c3bf87071c06219404e82cd1ec940168028197002d40169ac8197003110f60dc843c9f53464c729d3152431393654c8ac904ca2b345678ac1209247444d38aad17a6039440388090bb20e642bd87d701be082c1a04d2585ee337a62ac76316a12d6e62a877b16b52e3638c805a93b71c3402d45a38c760fdc41644a9860243121aac1c110f62fc2132c26506aa1f744f58a5714461c3c0058acf1f522b042d1816713ae2ab46f884a915a22a0c9818e531531168e0058acf06aa168c10d8aac8b473ea41aa89db15062b24560800b159e09943b985a293b70d5447184a9958e276c2544b57841246924edcfa9158239345418d25155a0d544f58a571446401438b89db159e2e345ab801515a12e36726913e93b70d5480287171c9a2a0c3ee89db171940167268d251f520d541b28d769ff336942dc4fa99b860d52726c355240a2a646928aad04ca06448028ac100162b3c3b98e4d26c22b2406286ef1eef07c47bb4d2586aa32e41aa88e3227d069e1f881a708552e362ce8ac68b47481454c426586aa238c563800b159e177c562803d15a2168c561855106aa0994556870f0bb21f744f58a5714461fac2bd8877018a3d045604b6386be35da594c1df0431168e2ad85a30cb2002c9ab45a386aa168c65c906a8b470d5438a8ac706aa168c1c28ac08b470d543ee89db159e1794562803d15a2107c55683550fba27ac52b8a2316ee06447a08287052e174c5b18565044622e40f88a830cfe1bb43b7882b1f1e2a641b18b288953168c561435586aa12a442f8ac51586002c7fc8acf0bca2e348a28f6f15a22b048bf8d250e9a4ff46348ef725352e3654184a921b1275e38d8b8c895345142548a9913ae2ab483c887710ea2b1c5bb8ad106aa2b2c1168c7706b63ea283cce1f06a9275e0058acf06aa2b2c2548a99045a275c43b8e1f9a8a2f7a4ebcad113d6295c5118ac116ee0a1a009c6ef1c9a07c400944a989520d64556836306be2a0c56089eb14ae288c0058acf002a451456844a998ee0d5221ac69501090d568a2800b159e2b444f58a5714460d545638875086a1ca473e84d30fe62b045418359002a2ab221ac355158e21d40058acf15962b445648a99045a1c9c21a84a90fe62b045bb89cb1f1e2444556835b169512a61aa8ac710ea44e45688ac9159610d45bb8e9f0572387a21ac7270a7608b437d89eb14ae3dbc2548505086a1264556819113ae45021aacac915962b4489c863120f22a6437d822d06aa354461c859d0b1a2a0c7b7914c86ab44e45689079153218c40058acf15962b2451189bd139631d474f86550dea1f241aa8aad032245542869045031541e639386590c9a41e28a6cacb045a2b445bb928b1d3d44fe83c8ac6a2734c2c5658ac91586217c562914515a218dc7b78ac10a821a048dc8aad06b616543938ac7223f21d43f951098fb601fa86cc59915853d0e0058f42a16b2f745ff4f43807a2b142a38acd10b21fd465b853b155a42d490c87871e862b2434190b7153226cc2cb8399221a2b0a85bc72b1bbd3d0e38e8f42a16b26ac9b445118a220af44585037862e0d027fcc7271be218dc5684ff385f614ec39580410f761d7c3b38c3f19663f9e7a681bf0a4a3af67bd845305ba00424c3cebd041e037a1a2d121130e22941a28fc11055387e56286271c3d2d0e7c393f31685306e1fb8c1a9fcb0fd44154fb7a43221327c5cd310e2640dc90c48e591ca08ca7a9c7cf0f9a121c6c54ea98f9e48921fcc309110e220c42883f91d51355e1848d569e5b15ec0a480d89e4b037c3ec464d9ede1932789c3011e490076269801c9b23006c6c84f0b8d123cb2783c13f1e0d3bfe1f192e09c6f0c5471b4b338aa23c2a4d5c60f25b9155e18989aa8aab155c59941498aa6) (q (ReplayFast.packedGroup 6 0x1bec1168d6319613a4e36086c50f9a1a5c34a8c570ec60f0c09c8f0e9d130a941c64e578bd622a2729c54722b9393e2a392509b531bec4ca4d0d8f0e48621ebc3d71421338616e930099bf151c8374cdb8bd21d544074c6fa0ce26f2636ca89019a2b8a5f8c5df0a8e44745f1c73b22ad2e4e60f8e28893b12646534081900601e41279337010244e43a7849c91f31ffc91d40819006093c99b887d10ea020243ec803049e4cdc08281eb00f21d34040878b8e4e14ec3dd87f3230a3de2127c59f22724984401807903d64c7443e831d136222644d38bd300ea2d043a6859b22da14ec431824f0b5a0ec466485d90ce619f490c81a50f0e23e4216424f900601d45a0859b22da218c29d874d049e176467286730f921f3c90c87872436212a127c0e5100601d45a0859b22da218c29d807903d621f418e89ad130223ac4d38bd3239a4a143c58f030e9a4d7c20e839906260d040f88cd9045a1dbc12788f985c21eda43ed2590e56200c03a8b410e9a14ec4318ddf1a4a1ec490c8785125e004489f880300ea2d04431853b0b4a19ec0db913889e70d5c27945c98bd64d7a2b8c3f71c9d01d603a89a5174a07ac98e8cd10f1501d6930878b0fca1be403c91cd0dee1f8c3a680750aa649a42cf853b22720124738847121da3ab424785710a4619d43da81bd21a901d603c878b0df24a0453586fd239a1bdc41387e303d6200c2e4887d1d121d5c41381eb263a1e2c03c8c6d0eaa1d349f18cd100ea2744442889911f22e4c8e382e1084610ac8f485ac972707ac98e874d056a0bc416682e71fd6108c1ab85ac8b931e2c37c8079239a1bdc2e4859f2271172632c855b00922e140f592b70b5a1d5c03c928114d628dc98e878b1e0631b43aa93e30b924f1c8988075045e36a25c2c0e506ae50ac905451987ee456224fd0ff101502fe05f8f1883d714642d68803030a4cdc0f5849f0f1601e47b791450caa44e45a087c91cfa4a1407b822d2282243c488850d139642fc4144519900606143b4933683d7200c0c2933718de07aa24fc803030a4cdc24f81eb83d645b228bc30103fa062c4ae853d0a19127e401849f0c622d0224fc803007a09f424f862922d9127e401818503d64cda0c2d2590e9a146429d8e530e9a01e443d853b093e200c4ec87e5134a2e9428b804b0a32189c3f18b4110521dbc95487b1203e0bcc02d827d030a44fc8d8867d263e06fc008806b0a423a4a4ecc87b05f6238228cc87b0f1601e4781874d0a324a148e687e5135a260429d89d919b6407a4ecc517227221ec49785a5227d24be8d8902091c314ec66f45198a761462423c5eb1cad1e2e03c91548a330bec43d8ce08a2f21ec5b4874d0a32145c90c45198e9a01e443d81c10a32189c2cb913f10062d047a4876f0a7619f480f91b08a331bdc8e6849f17e243a428c82dd108e1e320c2c5410bca1d545d28931105220b416490230b720614285924722c1145e29d931485c714cc8ef41eb8e9e3432083c30117c6331a03cc0792272200c039933711c602062ce916c80f3200c039933700f23dbc98e4079900601e43bf8b410ede01cc99b83f3105602042d683b11f1e041c942920522710206401807304364cda03cc80300e64cdc040887522da01e42ce913882b305143f64079900601cc99b808110ea45b403c8b4110ee4c7438787dd240a1fc4942835b03d616b2040c80300e630b499b4079900601cc99b870f0fba1d3401e885d04fa1ec403c916d0466099404085ad13b2056489c423390ba1f743fe878b0a2e46da0acc80300e64cdc38787dd010216b45c98bd1263901e6401807311c64cda039c803233e4c742cd916d00e62d043bf87df034e48f41f4919f263a166c8b6880300e62d043bf87df034e48f41d08309007a09f403c892d125624444498bd312361f9420e837d0dee16c45c240798e9a4c748b68863100600f413e8079034e48f4636875525b2443c44288d102b21bdc3f289a7134a2f4c59d841d100a342c21380f727bd069e43181818ffa36ac0bed21910910566431874d0f661ec417085331d9e48f43fe91b680f3410c1da85eb0fca202c37b89c30f6622648cc40738b3645b48cf931d10061d349f1807320861f9437b853b0b3e44e42cb913f00ea1dbc3da82e102b224b44948911174a302415c858b04fa33a487185ac80eb0ed4415913113a2056c4974073a33e4f8c94489cb13a2224c44c87e50dee01cc2cf80770b3645b429d8c6d233e4c7496c8755221e2214468874d227206c4215921d05c20b8c2d687b5250a0d5c73886e71fd501ce03a817920ba01e40398c6d233e4c749f188032512274444c92d90eaa443c44288d1114a23844e588930fca1bdc4e489591222166c8b686c70e9a14ec3da82e1034e10ac767842503021fec9ef817d247a0e64402834d05fe1f0418582230b7608cc8e5827d048a00443ff82ed059501d6636919f263a4f8c401928913a2226496c8755221e221447c88d1114a272c4e489591222166c8b6916100ea165c2cf863d227e44e40d8842b084e487417388050b5a474c87186d31ff209f2944d19f27c620ac3bc919f263a4f8c6018755183645828cfd2590e22467c930c597227d1e7e0dc887b0f3e14e483451a18c92468292cc59b22d9493e3ff81431671491e2f5935f02a61cc42de523d8e9e2b228fbd05d185e) (ReplayFast.packedGroup 6 0x237c0e78203048a015c4b38bd31992246c1f68c5f02aa2cd427583030306257432c85b10bed0cae5e9832b14e61a8c53d8ecb0f463cdc53346a39a22296c3518a5f012e02541d383ed085224a45d28d93018a325a6c9cc350572299c8088a629a231a8c52f832b14e6308443b8b891cfa293c0fe8e1f14d5305e38990e886570cac5e9824f0d650cae3f186a314be30845e983a706060dbc60b8a631d961544359880b0e9a1764688818313b63cbc062832b03e22f3470386c49a231a8c52f8c171802298a60bc5470606257433f86a314be2d562498b548d472f4c60b897a83a71a8c0e94c1797a6179476586b3123630841d3830307fa0c9c9cf85651fb12d16249857d0b021f4c2ec8c170d851156179887b03824a7422a80592435159e03480650c45010e01e80130e52010c01e80130ace02c42fd8b449a0312144aa857c968b00f40098b050e5219347f046b780260d6493d4567807a3cac5898d9f1a222c643fb85ff0c0a2d1430586b71a02364c2b3885f042e084c3ea8695162e2afc5558301167e4bf41f3814520bd367e01e805b1b3e004a688cf2b007a3444009915f10be315c8e082130926376a688c03d1a221a5c34a87d3162e377458285a10b4e2bbc54a849312e9377601e8f3a9a2300f47958ddd162e344455f940b25f6470495d4d11807a3cac6ee8d11162d377601e80131d1e217a688cd11063e00f470a8ddd15de3a3c97e87ff1dbd37766888e150ab61f8c6ee4d11807a3cac57083b11dfe2bbc42f8b170b422c14300803d1e562c4c7488b7d155607c437e8d109e5700f47958e8b007a3cac58b8f3b8bf64a92795c03d00261a4c39180431d1f47043038e8e9dff31548e04e15a5f621ec17c87631c293b7e8e08607220e1d8c1e08b7d091a50b4150814506320e526eec03d2795367e391805a9b271adc5ee86c48d6f00f42ff860515de1adc349809125851ade35b8567807a181457785ff160a159c00993ce96bf0f8c3ff8b5f1dfd2d3e3ff8143169d358e3e085ba9a53118c17785cc97df261c24990d50afe10d40738bdd17de20924cec30f132d25fe3ff85fb02861914660497581b215f249bc7f70c0a208a35cc2ad02e201aa34ecd630efa0fd44bf447f8eb225d423f42d9920643ea12fc53509221312074d25b15c9004e074872100262afc12f849318ee267486b8c57098a376c29b893684bf0b6479e401380261ae4570401380162c6407482d90762004c6ee8cc9137a1a7454a83011a51004e0058b190602004a074caab161a097c55f80e916261bec6cf8ae100162c645868b411b25367e12f8abf0d731c9c43b8e7681d3097c55f8dc315c2002c58c8aab161a07f435c80e884bf097c65c8d9e9c1b3b7c18b425f85b23cac12f87cb062621a40058e0c90d30d6c6df425f9e562aac58982d91b3e31c4434835b15c22c343408dbf0f9245741328f3d01ca3db412f857c98e30d6c42f8b3301ca31c47b64f2b9ede367e16c8b9a99f708340354be781ca2f9a643c22d03fa14347cd48c58a72231260bc74d101d0b6639382d8918b183482642d9822e141455f8727239101861c7806103320b643764497985a43b208bc72710ea14ec60b811700d213ec71c4117982e23146cf872710ea1fcc29d8cfb204e19cc08b81b7037a3b44653801108ce321c62b849699f7231439388751b3e14ec00587a311c6217c31181bd1e75305e79588750a761c9c3f98d9f19f6045c33d8521118a1e8c471885f0cae022c3c69216918b367c39388750fe614ec60b87c9118a15f408a8cfa918b21d439388e31b3e1fcc29d87a3118a329c08a811720223cee33d8f3b011e022c32b4f3ba42e3bde6d0878c918b23140478523242d367e29d88750e4e012c4718f789a531c846f88d9f09a621d44eb8ef724f634a26cfcf6f0e4237c45708b051b3e2afc9fe8d451e75367e3908df100163cf4009c0130bb23e4c6cf40138762004a91ec4810b7147a634192509c570d6471551df95c616645444bf186022fc28cfc7dd233e02728e7c4990b25467e912849301be077c65450578d26415a8ccc3610fe146163ea869b0d320214325516386c61fc28acc5411db9455609287eca27f1a248ae51398d321a6c042511d95aa177c56f50ff874e331a78fc7091e3d2d4e5a98e810ba2175428e801096a7050c5a950298b4622c47e09028a1c724446894f178b3e2a125f3ce31042e2f9c2be833d091a0c5a718c33f1e2e0d0a44bc6290c6238c2232c7ff0a4e1f7444b431b88ca0c6c4e54465807a2f6c570431b90be0c6c78c8ad7164e4b3a18dcdc715b600f4570885f08f60c6c2ec85770bf6181456b8adf0c62124c2428ad9062e2f6c4e48bd310160e64232834115362ebe0f88fdc86372b6c42f855119ca24442a8803d15c22a14242857b010a0c6c6898ac086371ffc1898551007a123c86f8baf027a0c6c1c84baf8626437c0359053239e0a045428a9b175e03dc9ca4db19e8a1b0435e81df0f2236c278bc7d51e2e0c5a86acdf707b6435221ac6970869435630c8df717ba085c86a83410faa0c5c24686c2a1ab37dc10b861917ba15dc3618d010869419e3ff83969ff348649cd80109aef4954489c3651aee244c8b18ab092272a5c55c822d00960d945408c77156e1bec6df87db039203dc2ce834d156a244c4c0849d18713c3e2cf8a809963))) (q (ReplayFast.packedGroup 6 0x1aca4f7c9ef168b002c53b49ef8d46294c38487f31b86296a3f9c3b100bf017ca04470980e201bc0368051009a1d348b086930e121afa351c6a314e61fcc3518941801629ca3f9c21b14ed1ade1a9833e8d471a8c3f180970d6e1bdc37f8a6b0d26432489786bf1f1a0d4c3a6875f2582296c53b802f14ad1ade35b8a7706820e641ea8a5b1832502235bc7e5134e2f4c1a0839919ee20246128a6a8d671f945ce8f948d47167c2cb8a5f01ca292a310cb191ff651222fbc31713f115961a9929c8a570d446304385870a17ac2f488ac870b202c40383b50eb222b21c0c7c918250cbe03591b11821004e197801310ea1ca43f586b70fe50cbe79e80130e522e6c902864c86570d8c0728f6d19ca0cbc141c57d234618820f9c7dd0d264ddc78f86c10e9a07c46c2400598ae1d8c9a74003874e0c0c5e98c2106be0e140f88003000a2aac5128327161a03140f98ed9168a2bba0f9c31f06be000c00280f50cb230841d38303064e0e1455581f30746291c012832b17a61acc40584eb111a259429585f7019227ba002c2450aca0a0c2b2824506be000c1c280250656246c5e983a706062c145d086b310160a6c275888d119a0e044a08005039e4d22327c9d900b2420a2b2cc2117a60e9c327880a87030e1448d939f039e2502001cc2117a60e9c405864f17a61acc1d3880b09d60e1414d80250656246c181888d1152233446e85650306091400186a3128200140e7837b070210040984941870a2f4c359829b074e202c275832b004a3f32001c0031f95159632c894085070c0c1958385004a2f4c1d3880b0d6613ac141895d0a7a0a6c32c8c21064e15947eb86a3180a28aa4a0c38517a61acc14d83a7101613ac012832b1236308418183fd18be0c9c32789410aca2e22351c38517a61acc14d83a7101613ac012832b0d46395a4f7c0230be615944f788a8971316c47eb494197a61acc48d830312ba0ff48d546a397a60e9c40585eb0d6613ac195891b06062504141895c8a570cac5e983a70d66202c2f586a31c110d7e01e832b18422f4c1d383030d66202c5cc8b89064e193c704835f0a56320c5178eb31455320e18186a315c6159406489ef9a122572295c0030a561a8c2b28ae286bf0d7c4f78b31180b2f4c1d3880b0bb230847ea46a389d60cac48d83a706061a8c4a0895c96ab4a4490c49ef93de2d545e983a70d66246c181895d0e6e47ca4f7cb5517a60e9c40586b309d600f4195830313de289c56a895d0d471a443ab86a296ab00f45aa854715a92d565e983a710161acc275835f0cb20cac48d8c2106062d5466b8b99064e193c14d85651fae22a4515894096ab156c1af865917a60e9c40586b309d60cac610830319ae2e64327829b0a8e3f5a598d0cb01bd29e651f8a07166125ee4258849081a48624b3c7c70f9a21323cdc71f21d10d7e1af803d18422f4c1d3880306061acc405874d0bb2176c7438967171207c43cd4967807a2f4c1d3880b06be3a1c40185db074e2f4c5d089fb1466202c2f586b309d60cac48d8c2106062e2414d88a91282257433f8b548d47246c7a787370d4525062d88f5b039e49f23cdce0315ea3b7429e8b248d473c141c0435f8d3e0d7a146c28d06bd0a0e14d921503a5010e021828317a60e9c3518afb1d662bba351c04317a6200c3d18d9280870a34141803d002602c4141804318420e9c181885f0aa23dd22e2cef90b890a361418c2117a60e9c40183030e3639dc359880b17120c9c3a685d903e2031435f87d30d2615ec42f88750bb50a0e141879b0d4630841d38303051a250456c8b89064e07c4062896692831e6c14188e30d460a3456d8c21074e0c0c340895d064e151c062901115a90a363cd828311c60cac48d8c21074e0c0c73e8f6f17120c9c0f880c520220a34512896715e63d3c51b89411c09259e38d89d70f8e1f248528b7c9283308419380a702a22e645e98cdb1f710a3661083a706060c9c5c48b990656246c5e98a7f14362a9454f8e0507fa031c345939f051a073c782887f0bd22364407875904051e6e3518c21074e1e6c56b894115fa37340fe8e7d15412506351879b15ae21dc70f82828f370a0c351832b12362f4c1d3880306063964359880b0e9a13ac2ec835f0d3e1c6c1c281f1004a0a6c35f8ddb115a1f3446f8183048a39f4101911d039e359491d4385874e29e21afcbd301021aca141cc2117a60e9c1af885f05060e144a08967180a21dc57e879b06c238024b3cbd30d3e0e141d38ca492830e141af8bd3074e250434f8ca492832f4c1d386b30e9a217c6108ae70e121a4c7a3438585060d7c1c2885e85070d7c3518bd310060c7c1b78c8305050d7e3518bd310060d7c739897a86bf2f4c6cf896718420e9c43c8d1112821bd41af8d691e4e37726b4c3a706060c9c5c4831f144a3d746b44ddd97a63acc5734d11984225047038ae292cf1a8c6108bd312ce34445718af315aa367c6ee8e07a1fe2a226eec71b1e61367e4018d938bb625ea688c3031a222ba44ef8edc9a232f4c1d38eb292cf2f4c1d3896715d23acc57a496786061a044ef895c8d472f4c59a86a30d3e0202351cbd319920fb459a874d060630841d3880317120c9c0f880811c061a8c2ad856510be3b9c71946a397a62cd4181891b07da3fbc66484eb0656317c0aa8c21173222b45c4939f0e6e) (q (ReplayFast.packedGroup 6 0x212a3cfc04f00a201b40378071009a017c81e868302fa088c52b8309188e25742a38eca843b294c10e8a768d4705f41118097012a1f7c35183e708563b5452d840b14ad1a8e425885913dd017e0498a4f012e165c52f879f14b61a8c3a6875f0ec2315c53b805f005e0ec452b8a53042a039c96046a38f3e296c4f78093149e1c7c0be8223012e02543518a7b181a0f9c215892d1222379c8398a5714a631a40d346a38f3e296c0498a4f0e3e01c4037806d00a201340278c2514d6294c4949057174a1a8a606c863059a41e490c877f12ce3034121479f8126293c4f7887b183227bc2cb8a5f0126293c38f879f0ec6315c641d1b118c306fc8414c5f8f2619f23cfc87b0126293c17d817d044643a473a87bb0ede31443cf8d5714ad30960be822314d60fcc9c9892c98332e8453d4c0d83be1afa5dcc53300212e16306902494d7025c04a83f308551ebe86a857f092a12343f4903682fb05f44f74431977229ea0bec093149e10c453787190f5e472c29d817d1c3a4174008809d0dda0bc43e987b50b3e292c2cb80491a86297c5c2933482fb024c527843114de1c643d7817d14f629ac43d886f14b629dc5dc8c0d0ede24ac04e86ed17a6093c3ea8597166a167c52f8a530d66292a535c093149e10c453787af02fa29ec60c876f177229ac52d4bb987e62ee496c4c198126293c3d7843114de14ec38c809d0f721ec41558cb30b3e292c609c1b70cf905f629d871910c644dc3bf8ddf0f9a05f25d0c72b0a76377c90c804113b20bec3c28011037210f402c867888632e843d789ef14b610c453d83f325b2334c494443194b6024c527872b0a76304c53b886f0862377c0d384152432064c6d14c138126293c606892b12522f4c5d28cd114f6218c6ef81a72432295c33985d917c9069e3fe8863034e36ac3c28ff8981b025c04a842b1d9e0f9c1f98a5714f61ff44318dab1f6d2e860498a4f14d723a44f0c59f149523a617d88e892c71c9410a833b0faa322c18b47af80e201bc0368051009a013c3d789631eaa2e847658a570a8e0c2453589e10fc929ae37b86f914d6165c8da8a5e9743258c3f188270fc12e764ec8ff30eca2eca4e2c76f0081258e3d78a570fbe29ec1fe896314b64b64496892912222e94794858b1f89258e0498a4f0e32167c52591cb02311ebe5ce87af07ce1f2c0498a4f012e01c4037806d00a2013402789630b36167c5338a4b0f4a1c64359903d14a6472c8618301023229dc52d83b1168a017c352920292c71ebc1f38093149e01c4037806d00a201340278f5512c6296c3d2903d0df22d124b1c7af0fc6102c3f048e986ba3faa3d7c07100de01b4028804d009e23a44e28f550fe61ebc0498a4f0e561f1c04a890511261f9437c8a6b236a297c2d085a514ce292c86187ab12c629dc5298a5b076244942b5849e938b1f7c53d88e90f96024c52780950b36167c2cb8a671496297c86183550d6629dc52d8a53243a3c4c494858b13892e261e287c50f9629f48a9881e968b1f9460692d892c7024c1aa8a4e91d32e744f787f307e6296c3e287cb0702478c1c88093149e167c9248e0f14951fce3e58093149e01c4037806d00a201340278a7b1d961f7c7aa859b0b3e165c2a38a671496297c3598a5306021e9481e86f90d0243123d2c72523691c263af89d88d671acc370c963040e037a359c0e512c6084490541e3a31a420a0c1c6fd0fc9024e0f18a7300da01bc0278071009a01440c18f550dfa1f944d688eb00da01bc0278071009a01440c18f5503c629cc37e809283c7078c5a2421d876250220f1c1e314b60874529887700da01bc0278071009a01440c18f55045a3dbc32a8a4b0f92166407b8a5f2282387c487850d207908760f1876914b5078e0f18a53043a502496c839907420f9c52b831307e629ec3ed87a310ba1ff4426884b084248ba10ec92d12522e9410e86f71be229ec036806f009e01c4026805103061a8e6688f54843b23a4036806f009e01c4026805103063d54049c09701261b820f1c3b1281224ac5e9892d120a107c401806d00de01c40268051030609143f991611992176438d81170f4a217c2ed41838d460bfc3598a530306296c0f18a73001629dc1d887f328121c2449681f11c4d078e3598a530306296c10e81e31712380c53b874d0fe5078e3598a530306296c35182ff03e2078c53b83b1240250220f1c6b3048a1a8c0f1821d0e0e1f547a286bb0fa2341443789ef8b36299a10ec6b314a61a8c027807100a201bc026806d048a08720c1c6b314a61a8c027807100a201bc026806d048a27bc5398183043b40f46098a771712078c10e41838d66294c4f78a730d461f2c3ea82450e0e2e840f18f4504321aec24382a70632295c824908f14f612b40c1887b0f7527be35187cb0ca91ace35182450e223832351c9ef183229cc35181f1009e0144036806f00e20134359903c98330144036806f00e201344f7800b14ee4584616800b14ee21dc10d8a5b0fe6294a4f7c9ef14e6238c5338b9b180b165452f4b9b8e1630b48cf87911e3527be5ce8f1b18ae167c2cd8a4b18fa299a351c6a314a627bc5398b9b14ee304c6028a6a982707f437f899918663e52602c9ef14e61c1c5d0cca909262e762cb8a5e97371a8c52989ef14e62e26027807100a201bc026806d1f4e40f40fe86b38dfe) (ReplayFast.packedGroup 6 0x235e48a8a33006a0f4c5134243946e1c5451f86ff201100d601a8039922a28ca01ac0390e2a28fc1958a3b006a245c4d89039048628da01ac32b147600dc01a834d1a160fcc51184b5148d18d604a8a16807300e450d40958e2a167c51f40398e2a28fc5278855006e00d401c8095143e235c521891514661acc67282ff062617641a586351445245638a859b147d235e04a8a1f00721c5451f88551fa6278204ac095148e0fcc38a8a3f19da24444e58b3b10aa166c15c8a3312c628bc521886f2771025601c8715147e33b44878301083e21541958a3b0efe235c11c859b146627bc25a886320f214ec5218a2307ce025246bc32b147600f45178b7f0cfe401a01cc855065628ec01a80390fa614f43eb80df0aa21b8411b8a2f143e33b448a88d70b2618dc89b8a4693df21645bc860f221a3f4c2bc91a320c20f7a4f4c2f91be9274e3498e0d1f1a502c91c485594561c542cb8a3e8e2b1c544a8803500722154523803d145e151c4f4859290ab274c519871512a22cec01b8035007218c467785928e2b0cac51d87150fba21545138bcf10aa289c519832b14761c543ee91990b3a285a42ac9b7065628ec01b803513a628cc2ce8a171972287c180834b1222272c616885518ea291a42ac03d10aa28bc6058a4293a70cac4718a3a92c701341f98901125226dc01a89d31b66332459a830107623c4c31b815b221e13ac193856b1fad1fce1a889630e3e085484387611cc11a8e3f28a3e86571fcc523832b10ba0cac3f98a470fb61a8c3f5479f99da287a195c7f3148e0cac3cf8a2f0a8e00d401c8a3f0df228dc52589ef0ec6294c2c9859b0b2e189c519892f1455294e1958a3f0df228dc3cf8a2f0dfa286c4f787610a8e254c76e82ff14a60c0450f4a53947e085486d8357149f167c50b4a4b90c627824f7c32b0df228dc37e8a1b0d46165c5158fbf09260824109859b1466375486e49579f7e084c6fb47f38f3e28bc2a38037006a00e431b87f30b250cae3cf8a2f0a8e00dc01a8039065628fc4f4859312ae260453449e98c6e18a400987a3146525062068c648657165c5158c8d0d4600dc01c8c390db228dc33f8493065646923cfc79f147e25044f0c59b146525063cf8a3f1282165c51549418f3e28fc01b803918022e8c51b479f8d461b1c3cf885f202203142fd85510016290c4a08ce51e62287c5138ced179644924a0c87510be17ec808853b204e37040b58b4720991e7e01e8a47006e00e43cf87f392ae260460a479f807a291c5198631006a00e42c987c10b3a285c7b78a47006e00d45138c0907e64e02351c6a30e4e28fa351c6f7006e00e438e8a37191a30e22b2c0e5228e1acc0248357036e0c5c6e7811e88631a5c34a897486571f243e98a370d820cac06f8a2b0b2a165c51989d7147d0cae29e8a37041e287c676868906023f7a121c5970b36167c5158a33142e3c6c63e8c5682fb0c2ca0a40a18f9246c41c0857b0cfa01ac071919c812f1c443ef8853195a1f341678bd8812b0d7c49589a70fca4eb437b82e10f71024e2ca8ae280e33b6c55a406f81160662036c9971891017e39590e880a3002c57b404f95da2b4c733917e809b0144027804d14e61e8c53d806f0126293c0368a5f1cfa21d488f8a5b0fd60d643e4805e80df013453980930e52293a036c59900a301345398093149e292c02884d314cd01465258c05009a29cc0498a4f00a2442453d4051809a29cc0498a4f06c6014403687291cfa21d43f88a5b0f921f2c195805f80be294a036c04d14e6024c71d8a4e80bf014453b83b1012a0fcc02f8e4b093d017e0288a7707625024614912480a301344a0404f8b3a299a026c9ef009e0144036806f00e2013402f903d01421be453786f702fa024c527809714b601043738e7113c1025e2188a77009e0144036806f00e2013402f903d014214ec37c8a6f0dee025c121856514f6218c25a87b114ae1d34017456582fa088c53583f3125a24a44888ba5069a162c60444b58fbe069a218d0c3009e0144036806f00e2013402f903d014221bc0498a4f173a296c37c8a6f02fa088c52b8f8b1bce29ec488892d14d5090e027805100da01bc038804d00be40f405086f914de1dbc3bf84308143013c028806d00de01c4026805f207a1f944d389a5183e2f4c59d86830f3e02843e787ff0ff2298c53b824f19961a9c87d85d908f615e452f40a182fa024c52782230fca02844d8889914d6296c17d89a7134a2cec3cf824307ce0d1c1a6830114a60efc2cd80f714ce159452542438126293c3f280a1136222645358a5b05f6269c4d28b3b0f3e090c53b8871078a3074229424382fa024c5278223009e0144036806f00e2013402f903d0fca26b44c080a11a0e29bc11b8239136222645358a5b134e269459d879f174a262c5e98ccb04861dbc3c0905d10522dd47838627098e16ac25a8a628487013c028806d00de01c4026805f207a33dc1cc8093149e1c4c0be823905f627bc10ec87b08a61ee40dc8bb88143013c028806d00de01c4026805f207a1f944d389a516761e7c4d8889917a629ec76587fd0fe6296c5a283e7043a1f7c0d38a6701421dfc3518a76843b1ff40be9409073238bc9ec8243071e1f2c18989e904391fce53d87fd009e0144036806f00e2013402f903d02fa088c43288b308163d54807876f0fe6)))) (q (q (ReplayFast.packedGroup 6 0xcc02687fa9413013499d49ef809a3822369c0330da52786019804d215d24560268033278d003e019804d001d2436019804d173d22d601992329163013485548ad8066013445a42e980660ba2283c033009a141a455c033009a3c1214bc04d00660a5a454c0332115229e019804d1f812296019804d1de922760198f5a912f00cc0268a08912300cc0268fc6911f01345c1488d80663d82445c04d1fad2226019888a801300cc004488780662222441c0331105221602680331e7121fe019804d1e7d217e019888690ab00cc43f485180660134597476b8066013442846e7809a00cc458464d80660134447455980660134455407d8066013403e4513809a223218dc04d1159015e02680568483013445441e5809a22120b2c04d114905260268033114d0506019804d198902fe15790da807f1f7442f87db0f8a1f2c3e487c7028207948088f1924763eac0a180bf0ed60ac415782a5071e00fc76281491de202cc92581ee807f3c6401f8e8d278612140a240bf8fba217c3e281411e32079491d9011017e3bc40b2803f022d05960b287c902924374a1680b2838b218418d4141838a1da43e587dd038a217c6a2889d01021f142ac87db002609042ec851306b240649948399101a26dc5d28bdb163a050493a42418fba217c3e2855900d21f242bc857b247612147d580b321be0a0410586e6838b1f7442f8d45113a020439387c50ab2002c3ed80130f9207143268f6f01ea393412085130bb222442bc45138102201c4db8ba517b649d4318931284831c9c3ee885f0fb61f143e587c7011e14c49478241269a417c28984bb090a0514140916f2785144e29884a30a4605143da82af2785071639387dd10be1f142ac806500d21f6c3e5851305f221dc73e804b01ea09948f18b4f038a0bac00885311ebe1ee2289c7dd10be351444e80810e4e3c0c3ed80130f9221544de89b71b8e2e945ed862724ea4994289857d08f61a9c37d886107e620ac02e8141828213e2430c89715ad144e3e2855900ca1f246808ff11982175c430827f0aee144c25d48558f8a1f2c3e48807101217641cc936110aa15ea44ec72700161f7442f8d450fb6004c3e587c9162249dc5858ffb1052272444e8abd0a1a2aa4326937c913b31c49be48919ba634a242acff116a51e7e38d8c5721811b9e3ed87c50f961f1c0cc92b121c9134e2698f6f022d1b8e292865683cb17ec42f4073809a00cc55b8fad13fe2b645518c791615013e02785d9040e083c0f281df04a2473489b8ec300e6201c4de89b711262e9476b832b275220b2027c7e30a76083c10591b125f6176410381f10dc6013a35bc6b71611013e37392eb00f2201c4db8ba5009e2bdc58b927f0571013e40389bd11261f947618597009d1b9e3738adf162a2c648e68ffb02fd1b9e0408807137a371c3738715a39a08fa373caa716124edc58746e383be079489b8863041646c42ec820f040e07c46598f031c721bdc9758081100e26f46e388930d524b1235bcb0f0d0218d631a8b0e8d4746c47ff857a8c9f46c48154635959a2b748ae8aa68acf0c2456644458e5612ea198d36915990946127823e83c70c5c19d403783360e3201ac037006a1f8c0f18b1e830b219401e8353077e0c4c5e4840b030a39540da8019002e035c19e41e386a6078a0c2c3bf113900d60728353007232541219087091e15f406f92090b0218342ec853d073200d419589a717a60614184825086571f8c81c9268830b2f4c4ae880b286500de0c2803716660f441214037806e2c82128c399077e202c5674185806e1f8c76b8b1f01fa0d4c07293910072090c64a8399210e123c2be85810fa617647c6818504a22c64761935e84a3166c87c4185939627244498bd30fca202c866403790f60d4c19580370ace14d4327818504a249e427e81c1248219ec31a8445097636848f38657023a0cc419c91ff04c2129437186e703de035a31ac0370ace14d493c860d038219ec31386f70e2218d2327c35304a200dc2b38535038219ec313927909fa18341df845108120044292906b0f621bdc31ac59715de24345744567a10e090c19581c106a614ec84181850ace0c4c91c432b9f3a0d4c3208645002209460e0853b08aa420a121c039250d078e43381c116aa2da20c2c1c110f6420c8c9845508a2486494980958342195a01cc3170fae03946ca403783820d4c43981e2806b03f41a980e527224a1c64a833f15320e64156908715520c24599848f153e15f42c0854701be1764107880b22d62a8a019c0390d46269459d8855065628ec019869309261c2c91286c101be083c3cf40338c9e286c35189ad11d600d451388550e2a28fc01b8033146e090c37f8a1f04a207c40c28891012a1f5c50b80e50d6d061631a8a43006a289c38a8185147d224635189ad11d6193c50d8243143e269c5e986351486215404a8a1711223392351c6a314362454519864f806a289c1958a3b05f621ec29d804120ba06e432789639ef619ea351c6a30dee1c5451f8855065628ec37f8a370d26311462a8c5713c200d45138c8310a91a8e38a86a28c6b1c5451f89e10c6a00d45138855065628ec75489c68c6b18d450d8035144e245451988d790e62e7231ac635146e1c5451f86ff006a289c48a8a3310e621543078a7d14461a0c46b8a1f060607f41218fa111cd) (q (ReplayFast.packedGroup 6 0x1ffc88389db05a90e1600d808b0aa21ffc8e0828508c615fc85084d7079e05c48f183e4852b050c04585510ffe00fc741829523824e5c23181a111f215fc1a784d700d60a140b890a0869f3a0c7834295828615443ff8295091a0c6487e905e852b15443ff803f1d06050c14a905f0faa0c4c883872305ab37b436182b11d110a562a881a10e420a5202dc7ff028606849cb855105aa0a5402d81a10ffe050c9cb944505ab1ffc2a890fc852b0234883869509dd0a0e2b3899683171d5c3aa816482fb2c049358629007a2bda068c5c10b7a22742f082408127004461782d51c6d007642d840b171100360be800b001a3bec005800d0fba05f4581803f0fb6004c3b48adf18ea272c0688d45070900363b4817d007e1f6c00987dd003a27ec5788aff15ae151c1f9800d01a2291c55a400d8fb600fc0be8ed700161da4009801d15ae30244e4895917a6272c4888af10a8e1f7457f89fb001a1f143e587c90f8e176c30d917f001e4f8440585bb0b721d3455a8399024a131c1ad920707223a041ca93e90676106c15081e101ae2d940358483096611e200ec7690126400c01f87690016024c88e87dd15b600343ed80130f92034455783011a8a007456c8a9b03fa1bec643850d03160a543774093801a1f6c3b480130fba0fcc63a89cb139235445e9809301a20a0c2ef8cc913ce2ae46a2801d156e28cc54b428381a21f6c01f80130f9227dc5598cc91c96285a068c00d001605f401f87cb0f920a0a049c7db002631d44e48bd302fa002c01f8ed70bb6459c8bf880b19920ecc1da809302fa1f6c0058769007e27245e985db10160e6413289df12b2272c4a7800d020a3b5c3e287cb0b7616e409284e507223a0420d8179069e04bc46588cd1182144c0688027184d0d3e0be803f0016176c4ef89c90fba0c3407c895d0b2a0d3c574400d82fa49740be87db0ed2002c9be80130d9e00342ce89fb156a005456b46cf82fa1f6c3b4800b26fa00fc0098a89150a2a2c63a85df13922f4c6a28ccb151900363ed803f02fa1da4489854701ee3b5c00987dd0f921f1c6a289530d9e17642ef857b0af22bfc56b80e7090a123c34083f3181202140358ee51396082c1328911001a4f0a4a9c59d15f9244e2ce8af08d9f167456b941715f90a0e82980e5050633921a7c5470fb600fc0be8ed700260d3c4a989c90d9e164a1a7c5470fb600fc0be8ed700261f143e58bd312b2202c2dd8399024a35341c889cb07ce24445f6834e8f17143448747698ed21e2c0be87dd15fe16743ee89128f171f6c009803f02fa1e2c2a383011dae2e523c5c03f02fa2bc47b7826a8ed31da43c54a4b90be1daa3c5c17d156a3dbc9b7434f869e164a37ac3af2359125e7208ae882fb1e2c7b7817d048a1e2c3ee804b10f21c9c29d86f5194e125c5a38521089219ea0bec78b02fa292c73d8a9c94971e2c73d85991ede29fa489cf6f151d1e2e01f817d13be1f6c00989130f1627cc56983f300162bb45238a4315611e2e01f87e30f1601443ed8013007e08ec56a89f7122605f44ef8af9148e290c5594a47852e2444007478b8fb6004c3c583f30b32134c5424a4390ea1c9c95981168f17002c489817d0fb6004c3ee887509a61e2c41b874d0bca466a51fc85502c9256e31b9172922705f43ee8ae90b32134c54746cd8dce0592282c1a5085505f66a2817d06b2045c24ec7270a090d663948359223d05f6269849d2362002c3ed80130fba05f45018b1115722a3c00a86cd15b505f624e91b102fa1b3673e82f90096125e43a87270a76329c7058523092d05f600587db00261f740be8681196a27fc5858ad9002a2a320bec49d236217643ed803f00261f743e287cb0d9a05f45578a850c6e151c180906f11720f9c5bb89611ae6417a366c00b10ea1b345598abd122618dc17b917f0e9a2382366c3f306021b346c08e348d9b0fcc6e28a3e893b134c3ee87db002600fc3e4857908f615ec06286cd02fa151c7f8849d15b62abc56c8a8506021a0407b8a430f8512763e4857b1fe21f743ed8013007e15e423d80c50d9a05f42a38875112a1f143e58e7d0096256c55c8a81152e03dc116849d122e0d2c1a6819107ce45424adc04b0a8e1f745238a8f01ee256a523c3010096256c07b8a7f151a07f43408c4a92b7290c24ec95b093a164a521c3010fb6004c3e287cb176a245c19383491e520e641f3839104c905f601f87dd0f922bcc57a8ad515663dbc73e8e35153e08b40be48958c4e4082366c00b0d9a414431b89f7142e2aca366c3f30016225451f882d1b66272c4e48ab31572279c65a8ab71b8e24445f68bd30a8e27942c9804d11be0d3436691950d5528fe5888b0b15f22af4340854706023f7c674489581ee1f8c44a83f3001620b44e58385142e134c540438596222c2c57c8abd0d02393a0bec50d167900ce019817c809b01341c24a3b809a29e251bc033009a4f32519c04d196128be019804d2051145e019851687f300cc02683f8945701340198da48a2301340198510831700cc0c54a27809a00cc5a14a23809a00cc53042878066013414345d3809a00cc2e94345806601341a2450980660134284439d809a0e7250fc04d1dc5286e02680331fd90626019804d0311285e019804d1e81111e019804d088d1bce02680330de51b5e02686d6802b013401980148ff7) (ReplayFast.packedGroup 6 0x124395811f0992046208fc59b032e1f8c522872b25062bf4024851b055a0abc0f888e904460bd458f804f14822bfc34086f9038e4ba40f6847b0aee1aac08f897101e24caa0f6caff15fa40ec24c8c3912fa307c8b68b80838f348c43882cd238d065e3f18b1f148a05bc024804f1482166c56b907d018a15cc2bb81ed09e604840e38193032e1cac28d903b04260a8410282ad15fa0e344ba9383158e12941cd8aff0df22e3a279c7e3148a012458f816f20fa15dc0f680c50b362b5c2ec84f30a371cac17b826e89e703c43f1804f1482166c5228b1f03e20a8415782ad189e4ba449b900509e60ca417f8913270513ce49b8af10a8e24044a8872b1a4640ec76b91ce83db1f8c0278a410b362b5c2ec8b1f1bee01ac97484f50762351c9af416f81c605bc735404f8b361f8c5228b1f009e2a8407ec04906ae03f427984f0809f1f8c58f8a4501ca00e42cd8035009e33942c087d30f9e037c23d8493091e2bf437f81ed25d21fa441183410e9a07c41958b610d5d07b657e86ff0656269c60f81ed03e245b435741ed934a2cec4d3891b06824b041cc81ed0a362b1c111830923d9013e3f18a45006a2c7c07280390b36294c593857d0fa61b3c06f92e9009e2bf41078eed0681013e2ec86ff26be0e64027834094a717642cd87e3148a2c7c072803908f6124c2478afd0dfe294c97487e9068207c434189730d55294e57e86ff22da08fa527c04906ae13ce7ed84f294670c6c47f4a159ea21f924edc85717c1132625384c892ff1bfc0fe8bb0832f063c0cb812092af2e4c4d349138ff20e5247cc7110efe025c90b485b801a1faa028d14500a1059e006865480a3003432a80130fc6014457c88f915662b540b38af310b62a7c4fb823b144523e656a80130fc6014457c821b15ea216c54f816722ca2bca42dc85b0b3a2bc4460c875001a2f0a43bc00d22c5216e54487dd801a01fa3edc00d178909ae8d7882a82cf1f6c0b3887715a9059e3ed816710ba004a0b3c41f001a27dc0058af90fba2a7c11d826b02ce2acc7c782871056088c3b7809c84d72bd4460826b0fba2a7c0058af90a56216a460c7db083e002c57c826b10ea2bc411d8c3513922f4c00685db19924ff455947218e4211c2135c7db10ea09aa42dcab3083e27dc11d822d050d1f760058af9083e00344fb807f0fba2acc11d8301142e174c0628f7718d91f760068e2a84d709ac57847db801a2f7a3e5c31321790bbe047808b05dd1da60db918102351c8e28881648dc32ecc93745158c9e1d9c78644c184ee09cc5154471892613042628515222211c48d2452b86b614aa23cc49318ee2c9439084710b02082423c46d78e4a18645ee89568d9f2ff406f46c380d23b0230dc0850af514ae0728be72412037a20cc08f0fb2026c20c451784f222aa286ca8b01ee2852278c0e506ae012467291bf023d13be30b8765091e449a26ac7d70dc112ce0728357042a38c20dac4950369120e00689d688f3045402544779b9235548544463801a1fac43a937c889b019444082a716f90f96349800d1b610e163e991f501bd0d9e15682d58e3a3efa13fc0e302ed08f60a28b5e83d71a5434b80d6836b1d8436240bd840e14aa02ec59f151d016e0b0888a807f15443ff803d0116050c4bf805b05aa006c05e803f06263b841f381a121fa33349cb85d704fe1764302860308ee465c3ec80e5001a4df4040805d162e2b740be917e807f0b5400d81430aa21ffc01f860508c633345af84d7070a030e1e78767104500fe05e82d50036016c4bf8143011615443ff803d018600fc0da862703423b843ea82ff03d627245e983670bb20d3c242810e83d700f4009803f17b620a426a823d0e1e2eea0dac7ff0286030c01e803f017a25fc02d82d5003602342a88ccd0bae09fc2ec8dd308ee3c9417f810f007a0d3c4db8ba50102004c2a8857d018a06d44308c75236506d601e8013007e2f6c058870f211d043e0099277157a4df44358b0b105a272c2be8905018a0ca403f9092818700f405e897f00b60b5400d8143011615443ff80c3036a3b841f381a121fa333413f85d925d20176040810f069e08fc4de86f711260cac7458a45207601720dac03d12fe016c05e82d5028602342a887ff05fe06d4313927710c233342eb85d91ba60d3c4de8905268a3a2c520857d07e6031422341b581864ba40878e8b10522f6c3b787cb0faa129475a410f93922f4c1a785d92285030e58b817d162a4cdc93f92bd1c4502f616a801b02861ffc204924f03d602f40da80c2817b10243ff814303d6333430191e5272e0a7c04685510bae374c1e082d50036022c77087cb0faa068c22680bd021e15f20f5c2d50036050c2a881eb06cf2d7c2bc41eb8ffe0b5400d84090286022c77087cb0faa493c02d85510bb218148e086070c060a2c1e091e5053e07ac04d8d8d1a010d863a886d683d70654226819f0c4e07ac388909a83d715440f583611a0107ae781803d083e1544680944106ce07ac38a8b1716122c3c55d8517154d0d9e58a90cd20a90d3e040880684bb047408d825d06cd0b562a887ff0632023427781a119c6050c77442959d6e2c5202dc143011a15443ff829500b60b5418c834f20be419c3e391c108c6136c78384f103c22f3216ac48d0d2a006c14a805b0286022c3ff8ee106260b541c2939685ab))) (q (q (ReplayFast.packedGroup 6 0x45145824043904e010c57f84f90ab649740b7800d1ede36fc03f8ad710520d6c5508f8f1569010e021842f1609010e0748ad70086156c6b08463156903a62ad8f6f01d1010e2ad816f007a149c0098d6104ca2ad402189c91fea11be7e28ad688c72db4028437786220ddc44188310c762142218c00b01210f9642f88f28123003484480911df50d8e2d182c910a10b4e16981b08123024439384628657229c0b243158a060bd6373894485a715644694091801a01fc3938090821f0c0417a4091801a1fc41ad8abd060202448a2919910d62aa45858b1905a62be42a8810f16220bd63c58b48821f00343f8835b228a2c6404887eb233221d407a8acf15be21ac55e830105a62be43ff855124ee425c0878db31b2203c418c80d902b10b4ea198d80812300344eb8efb17362c448a28b19001a0b4c03f93fd19ce2aa455e8adf045a134c1808b0308ee2be40488c5305bf315c0dd42d382ce2a4c07b914516322b7c9be88370cda300455e90511b650a3666e8c0f1a1509561698810846b0c5488d416f82ce01c60b7807110ba3b5a0f9c8f110a1032606480cf147d01c601e82350e5207cc132801310ee0b7c038828d121e095216fc7db046b07cc1328309007a218400983ed046a03d410d9275045a1dc467941f390c200f400985270aa21ffc16f92750e1e086c038830105ea07cc05842f580e205bc387801310c2003411a82f526ee0f9217ac30107620fcc93280811446008c51e42df807a004c43083f3001a149c2a8803f0ffe189c3b88b9113924d0c932871b1d060b7c2958313218e040434a843502b10b7e430800d00e20b7c7c787f106c608d216fc9cb122209560ae850c849f057457f423582ba2a820e3c88911c905be393885a82bb18c43148013007a0142052c9a7134a1a2c59d88ac80db0a846fb404f809e3c34016404f805a21bc016860f0a763f8c61f402d8fc6013c52080a50b3627ec5228597163e00b422c84850aa601b40dd8afd0afa03140fe86ff065625fc4d387bf060a0c1c60f8d2b0d562154274893480db1f8c58f802d0aa612146ea874d014a1f8c0278a410b36315c5248afc805b02943f1804f1482166c4fd8a45020a165c58f816f00da052c97481c7005a315c0ae8afc805b052c27e80590e9a176403280e30c0e05a45788547046a2b1c1d3880f137a241445c8325144a19fc0f88afd092600b211ac24506321db4249871d0afa1f4c3e786c114260e520e3c7e3009e0c04520414b8c3230fa036c16f0bb21f8c0278a41014a166c5228b1f00da0bfc3df938303762bf437f81fd038e18640a580df12ea0cac23d910a838f02943f1804f1482166c57e81fd0dfe27ec522810525d24d7c11f832b07720edc1d88759135a0c6c0f288eb11fe227c7e7414b8c2e37dc30287f9079e052c4dd41bb89262d443e9843080db05bc05287e3009e29042cd89fb148a04142cb8b1f037601b4974815d15fa124c6488b5082bb1a0c4cc897112f2265c5da854b02b901b63028af10a8e01b42be87d316a23c2457e406d88f6124c57e86ff03fa1a0c036415d83fa1bfc194832502ba0edc1d880d3117a230c45488fd1146144c010875904aa30cc35441bb8fc6013c52080a50b36291458f80c501c606ec06c416f8fc6291458f816f01b21f8c5228b1f01c60314052804f1482166c18081bb837625fc11a8afc8377091433f87d30d2e1a6c57e91cd03fa28520b7c7e30b362c7c2c0849315fa1a0c05287e3009e29042cd8b1f0b02124c57e81fd0dfe11ec3558b4d135a40e208fcf7117ad02960b787e3163e166c550811f148a02940dd848f00d6038c0f68e5b15fa11ec0278a4118a62bc42a386830af6037c4228aff0df20c04805874d22da3484974416f8b361f8c58f8a451542047c0dd848f014a01ac72d8afd01c605bc0278a4115ae314c57885470d06071a0f6c7d30af506ee2cd87e3163e2a8408f80a5148a01242c080e300d61cac29b84c482df0d740dd40c38ede30ea052c7e3163e166c550811f1cb62914024804f1482030c974816f0f9a1f3c3e8857b0af211ec24280d915fa2a841278683014a07b449340a5844608dc57f86f923860c04052416f8b362a8406192e90fc62c7c08f8e5b15fa29140278a410b2e05bc578854703da0b7c34180490992046456b83b1265a33da16fce5b15fa2bfc37c89fb059b1bcc64241ed8e562a820b7c069023e1f8c5228b1f171a15440b78d2909b6374c237903a82df012469d8ed105be1732061c7e3163e047c5228049018615445c687f725ae0b7c6948ed10b99030e3f1811f163e166c72d8afd009e2bc40b78ad701861fd43fc8e8b27062b1c341819787da3602061c7e30b3605bc56b8b1f023e396c57e804f0b362bc42a386830186272c3f180690b361d9c69088231d163b5c1e78fc5158d030e03488b901864e0a0b7cdf9023f166c3f18b1f148a047c1ae816f032e181457885470dae2bf40278a4106022b5c3418997134a1f9437b86f915fe0bdc3b389db038f3a2c76b91b8832f166c56b85d90fc6013c52092e90d8600f46648e8b136e0fcc6e28ba5176d05be3f1804f1482166c522811f06020d7456b85d9163e47046fb8af125d2151c1d88cc926be1bbc4de86f7117219fc3508b5715f9047e3f18a4500922c7c0b7811f00d6123c27a872b0989047e0cb87e3148a) (ReplayFast.packedGroup 6 0x14e43b287b7088619f2171c87b05c62ecc30985390eca19e422187b685c721ec171852f187e1e9c721452f8a7221ec8c486e10f5a19ba171c87b0a6e20947a68c3e859f14ec43d805115ee0b8c57d852f15f20b3c1f387ef15664aa43dc874d0dee08fc3f285d9134a2e9459d882d0c4e19e467481c11c6914be16788730a764aa429b8439987e101e0df867c86bf101c84642e3859e0f9c205840f081a4864562801106be1fd4433853305c61ee429b866327910d7e3f78ab315f20d7c4878ce90a5e464c71a42cf8a7610e4167921915f6189c17d8a9f07ce014457b86eb1b4e2bca375cafb105a2e9c3754439886e10e433d483b90f614cc29c8011210e1e6420682f326a520de57986f915e920460288af70dfa1bfc57a877315e51fc617d8351089d1fbe0288af7006a167c54447e78fbe219c7228c2312f61e24008448981be122430d47db83822e1484382428f57293c2784725842a07ac3d546eb953e01443758af68b8b014457b85c5153e1bae2cb87e515c61bf43b98af48b8b014457b85970b3e17145718a890ec606ea2e2c05115ee165c0168ae32362396a287c05115ee167c2cb8a8903762b8a161c0f9111d0a361f8885084b344ec185834682e70d5c392850e82630dbc12c805115ee0a3457d836f083e022415b8d9d07363f146018131084e1f940b9890b0dfa165c5798af50ee62b8a098c39b060624b4495890512360c9c1bd8d490586061c0538151026105ce0288af7051a2bec1b7841f01120adc6018fc51b3a0e6c0d581730b8a24ac2128511057a233c47b82e70b3e014c0d845c587360c0c610891b064e0dec6a4810b05861fea15bc39b0606272c4e489d1120a224c48d889919ae0c9c3f2837b1a92109c1498425049a055c15b817b1efd0a361b7805115ee0a340b98af110c6486412c84878fca1bdc2e2853b05e2025c54f86fd15e90a3614681a502e62bc44318bbe851b014457b86eb0fca1bdc1b7831f083e337464b828d125a24ac06280f1120a24440018cd71bce2be40f8822304921fd442b8d31153e2bd437c8af30ebe1b1472f9031090e1f4c3ea869712ce0bc483687ec8dd726c444c8cdc8b8b014457b859b15e2167c4318a890a7632643dc87872432461c00844a18b2e2b8a12ec8f705cd096656289a706060e6c610832719ae26c444c89a5167627dc0b9899b1bce342c66e8d15039a03e40ab93df033b221c469417380a23c82091ca37120a24448928561001d046e37c8af281ab01442cb8af6816f01443f28af6816b1dcc05a87db0ee6497205ac0b50fbe4c0c3858693094200f42e2883b108206740c98049016e1dcc58f40b78ee61c2c349940d04be046c0b990b50c4502d6349870b0fbe1dcc91686eb25e2478411b84a5033a064c20780b50fae02dc06a87e72606097206ac69301a902d63ef870b0d261bac25280b5062e03563d58ef3219102d63ef92f123c2103c0c9819d0e161a4c37584a5245a08dc3b985c5007a1f9c98180b504b21244256825d01aa188c09142598fbe48b438592f123c206740c987730fce01246548259024102d63ef9303094a08dc34987f50fb202d412e47e7a4ba1f6e3d192ae8f170e341c887c50f151dce38586930ee646923dfd05d01391e2e21f82848ee71dcc3e48209092651143858ca91f762ca404e876f14261a4c622875f18ae44dc2c087d70f9e1d342ec91b100b205a47b980f5072a2b446bd8ace8ee71f241048493288a1c2c6548fbb165202743498c450926315c3c980e31f5d037606f85790af6123c06e806a8c37037c30d4269809209a46eb8237002203643b44721a2664862367c5e90d9d1bbe3ef809c8a17012c3904363999230f41d886ef13ea0cb43e083050b7616e46be81510a160d8a394c8b91109052e62b901e821f1ca4566814b1bee0aa4156810f17b22c3c34491f917b20b5401e8af715762b745848635154e40c41118547136918d67b187a8821f37dc15682a923f21ca41f3814b159a2b746c7810f002206846988773161e1a245668cf50c6a088c8184773807a151c57b410f87ce2aec3c387b30e561c743888aa716124004587810f0a7a4572394d1db23ad1c6e3b7895a8db71d7c7d38707042e494a368d15915d51b3e4b089bd12dd1b0e2d28ae283d707ac918465f93a2226432f84268d83020459a435b960e00343f78d6706b62a943b98ab88d17218c179879520f119b617c9068823f14ec437860f0cfa26ac6fc811f037e25540358eb109dd18c629d9315243224bc33d82f903720b8c00842138e3a124c29d8619098a084c02546298bbe08fa30cc71d092614ec8d88e5b1f5d178e07081eb16f9165626585e30b7115ce1ae8e788aa714ec8418537a58e37d228dc2fb128d14360e0860f170a37e4368811e8a0714ec437867d034a06f461f87b7104a0b843f3442f90f61c7c17d940521d10d8e66489b7126220b41fb82c907620d8c3b588c9113a16ec217828906cb0c1c097415d8bde1b6a03fc4f9228a2b6c0098ad702ba00346df831f060201fc54d836517f2010c5698adb139627244888d5117a628c456c847903761764596407f801a01fc96744f99182045a27ac3f3050d13ce2d190330dcd0b6616c82b88087010c006908889a721e478a4463a0ee3322217c0a702a204ba098c13111922142074c9c917a60d3a021c5950086)) (q (ReplayFast.packedGroup 6 0x1c438b800d0602151c45c867f0de2126428785928aaf024401b80810a0626f42ab93c48b2307dc20b455792224504287c50f268114be3b9825a8a1f0c0401b8ecd0a8e3bf212dc25b0713010c218425b8862143c29782338ffa0034387877f16d621741c491b70466485c78887b90a42096c30f452f9006143c5698527006e004c2978ae50bb637244e48bd31ac23324558452f8a1e2b4c00983f30a4e00346b089d7156202041d88e671c45143e4718ff489fb0954915838c87f713f41fd45039c5a202455a83b115ad1286181812b117242e2243c1a907ee109a21cc023004a0cb2167ce1b059d10be1328acc884310d41e2441b80262c5a20bc4d1099628fa208c8ef127a09ec83a8746878b15fc3d784950d7644521a2c1e522090b3e4478307286908ee0548f3283af300c1a2413187da197c32d8fc4823f0e8432e882d0cbe459a08dc4350d6a4bfa06ec30710bd007643883c50ff2102c00e81d7109648bc2108f7b0f2a38f204acbd70f9a22ea044c6d311b101464538b36806f00dc0288f2280eb020488b403780a22bdc2cb8ae3023e2b5403a8af5006e2bec66a8094806f00dc4d58af900a214ec57b8863204224bc33d85d901121e1c3c28011032606dc4b38a8918aa21f457986f9047d022601b88630cf606942ec811f15aa213c1f38193093e3dac1d083b1158a2acc18980e525ce46ec3db407981be450c06e40758e2201e457180370a7626ac8758af9011201d457d88630efe1ec449782ab0f71022608f803715c626ac57c877315e6035420b83190102046a03cc05115ee047c56a8ae30ee62bcc4fb8079153e022457c9039112614ec87580d515f628dc55983170e9e046e0288af7153e047c56a8af92072224c4fb8afb146e2acc4d38bd313ca08ec60f8ae31022196483f880900b60e64273938f23a9035629d886311f1022601b89aa80f314ec01b807913562be203cc07515f6218c3bf8ddf20f101d608f823b00ea014408f8af715aa27dc2cf858b151215945598d35146d01d608f8ad50ee62bcc0288af713ee302404489c917a6167c544856515660c042e986a5166900de08f8ad500a22bdc313807915f600dc06a8af30236165c2cf903915c62a2454f856515660ec411d80751c45046e08f8ad50c4e01e46938afa81ab349c2e240a181be450c30d409580a22bdc3f285c5023500de57c811f15aa014457b807915f600dc31385970b3e2b8c54490c320363a7c79a850280f301e4559830100a22bdc43192190a7642dc04b8a9f15ea08b437e8095135a26944c08b3b22821a242c88996812b014457b921910c6121a03cc05115ee047c56a8863243201e401b928d15f2028404a848681430354571811f0c9248644138ac51bd60c4c0d388630a760e0405090df277502564d88899134a2cec4d3891b07d20252088c7b30cd21ed204ac3090742379c767837b0446044203cc07907ce014457b8095107a104456283090a7642dc04b8a9f167e2bd205bc53b0e3a1ee204ac079011e0252044c051199e2bda03cc1a1023e486420d40378a4a0b3c2508037153e014457b876f0c4e20a47a489cb0dfe224c2e28af2806f047c56a80790ede189c01b8ac5105202244e88899016e2be41d0917b084a1d3417088e0816f047c56a8037158a04c455980b704fb32dc3e68ff6816f1dbc31380371052272c4498911158a014457b8af3023e2b540988ab31e521f9407886f915ea417471a819506ae320201bc0790c4e1dbc08f8ad5047620bc4e58893016e1bdc4e888991392262c5e989050a4a10bc8618af908722bcc13e8cf70d061d1482e839904e200da21cc0510d8e27dc34f8693050e2acc864831328510a1e1d8828706024b4a217c05115ee209c57a878d05a20b5c3f2811f15aa014457b876f0df22bcc86188e115f21d3462b8977166a17645598c5f02c6155a03cc83915f61dbc313811f15aa19640288af713ee20a44e589c911262f4c4c5886f15f21f942e28af30df2279457a8079069e20245ba84e30b2e016a167c2dd234d047e167887b023e1e4c2218af90872176433982cf0c4e10bc250cd0d15f510be167811f08862be421c85d910f61dbc0288af718be10bc7a444438f261e5443d8765187e2ecc30a8fe688730b3c08f87930f2a1d3443d805115ee08fc217867d1b4219ec02c8ebc885f047c167805115ee06fc0dc8c5720ba20da08fc05115ee276454f811f0dfe143c579411f885e176408f8af90a7621ec05b89a717a610e48ef91b105f2201c3dd871d010110e60288af70a760b3c3b78f9d1f52189c7a48afa885f14ec43d9279059e477c3189083204206e4371411f80a22bdc3f7853b10f610bc93c8a89023e1b0a217c05115ee183c250440790f6397437042cf888621ec16782e38a761c743d842cf859e101c221842f153e014457b82e310221282171c05115ee0b8c57c82cf10f6101c2218c57037e114c3d3874d087208fa221caf308860b8c57c87ef1566010454f895700a240e457b444380a22bdc37f8662880f14ec1cc887b08861d3402c852f15e6101c62b452f8a5e198e0208a9e8a5f0b8c57c805115ee1fbc55986ff03fa3aaa221c39905c62be443d805115ee1ec43db86f708864d7c21cc5d90cf90b8e16782e310f6198c21c852f0cd61e9c22944398cc621ec29b84391049198e43d8bb30c26) (ReplayFast.packedGroup 6 0xbaa132c26508ad1b463fe91dc8d870d5c39246bb8efe1bba35bd3d1030d1ad602e835883a70a6c0e943bb8d260eea358d2e908c91a669b3846c8cd34ad4232466398fe11ba32fd0cd08c91976761841a8b9f173c01b45d78bae00da32dccb30ce519560dd8ab0841306ec24982091baa315a329c82d139627446e389051aa2224c44c831d08de11c42368359001611e40c3841916f63bbc37d86f51a9607f435583250ea21a34358816508b602a442a4649845e2232005c00b1f2d18d60058634821f002c08745dd80161b420bec00b02f90a5600582948507002c14145678016159a2edc00b14750cc600583308b8b002c80045578016439a2aac00b266d14be00587a88a57002c93f452780164af2287c00b24d1142e005936c8a07002c97144f9801626a2269c00b255d130600591d4897f002c520449d80162912241c00b193d0db6005836c88f3002c553447180162c02237c00b140d11b60058adc86d3002c1b4436b80160daa232c00b1629115e0058b1e8863002c575441980162aea1c4c00b15210d6e00587e086b3002c587418780162c22057c5b90b7e061c0574293957a177c55a4265801603f4522426380162c545678b0b04c62aa212dc00b15d61504127c00b0d6d08f62a3915684671caca25421b95922994551403d801600f401b854702fa2c5476985b883e7002c58a8b09257a343a0e2cf031cc60c720b7c00b162a2dc458441678a6a12fa0acc5e5047d04061838416812311ec69f40718016281c566812d0252105a01fc02d0835004e1849062801f115c412400b82ce002a006c8ab01a1002e0058091228a004c01f87dd001a01c427c800f04ca05bc9b7807f82023a6a01fc4f9228a01fc006c00d10d200fa043c03d006d00fe043800d00162f1401f411787d2337a01fc091228a13e40b78013001e2ddc7b3803e81a303442ee85bc81631d142608742810f002c058407189f2002c048816f00e2272c8a284f9001e0994237801280e313e40078071020a021a080c0031391021e4888e4880ff003c6b64071801613e4545807f00e22bfc65c800f04ca1c3c848407f89f21f74545407189f20244363800f00e2243c41a407189f22a2c0078265001a000c4348ab4808704ac1bf403f801e099418490651f023ca2007c167007e003c038807f086100fe043803f001e010c1ac8aae810f00fc08b8043807e10c402187a3002601c400684d3093a2ae45588bcf1cfa1bdc54b822d1b6e189c31b803720223fc48a7403f801a19540078071155e07140078aaf006e002c0488043001e2b4c56b807115b600348a28727002636fc3b88d3d21ae11c4040400f8712002c007869f0122020401f8071010e149c3418101002638fc7338d791182176a080c0910a4e277c3d18d2d0bb6462c5584087a28a00fc038800f083e004c1c4938c807f021c3f1803f0fba002c048810102de003c34f8081001a0fcc7118bc507624f12043c00b012204040b7800f0d3e02040438683083e4514009931307e631d48bf912d1c46272c2ec85ef0be200dc1d883b31b8e15442bc847b090a08f435686a70396009437d8a088203107c27c408983e609ea043c00d211201c4007800b01221d3c006824f15fe021c00983f3225a388c2ce803707622a3c7e88ab8810f002c0488071001e1a7c01e803710ba11b42ef835a801f1f8c007803fa28a106a007c43107e6107c10d89cb13a224144888899007e021c080815906023e3c8398b9914b20a4c143822f001e0224101415981021d342418ab503764dba080c41f07e6086c4e58911007e021c0408071001a14ac5e2850a810f0204021841f00e2149c4f98ae913be003c558800d148629b201fc41f07e6086c4e48bd3139635440218071010e2cd401f81010a4e2b8c4f98ae924be201c4048d811c3628d42f583b3061a105a080c41f07e6086c4e48bd3166a021c038800d02024a845e28ab68203107c1f9821b13922f4c59a803f00e225dc2ec8478807f010c4138071001a38fc85f8f83090608cc189852b09ee483401b87ff0aa200fc3ec8e8302021a540ac421b904e01c44158bdb217e120c0b7408793922f4c02183f3104e01c4403880902c20ecc04385271c7e2b8c4f9925f146a17a42688d8100660902043c9c917a6202440383990bb22cd4043821a8467039c21a879e810f1bdc00680870fd5086e2ec807108f22ada043c0710626414c23c8a8d10ea254a039c3b512b2105c2dc407180e214bc040843080e3096c3b98073006e096c03888e3007e1544387800d010e1a646c887971b15021e038816704b600fc006870f046615443ff9097010e00440a2865323d5021e3ff808f08321f5434c814511d901ce281800b0122119440389bd0466004c4718073083e143c2aa4073810e01c46bb821b00e508ce45982328aab003432a8ad68a1f370c043800b012234f4316850300e22fc46bb4503810e002c0488465100e26dc5d2870f11c601c400691991be2004c039850315ae2abc3168bf11a79140e1f98dc913f62ad45118aa088cb16a4471800b01223a1c04385df156a01c455081fd060236146e18ad68437151c8f44087810e02c610d809080e300345e28b6311c61c5c12d800d00e21ffc2a8803f01624ddc3498e8508ca155418c4071a40a14bc9e292050016024401b80810a06155c11189bd17da))))) (q (q (q (ReplayFast.packedGroup 6 0x16e2188c62d08da11bc20c86f50622079473f83991046176428343118c5a000437a81e50482214444e84871a5e16e2006c4710c4a106c236800d0ca50c3e1bd8383073a1eba006c625083611b41f6836f08e218b434f85550ea61d44341846f0e9a246c4ac8311061e003439c85b70b3617642d9882307320dfa006c625083611b41f684710c5a11bc3a8875306220c3c4c5895906de1a7c2aa86830e9a1d2c3df827704f217642f0800d01a2208c0f2845902560dd442886550a021fa426f84ee8623256448d862d0eee1de439987310b7a17840f28851025617043e08382861f0f3434f855510261f3c4c589590c4a106c23683ed06de11c431687530d0611bc41789d111320c3c3a5827901a20dd43d28654861f256448d8625083611b41f684710c5a1d4c341846f0e7216dc7fe867f0b660e0c188830f082d19fe238841b0c5a11b41f6891b0b6e25641b7859b8b76166c8b943cd88da189420d869f0aaa1d4c3a8868308e211bc3a683cd0ff2120c3d3842f07da1c8441285d90cfe246c4ac898b0b7a1efc39c8ee50b6f1f042db83828f7f1d2c2dc82790a9a00322dec7770ef21cc42de812b02521b32390c41b08da1fe421787a709061f3c2388399102e195439086528f5f04ac428472187da1d4c3a8846f12361c840b280430f5e20ba021c7330086229a3d7c9d111321e9667287859d420e22390c95912363ff4094942e8cab106c236842f07da1d4c3a8868308e211bc20c83030caa19fc48d837b1a921ccc2d891728cff106c236842f0ca611c232ac3ed0caa194e4e48bc0879b11b434f85550c4a106c3a987510d0611c4237874d103e47e440e8399083217643028df70c5a0aa41e6842f07da19544e4882f0ede194a32ac303123625641bd8d49028209e42a688aa8ca7106c3d987110e56194a312c69f0aaa1d343fa88570c3210c423a8cbf021e348230cc55b08ad166e217830f00e1103e4ac840f09a216e2207c95912ba408c18788aa86cf218c83c420990b20d9a0c4c2090fbe103c55a81a7155a218c3bf8189155e0354388853b0f2e1ec43dc8abd0e9a0b8401743678fbe1c84426420988322ae41048ab70df20624043859b157a0d9c04087e5047e269c2ec85e50526307c55881a71d461f24817459b810e0624557820910ae1fd420c8ab9156e1be44f387e5134e26b44d289b11236260459d88990b361f042a08ab10da232fc556839905aa0fa49b28de7045e0dec212889d04e623ec173459b88322ae41048ab70df21f944d38edd0c32166c556461986de06422cdd0c3005910de20b85c086cf106455c86f9157a4d8416fcdad19ed082655c843704120d9c2cd821315610b5634480292485084e1098c7d05bd084e10986190ec60b522cdc189157a4d8434480870322129a1b3c20910c62ab4344808703122abc3fa875f1b2e28447b482a9156215048ae88e1152d08260c4808704121d7c6cb8a511be605d403583670ba9082620c8189155e2ad45568087157a0a4c6d786fd0b422a5c9e28209156110de312859b0e9a1954558867f086d1d1e4ac844b1dba0c3420b80ae8cff069c3e38b508cab165c20c4625a1861d7c21b459b957210642cd86fd152e357c10487a5034e4f122cdc419157a021c11f85d90bca0a4c55881a70f922c9221bcab508324f142d086548313062425f440f8b3610620c4c1890e1e2a5a0c4c419081e062443386fd157214ec04b92192421103e0c486f7081a48648c7840f10ce10643c285330f721ec421b82fb05f219e454b8cb30dfa189455c418990ce10644f3870f152e1ebc4d389a5167619fc17f81910ffa12d42058ab903121dbc29d9079262a454c2cf9135150119fe0438a9710ce1d1c1f3854712ba3b7433f8cab15721c1c3ef877f2342484468c90790a52214c2568f448e8f021c1a38b4904462ae435d87468f5f1f9420c47ad928248623a3ccab200d129e2a090771d6509a621785c50a8e33d210fcc2f0f7d067e181933c820711b434c802d0b3e1dcc29d8a85058e012432b84c5091e08148d8806b037a2fcc33a819f23ce040c178821f0e8d081616384a7009214ec87582f704d20abc10287b501b21da482e47a98f4e32da3cac1bd0c0219d2000c305000102be3e080ae8f2701943ca470b8e161e4a1e2c9870789195e2b280fc8c971f5432545a98b52195a311c5a9100118762d486228bab16a430e40178b52005a00cc5a9003113762d484dc89bf16a426f40378baa00da2e6c5cd006d17462e88036828b051401b413b827600da26cc4d9006d180e30180368c0f181c01b460b8c1600da09ec13d006d050e0a180368c0b181401b44d789ae00da304c609006d191632280368c83190401b46018c0200da2ffc5ff006d17f62fe80368bf717ec01b43e387c600da2a8c551006d1e9e3fb80368f471ffc01b479f87e6291a000c001143d1e5e4318f8a8f2b41c420d42c381f60b0a3c9c6c313a51e1e03388c48b87170c2184765a84e1192239c71f08e50f1686a83c48b2b15042ca40c980460322037d09500dd1c66439918c82331c6408c464b8d26192a3a3c7191bad1c9e0128a088e4b01a48cb4717941a106a00ed0c30039132638884c881271a5c049470f90ca2e8221ec86708791bc634991848ddf1c2c6c346eb8f02412a374c3510dd1095e38582568dc71ff49dd42eb80d2) (q (ReplayFast.packedGroup 6 0x36a1bec42f08da01ec20c839b07d2159c2e287371f4e0dec0f88c631239096e0ca84310a8210bc236807b08320e6c1f4856708f2096c89f83591f4e07c46ba890112323ed49de425b88f210c42a0842f08da0e6c0c385c5136501ee217846d07d2159c0ca8431000211bc3a6807b0aaa061c2e2886f251a1ea465b87510ea6106c2a088b912ba24744e5890f01b60e644128df506fa096c43682230f8a1f342a0871b191d0df617b88e081b70df41bd812b02521ccc13b8165106218e4373407b885e11b41f48567032a10c4000846f0e9a036c70183590bc21a2423c871f18ce09f4634839d0d8a1f343e987d50d2a119423d83a1087e021c4318c930bca150439482831172189c4a5891d12ce21242b7837d19c201ea21fc46d06b21a241f4841b27ea2e4206dc21508f2083c10b846d0ace10bc0ca843100021d342f086930e0e1b6c6cc8465087e0c5c1d080db0f920f8c84785e5095a38e443184a70e5e155a2f0c46d07d20d64297868922ba24442a089cb010e2e4420d40db88da08541078217085e0fa42b381950862000432c846f0d261b6c23287570eaa0e8421f80d51f1a106c035814d01b60794468853f0bc203c407b93df0fda127c2f2813a887f11943a68d9908da11e41f4846f08b2122c21f806b0fbe053429f841b0316178407c80fb10aa229c1128cf28bc3342c00989110e5e272c59b411b8e3e046a101c20311ba27ba0b8c46d10de47c47b4860f1e1a430c20d87cd0f9e2fa44cf8495186205c43f484731f4e2df420c847906b21bdc5ac45bd90f60be417991b100d648640df86768b6f0f9c229844f03820daa2d9cdd30b9d0656000874d0b6615540c389ab10de3da43078f0d218614ec3e687cf0fa22fa433e857b02e210bc2478485032a0cbc37087e90d72070c69282a3055211b420c80d908f207bc3dd87b70dbe18d22d9c213000106ee0dd849c8b370cf41a0821506d9145e3b98456887f1a4c3838d910d790d1618c87a30022387421f834489df1c34349878304720bc430f87b5095a1af2246c71f0f461eec8e387b305ba0b5c1c6838f027a1f5465d8472890f0bdc440433786a60cdc07586bf0f9a2ce2241c47906b208b41ffc00b19e50f360019182873b1a5c6f14089858202221bfc695091a1af21bcc6930e1a39921bac77306b1046e10a8c6702361b1213ac60b04e90006000847106cb16741c440018c3210c400081870e9a06ea1a2c145072d02be46380ae862b0b2418a43118d263e3217ac05713221d720d7c6f70e0e06ba150c301083106a64158779035109d6304806a83bb27b48de41af9b7a0d620d4c57118062142000c6190001049e4388b6680f703148aa406d8f4e207c40e86091765010e341827903ee08bc45740018d3e1554218800117ae1fe42b3869f000210c42aa88710e9a18940368043104a37dc2ec8bd70ff210bc3d3848308361d4c3a8868308e211bc1fe807b1062272c4e4891b12b2262c3df88b90e7216da03dc2f910e21d343b787110f65010e2188bd70ff210bc3d3848310e2106c238846f0e9a0e641ea8419060601ec3b787331d2e247c499804300be11e2021c1fd0e621ccc3bc877706061d4c3a886830b7a17840f2816507fa2144021812b123a0344482802b03b901ee2a3841b0ea61d4423783030d0601ec69988b907fe1004093406d8d3e155421880010c4a01b2093c933131a3ff4515874b06f2170203dc83122e627242a6891b06fa145c1bd406d8836002c5eb87f9085e1e9c24186830a8e00362b3917480031a7c2aa84310c4a1d34000806d0f4e1814411807b018a106c236842f07da0e642388c35139627444828899024e0394006412787321e1423641018b9a4bcc01b40999d4a374c9bf85d080f718142a8857a80db1e9c30288230aa230441e7400da2461062000c46d0d3e1554218862508361d4c3a8847108de1d34316800d0622026403d83f5105e272c4e489cf13a224444ac896d113204040368127056a004420d862d08da0fd4417843113a222644e58905085e1fe434183890002452c1e58313229237dc150806e80db11c420d862d08da0fd441789c912b2274444c89cf12da272c4888905085e1a0c0d483890862106c947800122960f2c189914900da3622000c62d08da11bc20c91b900021bd444e8240835301ec236847108de049e0d78eaf068a109c21581531ac63842080c41b0c5a0fd441789c9131625644e5842f08de17642f0914b0a26090420c88cd0bc21a0c09385af208e040445c412780ee1d2c13a889d01a20d9445c409986221a7c2aa8431001a10bc3fc84710c4a106c31687530ea21a0c237874d0132133c41489cb139224144c5874b024e17642f0882322960c6c1cc841911ea09ec18281cf0649049e267862d105227244ac837481330c44218869f0aaa003421784710c4a106c316846d0ea61d443a681a906fe06b409383f70c9a2524238841b013225aa093c46d08e206b420d862d105e27244e7895912da198417a8471083618b40938a1c86ff1d340d4862d08da11bc0f2885107ee20bc4e7896d0a0d06a63fc862d08da11bc2ec85e1104607941cc885107ee06a468d882e86231cc4312841b0ef21ddc34f85550862003421787530ea214ac3fc8471083618b43a6882d139627244e789d1120a25644b688990622452c2ec83758a8e) (ReplayFast.packedGroup 6 0x106c3d1846f071e01bc1ca928f0126051422c80331dce0d643838d9908ce47da0bcc74d0002014401081670aaa0c4c3d18087045205e41c7806f072a4a3c04981e1827a051403584d70a72122c27f417984521d3400080510042059c2aa83130f4609c40bc8e031b3207840ee813d24ce05120bcc021010e1194295846d08360654218846f02f108a63a6800100a200840b38465010e1554189852b08da106c3d18195086211bc0a982170566380c138817986b2002c3448ee7172244c4185830d139627241da894f1316062c2b7874b127a2154266907482cf17fc8a5402180a2008423290c30001054e14f82ed033101ce986801080430654218854100a20dbc000846f0e9a02043ab85e502a6106c039847904b621ec0b3818b118e0d5401081bf03720ef41ac822d0e8e25f460a84990a761eec25d82f90b0900860ca805106de10c42a080810eae17940a9841b00e611e40b3846f0316231c1aa825b00021d341c183bd02f200844ac86370b7616e40978735003d00864738020826b100c373402184b600040ca805106de10c42a080810eae17940a9841b00e611e40b3846f0316231c1aa874d05ea0e0c1de81790d8e27bc4af88a110f61d3c29d87010f760b8409a838900423e741298627045228ac14d85b8826b21ec29d87bb05f20ef4082804b04ae0c6418884090d26478c0358451026a0dac19b82350f150e0e1b785410bca106c23c835510f60e4c8f1930d1dee0b8a1aac46f0e0e06bc1ac874712f9059e0a9825b000201cc040874d029a0d541c1806b02ce1c741c9c53910f61eec3d882f304c200442928523072612ea0b3c53910f606e40e0804b0e3a124417187bb02ce0bcc2918010870721ec17c837d8a76366a1aac14d0002096c43d808100a21d3438383bd03720d54336806a86ab0c4404042f5800221ec040846f0e9a1dbc0058707077a1ecc3d8817905f214e4453806b029a062a12dc1530836065421885e501021504028836f08de1d34236852b04b6002c3988d9908f60bd40c59121076a26f424f894f02ae15ba17ac779114e28bc31d90d084b714ac236841b0bca1d5c2a0846f0e9a096c898882b06b20ed44e589c91b32062c4a7891112b2112c23d88c70ade08ec20b90ac857f1c7c43d82fb03723104834425b88361d5c237846d0a5644c441583b51392062c463874680e7020438f81530836065421885e50eae1504028800108de1d3431b825b057e0d6434482f50832319c70b839d0d2a11b429580a322e620ac898830b00e6272217ac6370a8211bc180879f0b3245cc236838907ce0d5215fc41b0c6e10c42f285410e9a0eec20c83010b320e2414d85b90e6a45cc1f383550a550a6e4ac8291939240d212dc1530836065421885e5010215043a6800b0e5e1cc41dd85b9083249444b04153810200043a6886302a61dbc171415380a200040d387c710c60654040874d02a60c0420c8c6904b61ff4431840b16720efc0c287cb01d608d425c8dfb05c5096e18084190e9a080e38e940b0a7638e20a9c4b506b21a240d384310a8217744cb890f12fa24040a9846d040610646348479045a1b742c6834a8407069c3e38a5903e23fa203dc599071101460ca80010e9a01ec02881538a764c5490c80c99f3a134a028c41b019211942aa807b0ace10bc0ca80010e9a080c12d8707077a014434786910e5e1cdc349870707fa2cdc218846f0e9a272c4e4894f12360e0c1bd8153100a1af40c5847b10aa04a6053856e80a305e423787c3117224844e5812907fa0e0c1bd815300a2062a12dc203085e106c1fe85671dce0d62101c1950a7e10c2084c1af08f1032603d800110f6159c217819508621d3406481870b8a01b43a682030a820422101c3fd08360f5c69141099172272c3e189210ea61d44237874d02120e0c1bd815302560e640b28d2300a2106a084c7c3122e1d34094841b251a10645cb83890a763ea2064c80300f6000443d8567085e0654218846f0e9a1a7c91f806d08360ff410181090712070412d8291019104a645c89cb02510a461fe8b371396272448889590692162c2ca425b8e9a0a2c14e82911bea0dec203891b0c4e45c2084c42f00f6000491f841b07fa1d3443d880300da1a7c2b38195086211bc08480c905160a741488df506f649c448e8419120a331a084c74d000201ec101842f247e106c1fe8195086221ec03685410ace13ac2748b371396253c48881090add080e91f841b0ede002c383918882531ccc59b40c98a820bd42f38129019224744b083830e7216fa064c5411f1222e434887370e6a22ac907407b80f61064217846d07d2065421880c90aaa119434f80031256272406d80870a82000c48787570d3e0e6c1f4846f20e6088c35d83590a5e1a2411793bd033e2404067820314b1036e232846d08de106c14b8b91120a0a1a064c0010e9a21bc06487a70bfe2072064c42f08da01ec20c839b07d2159c0ca843108de1d342a0825b01b60d6434485dd050612840cf88b9002633d44be8901018a033c48e80f1046208bc6ba850306f607c414d81250e660afc3a886a50192059436a849b0dcd0afe0c3871f073a1afc3e987d50d2a1fb206dc25b048a06542188541085e11b403d841907360fa42b3800108de1b1c3cb841b06fa3bac9de88b919ea2724480891d1aea0dec14d82bf0ea2))) (q (q (ReplayFast.packedGroup 6 0x14ec826406788da0fcc03385c508e205c42ec86051bee372431689c912b216742a38d81071216ec2b380e5024a1fe4392417188e216741c481710f9e33920b8c46d08e231d44e58dc70b3a0e24072800100ce061c8fd81710ece1e8440d879100723394278807922921f4c3e4858108f207c40ef847b0d5e1bb437d835882e311c42ce838901ca110488a4067a1aa11b4913875f083605c48a584710ace019c3e687a71fee11dc23c822d06e9019e3af90d5130e44541e284211046019c03483391d7d0b5e0728440856b07045c242b396822cd458c428d8c5e2142106c3ef0519079e2188541000211bc45b88b922e6263c4b084010e8a02c42f38140801b00342174127824e0d646fa87670c2621bc0f38fa70d261c1c1bc8d99041a07845ff84ad0f8a423a0f3c1e7085e0ff42b3812706b217fc30784310a8237d43b3886f0b8a22e44e587110a761ec43b7922883cf37d43b3886f0ca1049e09390c30acd049e363812708da37d43b886890bfe183c21885410516176400088b9123a2634a0f90c300021d0c268846f085e0fb40f382790c760cda093c359056600040938c3f037e110c2a9412791ae11e44379271104a049c0288419073210bc4b4818685670d641a488d7009611e429d886f0ee2209c000868908de17fc3078df514ba14dc21882f90ece15043dd80510dee061c1aa878d056a0b7416b82b303e22e044b88ba5170e2dbc4cb8d170d1a1d0ca0f8f0b05fe11841bb8cf1085d0d560c380010a4612f423d8c5b1d390d2643787710d120d245d9851b08f244d429d8df506aa0be43b386f70f750d562868431038217fc38c854106a6356c20c434990de14e43099278868f144c4b24337885e00043a282770e8611bc05884cf00e20e7c7d285da86231f2c1df838d002e1e8a17ac7d723fa037a176c91b1e9e17a42a785b104823e8c42f426b8bca3f22118c4030efa08c413542db8d3636d215fc6270b9909ee08c808d04f504de09b805e853f1a9c357868705321c9a137c2fb187e21c414f40fb80921cac89582af04dd03e607d80f90bb50a7e1ec8572853719042e642818fea1f9a090c121213219da09bc8e90e560bec16d81370f02046213dc72b05f6023c2989191026d096e09e803684af17ec2a88b2484ab167c54942538d2e35c2114c7a3028a1742101c7cf1eb107a61ed864e83cf15041f68831139225642ca840e83c31c1c7c88e02839b319c10141af933a22d2032c06900ca18720cac2c9145d059e431884e821317f4300806a820f130c29190ec80df06e482e4051938e1f3443d853b0e3a3e343dd89e90dc100ee29985250f61008617982d70f6d0006000874d00a20084037809300760efc38e81090bfa180486c810682131c7443d87a3022614ec17187bb05a2004432080f30a3e11242e683e107c500ee037800100a200843d18093138e119443d808708360bd43a68419060200ec2fe860123c601ac17c81070dee1c1c38f835908f208b42db8de4820f21ec73a87bb06be19ba01dc4190042021c20d806f0002024c0ca84310e9a00ec89a8389198e241c4c0811302120ef41ac86890a7e041a084c71f0211044e43d8645037248da079c5330c8219e201dc021010e106c01d840508060f9c20c806f000201443d18093138e119443d846f0e9a0e641dc818b0dce140407981c1261a00440a1864507221f5c2e840f390f603cc00882bf03720dac22840f3810e0bcc227836b09de123201dc74d00020144037809300421e8c4e3846508320c04043841b05ea1d5c0ca843108de044c0f08399077220ac679818b139624446a88f89069203c40b38389007603cc0e6885482cf21ec043841b0382146c23c8483035e0ef40a1864502cd078618087a3138e11943ab874d0226331c0ead1350711044e3d1808708360dbc23789071202263c5d28b3b10620d1c1a4862701e2044c4cb868906b21c1c1de81430372059e20481a2822714f43de85450a861734263874b20b607541f2409380de008402880010e9a15542ff812680df01bc01080870a56106c02881950862000404990c308c9024e20c830108da11bc3ab87550a4e0a5c27a8a17120a3e2401580cf13c101be01080870a5611b420d8051032a10c4000846f0e9a0c4c0b3855508ca01bc2ec85fd0c02437c03582171c060d041ac800b018a44c411483b50f82062c3248cf280df0654218853f0e9a0004028802102ce155418987a3012601bc0628341046a085c0f081dc81271d3400080510042059c23287570aaa021c189852b08361e8c1b78195086211bc1cc90df0a72044c2488d99219e13fc049835900160f8c26b8ee72262051418585f5072e17440c58c0702f323bc15a827a8227437c29c808708361e8c1388387012613b401b85cf0fa60f8c3228641041e079c95640939b3213fc1ac800b098e1a245268b9080df1d3400080510042059c2328555010e14ac20d87a3032a10c423781790bea27bc037827101263664867835900160f8c3448ee7172200cc4e484591316044c3a584c7006d024e043806f062614ac3d1809302263a046c1928f180e16ca089c3130f460e2c09e814502861a5c1078235276238bc14092ad0676044c035852d0c8219d2049c08708361e8c23784590d2a11ac23484670066319c01b8ee704aa050c1ac870703d101be18980870a56) (ReplayFast.packedGroup 6 0x2b1c5458683061202e61fe8cde816300d492e4095805621c43fc80b080bf00ac22b847500be115c04a802a80bf00b420c841b08ae11c42e28001030e0c04007847908de00ac0ee8bd70c5a1f343e287f9085e0ff4639835900be1bdc134854704462eec8b9405f87fa18b40fe83010d5226544b88979174a2cec4988bb5185620c462383a3064a1de411283a500bd020e31987771e9100c62a081fd0dfe1a0c018406d86b2002c34481e680bf15342a7888310fe105c0f080d0801f00ac04187090056020c3af871f073a21c417d8e750f3601b40078c4301722ecc26e8d97103e209402f87cf0fa21b5c2ea80ef20ba3d4c0b48c9b0fd9020e01588d7005a020c015841b08ea115a041c02b11ae00b4041400f805621c41ea8351177a1fc421d8c3f00560bec438872b188604dc5d9800e83bb1e9c015887103b9020e015808311ae115a041c02b0b8a2f5c3e687c50ff21e9c21785470c6e159c1fe826f06b21c4c006808304d109be363800b0f4e18dc2a387f922ea10ba05cc02b10e209bc09b405f80560bec395887118862ecc02f91c7104a098416e80b883bb01b43b38c3f04ea328a0bac35f08a5045618c939881b3152c4414031932e25c44808d4e805700ac0ee803110ae365c528875f02ea04548618dd906f900fe6508744806300fc22b802b03ba06240188301010e00fc2188541030e00042e280d906b2265c4b88b7b08f200fc26990c3056e082629d823281b3077401f843108da00ac0c487f5010e082406c83e7085e0e6c180854108de004c0cf858b0ad61ca2018c27d218607740158827007e3164269853b056e08cc2cb8030856f00ac32393b4851b125c4ae427d80561e5c06a40d98fea216406c820883c318ac14641dd80561fd401f8cb708ad05062578afe816347ec1e58313016230fc97b816903b900ae0158115807e115a031cad315d2018c65e86c31539009e04c895c804b1a0c3a981fb0d51008e0138023004a43cc4f340b18ff20f2c40f40ada17e40d204fd0d32069018e5618ab11c7e0fb415b93a4809f2b9c5618a9d0dfe27c2015c1150a5600fc218841b08da11bc4378001024e00ac3af90c3103a10bc2b387cd0f4e1504027835900161a2489f800d050622e423c863b1202263463380b11db21062027c03f086221bc3af8127103a1e9c2a088250732430c217846d08de3e9c13e81f108323734480891912624ef40278e0506f61a44347812d04e61d041fc8639112100ae08a803f0862106c2e2802b0016430c093886f0a7e2254006402b822a061c2e2841b0a5600fc218846d0d8e430c2b3842f0a7e25744cb87c311aa243c4808921126605043d48419073633a404f8ed9143235241bd802b015a09dc03188ca828314fc2b3842f08de18dc00685950eee1de418782730e7e05042e085e702560caa08ac03f254a078408a90c316ee1d7c437803f0a761c7417187bb0ede098417082d1163a00444e8852511321a642828da283c3045401f81e084fb09f436d41e18ebe21bc269853b05c6078482e8df51825045601f8115254905b64d28ba50c6e2f6a08ac03f022a430c5bb819102da165c6c082ad8d062b9a0b6c5ff0f4e14ec4378821103a30fc0b6867c8243050c32285d0822b1ea48618b77022a04848e68bf70fc904868618b77022a00fc090882b1396224c2cb85c282431cac29d886f0ede1ec461f93d509a5045665b87cd0f8a1bac29d886f0e22214c00887d1007e048426981b70cfa37d440b88150f760a9c973833b022a13146c88cae824332dc3e687c50dd614ec437871110a60044269804906ae06dca158df502410a8e2159129084d08a69ef842a84074a9420d41bb8a5620aa0cac637032906063228010828f00cc3b5410fa76203ac82c410187c608a206cc7df22ee1e240c0403f807e03643af81ba81bb169c5414099860a0372027c12b07d500fe101810106b2013c01f818908da026421780d9030e18d423c81870d0210bc23687f5010e215c65f810f1a4230fc6e8816d093a151c0a380f10025040601f809901b20402061c499018500a601481c682d724ec4d341018fbe1fd442b8bd91a62324c92b40998da200fe0278203007e05ac3028098807f036401f804f01b204047b9802d083211b429e85c52371040606c803f0406171402784190202151c06c817d237211b2080c0d908e2181408083648407036401641018ff230442bd83cf01c604020cbc713046e187a0b5c46d0836106421785c50606065a06cc60f009e05ac43790c3135614ec33e81bd036e30fc7868be904063da41ef8dd905460ab4242899f1d761edc06c8c51252d0d566558d808387072415c416b8c1e21bc29d904d0cfa05ac0b6901d0af5013e02787e90c2e0b5c0e14349950649cc54a433985722a520e1c1c3093902662a880990af5070e02787e90c2e0f741ed848f065e14d42448551209a006c40d84ff09be147404681c31c3104964b986ae80cf1f5c09280de809f013c0728339005a019a027c04f0672127201bc0371d4a174219cc60f0af61f3c65b4101987e208a04cc7a70aa2040404c8578809f013c03343378f8216fa14dc413003105fe5828ad709ee05fa12cc259113907a626c829a83bf12240354171996e07a428a8cb6824b0d0419e820706d9019e03392270835019e033860f10de32dc3e78ce52162)) (q (ReplayFast.packedGroup 6 0x8c012805100a62b7c358800f0e2618dc2cf8a93009208140f98db3091e03c45f9806a80a7003c01180fb04a9008e007802500a2008c5858b0d1546029c05492b7005a003c5858ad9166a26f444989b7174a168c4e18899126224142ad86590a8e18dc2cf805301de17a4265901480a7014c0fc82e51d8e0cb42168307036222fc06940ef801e1f9456c8b0b13fe151c31b80ef0bd60d8c2dd824d029e10b2077c9ff032a0592054c0a90dee00b400780ef161502a60078b0b047e17642ef81e115f9029e00780811615008e01280230cba003c58c909f1555008e01280510046029c05486f70dfe278c016865901de2a6c1d88b35137a26dc4e18dc7120a2e9449888990b46055c46788f702e20aec0a880550362042c50b4171851607fc1d691b1209e03148ec86ac82af065454d415191ee059415d85eb029e151c31b85ba81df07842ec91b1100e0be44db8e0b174a1dbc81a40a98ab61f9411f89a70bbe307c84086f2814f003c0b880238102003c011802500a2156c505865f1552424c56f87e504c6269c4d289af06de307c6108959174a25b42d180a70ea609a405481ad039218b418a8660814f015427484eb09ca1aac87987bd0d0e1a1485685bf1196029c42f40a9801e1f944d28ba50b4626c444c89a712b2308460f8a0b01de09a41d7907b1a960c9435580a902a2055c3e08305066e109c2dd845d07ea18e45254269801e168c5058165114e3f9451740ef801e282c0e480ee80470094028826f0102003c3f289a7183e3084011841f21260c0413480f506c109be00780810cbd09a63a6822590f61c440f0853b1f8646c20f9c711214507260af8161065903be1a385f8804b009402880ef097e3c3c0e1c53b0aa21c4c0248205098a123c9a7806a82f72cdc3a2828f116103be0078025157e2adc4f38abd03e62abc0e480ef0386272c4e489d112222f4c4ac898b113227940268de111ea23fc403800f157a17ac4f385e9048205941228cab0066229c3bc863b05460d540bd8547061a0c2c21b40338e8a1d0c82d84d1006642a20e1c1c3157d07ce01280fb1e1d020e841806f0081010e0df8042804b003c55b8a972072269459d89a717a6307c37f8abf13ce2af4028855b044a009455791d3010208fc4048de11956020c0f34025801e089455b8a972072269c5e98c1f0dfe279c55e841f01de08fc404816103e603d455a85ef004907ce0078abd156e40e44d38bd310121bfc11f8c1f13ce01442ad81f2844b2adc54b9039134a2e9455f81c3001e2adc54b86ff157a03bc11f85d903c20a4a0f9c65903e506a62d787488107003c55e87e5134e2f4c4f28e6f13ce08fc2f8816503ca26945d285711316307c74e80830352229c1fa841083e732ac0f34025804a22c20f3c1610d5234e414c888a83c31c4489a931f009641742648e0b05e600420eec53b205907562e28d4081bb03744d34171a8661d9207dc0fb04f50146028845681df003c2d68abc8187003c0f9405180a203bc0c383590d0210c40b880c303aa003c20c846508da149c0ee8327051224042ae899683bb15ac2b0846283ab03bc0288359030e1bec23c819109a505d61938c3d101d030e00781710a7603bc028818706b21a04218841908ca05d423d855f0ada15a44ae899712fa26dc4808cc9065211b40fe84790082030c2224175801e05c402880ef030e0d64218841909a605d423c81f3032303ec4ec41758d0207f47ee8bad12e215844cb40fb85f60d7407d417181de0a8209bc5f308fd033e1dc85f5019e0a22093c3b703fe3aaa08ccd171a0e2e44162888e81df165c558805115ce2ba400786f915da27cc32c82cc81bb2f4c01840d1801e19a205cc68116b6289a028c05f00a10256007841b08ca11bc04a405180a2106c218841909a614fc0078301030e119423780010b8a24544cb846d12e226dc480887b226a176440783990a3611e40fe8e950d5902562958a2308d90146028805f90c61dfc388853b012e1ee43d892190556196a028c59715622bbc269800f15da2b9c4f982ad010234ac54e80490992046434c83b107e624542c18e2280870f0c0ba4031801e2b643608b0a80571e8c0a1811320be0422007c05f0056003c3af8050803b159c05c400f80be003c0b8805f001e00ac1e984d2801f003c015805f0c1e00740158bd70f9e183c6fc8873104a0f64197401d98c230fa007c01d030e17140ee8001086210642a0800f0062106a007c00f08f2017c01582811b520d62018c541001e11e4015805f024e00c4861842e806307f418193bd120235740ea401d83ba003c9c2900d012a034418086ff00be00ac341803115de27cc00e828118b23d0c574828d0f8608b40218bc7121e25f48a086d90eea0b0a068c189157d0256015805f10e6003c4138095153a14ec2d28a7f038244d40688a5d0c2a37d429b8c3f05f236843c6921b08a5025602f809515ce03748618ac881bb017c65e8b0701a2410204ac05f2186064402f80951abe00c45618cbd15d2034601581c110e644d429d87110aa637d42218fc2812b017c8618191104e1a0c9ed80310e5a337c543405f80be115c015809510e22fba04ac1dd012a11c422b802b00be0f541218364812b115c015805f07aa003c5eb8475012a1f449438a2101a203742d38a7e81bb18b406e8e9b1396249489e40d195fa) (ReplayFast.packedGroup 6 0x371c5e9826f208a39bc72c805702ca24e406e86ad0602266c02240ab804601440e98471083605f420c85c5030e11bc2ad82c910521ddc06c89bd120a0c046ff88b904f61dac2a4854b117a217c0fb89fd064a0ee42ce80aa81b3106c0be882903a611c420c846f1bfe052205dc02302fa106c2388419030e074c23785c5017626f44db8dc7174a440c164882903ee1ddc1808dff132e21442a480d88177061c20c81d316561714237826f1cde39640b28135139627246e380bb220504d60e981871cde1064595846f1cb204d40b2427d883201fc0e9427b914e39b437341359ca20524414882b0c6604d2032c003121e0f343658c46801f003c03240db801e036a13ac00f0c4508860078220807b003c01e416f801e05ba137c00f052909b6007937c84d3003c4354263801e268212ac00f0d6108e600794328457003c93b4227801e3fea102c00f09f107e6007931a83c3003c6f441d3801e11920e4c00f15bd07160078a928387003c57641ab801e2c420cac00f160506460078b1882a3003c3b640fb801e2c2a069c00f155101560078ace80632fe46db89c920b63882011c00f0046015455b8b0b0062021c7d68f030102034c56c8c6f1669034e02a803100463c0c7d68051001e021c58580810a8e22e44de80ad10ca1adc31881c1056a3e743d6876c815b003c5858e2d15f900c6007802300aa2c1c55b8b0b00a22c3406980fb15b242fc7818081006245ec4df89b71592263c5d28743015a2fe426385510bf61e8c15f410b888e042c90e40fb801e01545858b0d156e27fc01180fb217e3c0c05689c9004f02045e9898b108e0d3c4c987430bd2090426885af004d03ee06980550046014407d91cd03224f4207dc5fb10f62c3485f88951e91034e02a8b22817707dc069405580aa00b204fca291745015602a80510046062404f80870a8e1a0437c84a90311027e0078b110cb2156c4318081013e2b6c59a80fb137a224c3f286f70a7642dc90c892f0cf60bdc64c8011036e1ad204fc70f001e2c440408f03010e473455285471329015600781510176008c028809f00aa1be43f289a7183e2f4c6358195157e0acc57041958df21f944d382450cb2156c0ca86f90fca26945d289ad130220644d38f870d02307c5e9818d136222640e181ab07ee410c51982a283871be43408b5b103202e403e83b511fe49b49af41958de62aba02ac09f02a202ec011805115722c4c0ca892b00aa17ec29d8adb0d6a08cc32086750b96069490e40558046027c0a88b1315b62ae405d824500a20ec432c808100a906560118ab9214e2b6a0c6c75b10120a6435441718df21f944d28ba5135a26044d38171075617220b8cbd319861be43408b5b144e0ff4491416b90f6146c15a91e282af003c028853b008227640c884450b02148c6f489550955027e0a8808100463c0c32c80510ab6055c37c823f0fca269c4d28c1f17a62e946358b811a72202414c805b013e1bcc55f409f8df21bcc04f41578176008c0c886b482a3003c0118b110d021be458c8abd0fca26b44d28981174a20640078b1116321f944d28ba5135a26044d38a0b1ff618847a4882b031a0b3a078c7e5134a2e942798165076a172205dc0bb00461964028855b01f603c20a7c165082e23bc2e340fb81023c0c8e6831d1a56269c4f186f281e3020401191cd157e2ae454b8f830fca403c7a481c5134e26941158227183e2f4c4c58ba5238627744048b7510560dcc28440bb801e008c55491cd063a26b44c0800f16221a0458c8ffb19b1029e389877f0fbe1f9c8d082fb0f9a1ee47428bb880a71c4429d81e1044a46c415882ab0f7241740dc8962804700b402f8022804b1dfc4328c16804700b4028802300a600940e19338804b003c02880230bf6014c5868b19004a2aac0f080f115c1014e0538053004603ec016814f00a215442fd80ef20ba1c4c0e1853b02421904008823905e202ec656836904da12c4910414f80a24d8438981c30a762ddc09086270102388a090c5fb0aa219d467c85d10b9e1f343e28cff1ba615e207dc0fb001e4ba207dc023014e014400781c304a903be3d18120814f003c02980250d8e03bc4ff8b0b15b2029c59a89bd1386241444c83f3050d03c604091d081df014c011802d0cb20094028855b01de020407886ff15360ec41f98c4d1b7503c63f2823f134e307c5e99081166a41144048a9b1efa016a077c00f15be197c3f289a5174a2cec01289a7286621ac1808c09254e33a2029c02300a600b4041c0510bf6020a06ec1f70d42034e19086d312b9014e0168051004617ec0f04023804a008c0298b0d01a6003c58592b715b2151c31b80dd0fca003c58589ff048a1b1c381898511b63eb41f989151c46074c2e940d38046014c07d93d080a7003c011802500a61a0c180802d01a62b8463782b281a700941808683001e2c6404080a98a8e020c2ec915680a700b432c80a901a61f9437b805300460914012805102060ec40778055966a26f46e3890502e22cd44db8ba50b460ec44de89050872270c44c8931137e263c3418195119e23dc0a882bb00aa132c0d88b750e92042c3bc8777137227f41738089084503be04080528153014c011802d010202a44db8ba510f60bec02089d901061dbc82e8059105606e46dc40d3804a0c040b540a9900e17640414053801e)))) (q (q (ReplayFast.packedGroup 6 0x1ce01380230426357c06280270046084c00292a509a6041401182130e3a14ec32c80c700e60152063d36101b903160138023042644d4269407d800624ac1818ad313e62a1c1f6810a80e70c0c109853b035607240fc81c3073615040398427034a19d43138b9480e724b4494889311722e943f286c91b390056011821300aa2b2c4f58ac3158215043cf4005804e008c03e800503a611bc20c841b018e01cc062846d002a0e22063c0050832008c03e802703a610bc00189c91256243c20d869f07fa344c1c480c701b50016011807d004e001406280ee81e71f2437580f2818b03140db81430c8a02343d187070a761bbc3ca867518ae17f408484db0bae50b41f140f38f9238741f140cd8552054a062d05d0f461c1c349853b0dde03143e48f8d089a0424035879504b6190426d40c58d261bac0624073819a01cc0dc86450812050c01581a301fe0c62039c87b0e0e417403981bf01e501ce43d870720ba01cc079cc570f621ecc29c90d880e721ec30083c301e601ca062c7070d26087c1a2400580fa009c01180c50b3e165c54a800515dd03d62cf81c481df008c071c77309a5001678085510bf600142bd8e031e5a038c67d40dda6d2000c49589c90d320fb49d684271b3a1de460182e10ff61dbc87a9222818f14ec43d8f9d226a1914300810920ba052a03ec0bb00fa074c237841908360d6421880c7024611b206cc30119d501f605d92a50176357c05d80270046031c9c480cb0b2e19644f98ad300fa060c2698a9d0a761c7410482c700921904291825f0f2a121c035407d8762269c4d689a513622f4c6108981174a226459a8cc9132620fc88c8c1b09d601f444588ff02be056c19382bb060a0c1c37e8118818f02ec0638027019f134c066c87b1f3a070489a86410c8a04241758010818f02ec10180bb004e1964062841906b210c421780c703a6000c4e4892b074e0c0c237846d019e24341f68d9d0a32109c601877d05a5031e0e983a706060d64000853f0d123c740cf89bd019a20348a68388818b02ec01380230a761c7406280c70197165c0e140c79abe4d840119369000624ac4e484d30d320fb47e28d9d084a189c3b782e10f2a484a062c0d1004603146af800326d1031643d853b1392134c7ce91350c4e1804084882918ae1dbc80f40c39596060c54c40bb804e02ae1098022804f115c0118773004d02a65388a7e80a3014454e40a78002002c29589768107070c0018ac2804f009c22b40658b42070a013c023005a074c237841908360d64013847900ca11b411684f480cb00b40118419004e03d421784710836074c000800b1a7a0192013c24506b211c420d846f03a61a7c041836f02fa00040058bfb0d1227245e98e5902ba264c01381e511de26143828030804f39640ae8026810710bc0e9800b079901961ad871d092615443d18e831e8a1f5434a8e93028a284c10c83c10729014637e903e805306ac1158bf8804f264c0b240238156009c02f802303a6019429380270126171420c83010156218c043818708de01441ac808308f2029c37b853b216e4864339867b125e176414582f70f7232643b78011005206dc1c440a78046074c0328527004e024c2e28419060202ac043818700a2029c21781a70f92151c6b5900a814f008c0e980650a4e009c04985c508320c04043818700a2151c0ea900b033e26dc23d80c51a3a1602032c023004e02ac431805101520d6405380648153008c01380930b8a1064055818701060256387847881070c0404381fd0df6151c7cc4027804e008c20c81d30106149c23781d3083611b42958301052e00042e288b91b76163c71140838156008c20c81d300a2019404083010b8a02a4041406590f6014a014c80d02ea26f44df80c7019624144c783250b222dd2013c02306b200a420d8419030e074c2378301004e11b429584f50ba61b2c352882b12062cd2013c02303a6106420d802906b2019421780ab030e1bec23c868108de21ec020876f01ba009c148402981b2008c0e9852708da106c05586590832061c23780510ab602ec363852b012a0c0427a8a17052e174c6e3891103ee08ec00085c50d4e1bcc48a892b08be00a205dc0230836036423781d3030e1064236852701de008c1ac81d30a4e11b405586590832061c23780510ab6000400580c3024e3aac3798b7302de07dc495897d13920b5405d40ef8606000c1f6892b139220b4211882b0ba6146428882bd03fa07fc12e4083810602aa06ec7a300a217ec841902113b2055c0df8641090a123c035835f02290366011841b00a2156c011841908de02ac32c818703a61bcc4e4890f0002049c2e280d90c6e151c15c903505921dbc005877704fa10bc09a847903fa38a47558f9912e20ee418283071262105c45240d9815621ec028855b004610642378659030e074c37989c9121e239c00081270b8a107c2a885fb01b2037421780ef20ba04d423c81fd1c523aac4b88b4d16de26fc665805b09c61d0c3a487790eee26546ff85490a960ba480b85da826b02ac43d8023083201440b582fb0e26305c1c48e4702a22e5c8f182a507ce42cc10e40dd90f6225413e40d986b222545fc40ab804611c40e980ab010e177c20c80010b8a0c0411e40bb8a122fe2055c0bb004611c420c818703a611bc028855b0002171405589cb1392) (q (ReplayFast.packedGroup 6 0x2ddc0028ac106122cfc54d84b31e2d01f601189eb274e030c54c89ad00fa1bf44c087570eaa49140784063804627ac56180c3153217942a089a7134a224c37e935f047e25345d283b3076a40cc2d1911901e2156436784e9119a04a40974023800600a4002802300c62c4c5688aef16ee0c2459f8aab0b4a05cc54a406380464e240148023000a026437e84d3013e165c031409f80062b0c54c85a502e62a0a04cc7e5134a2e944d6898100524a5404ac5891a2d008e011800480ff2b2c56d9355023e2bfa02ec213005900a60018005005a084c01a84d2802b00d40014005805200140d58055032203ec0e486f90fca26945d28094800b00a40028b1315a203545864005800600a40028b07249a2eac8e685970d6e143c2b28ae6800b00a40028a0315962b6c9aa8015239a4e2400186570d6900561d087e51b5e02d44d389a500fe04c45e98ba51986445c15c87591115001601486810df21f944d389ad134a307c5e98981174a31ac0c6800526d2005405c80d900fe2b4a002c6f90fca26945d28681135a26044d38c1f17a606346358f8700ba05c4002874f013101fe1f6904280bb000c01486f90fca26945d28681135a26049f989a7183e2f4c0c68c6b1f0e2b0460d80f1017215441da935f0bb2036a014c05d01a2017407d81ab0df206443f289a5174a00a411390348053000c02e80fb03561be43f289a5005215442fd8ce501e900a60c88ba500510176001805d0b3e031a02ec06d00ba2c4c5078ad10d021be418487e5134e269460f8bd312ba2cec0c6809f045e1b4c46c91952205017602e938900ba1a0437c87e5134e26b44d28c1f17a6246c4c08ba518d606345ad80bb002a289c1d5807f10150176001805d0b3e031202ec00300ba00b437c87e5134e307c63581710fb64b7a02ec0030aa200b42fd8ce500ba00b42a885fb0cb21be43f289a7183e3e1c63580ab0006036e67292de81430284001405b80b6202206cc5f51f61035657086f907420b7a063c0351519031601a8a8e8177000c56185a5006a2a0a05ac3a10fca36bc4d389a51362410c2f98bd3174a22646618fc51b3a146439184248157020404cc6f90fca269c60f868117a606344d2823f1012470c1d5805b08fa05942b181ae812b089c6ce40838006084410391b103bd01fe0aa8e0480e7226c001406d863e000a011c2570059005631f8f56800b2f4c7d990bb0171000e00280230006005401d8516802b00540e980030a4e001400081890602021c1ac86890a8e043200ac003000a008c016801500771dfc43180d50a7602d404b9078802b00b4011806d002a134c00280870312000c00a8073005a008c01d81a70f8e01fa039c6990762151c1808073134e2f4c76e8eb315d101fe7c6853b10c608cc2398647037a19ea01dc02d0a760054002886300060624043803b0466191ca01403ba6c200ec4d380c3060601ce9c486890306129c54e403b97a63acc01d4003800a0624011807f03a60c040418095096a1aec21782230006243c039834b01ee0e2204ac0870a8e0c041ac8edd121e009c1c480d90129020e28b808703a611c42ef800106020d64344823c80e7468434991c500e501fe0168005002a009c26940738382219429d91351f5201643458452804f0704432853b226a3e747d480590c8e486487b8a38802b02ac01640058176080c01380bb000a00540e9841908da10c42958c9c802b009c05d8015000a032c36380230d3e165c2a38ab115a627cc03983010c6e13d448a83f3120a30240ec8f35048d009e01380bb0405009e05d802709a501462cc8430804f001405d8547002a009c0288419086200040e983010c6e179480a826b0e7635ea028c0d1038221ec8418f9d0bb2189c2cb854715620c0402889c9206a1dbc0ee874d17c64052028cbd312b2347c4ae403b81062ac200ac00500a2074c20c841b002a11b4293835908de074c000800b0d122cd44df89b7131e2e94a0f8f0b0e86168c5fc8b91058213442d5876b013216d200ac051002a001401380230176134c38e853b0a8e21ec1ac841b083244d47ce803b0812066c000800b04c21a243d88059018900ee7ce91350e3a14ec2a3841b0c6e21ec1ac85a90002002c01d85210d12315c02c84bb02d211ec03f89c910620f9c062c38d04e20c0401f407f83a610c42f2894d17a617742b78323101901f634489a7134a2f4c4c58ba5100e1d0c2d58bf880a3014400280270046084c6af8213254a084c06882132712084c34c85970426151c4f9879e80e72b4c4f98a3680a3009c011805100f901b610980d080a3009c011801504264e24109859701da014200ac06d004e008c03e8015004e008c10980ca802b00540398005004e01fc557802304262ac42f28f8326d501fe00a8073000a009c00189c90046084c31b8fc50d3100560398005004e00545564073804e008c039807d84264a92039c02700e602ac6af407380e6009c011807d042603440dc887b0a7619ec313807e80fb02ac9b4407380e601b62178023004e001420c81d3074e0c0c1ac841b042610c42f28001001601b434485b480e7009c011821301a2009c01182131abe009c0118213254a009c01182130e3a14ec03985d9000a1964062936900fa031a062c2130e3a21ec2698f9d0c4e16a401d874d100e26dc5d28bf9266501f608285a500f9) (ReplayFast.packedGroup 6 0x445c8b480c6806f019c2698005005a00d405a806716ee14ec3888037017e020402780a2817f000c349940a81472ddc0408699017e4da42ec8daf005e19741708d3712ed00de001802d000a041401a80b500ce2ddc29d86590e22030c3498f8d1b32380c377806b041e053405180370a8e03542ec869926d2035c1d083092026127c8ab812b0d1e1a440d886630339035e34c936907420c245f289bd136e22e448c8fb481ab000c0de80d70cea035417e87b520ba4604099811d066605da06ac08f011616a201bc1090f2a0f8c09d86450c8200dc82e80110f8a3562061cb770102030c027c04f083a08fc4db8bf50cb9030e0408109017f001434c80bf0cea06dc82e87b505c200bc9b440bf8c8a41743da82e1005e0cc205ac067005a001438880b509a602e6001853b0d860d5c024942b098a13ec0a840b580ce00b400284d30163000c29d871106ae012416391790992129405880d70ed1019e0018035005a14ec00287110ee643ac18b80b500ce078405c804b06da07cc24780bf02a102e600180b9055e0ac48a440b9800646c416b806a80cf000c002802d006a02d405d82750ee6020429d871121d60c5c5bb80a500960db40f989090de2123c05c87b50dca1f642ba8067073220242cf89b7150a2e941a440b9800614ec38890eb062e02e400187112362030c35140a5800614ec38890eb062e1dcc06287b50ede41740db80d901aa176405240d58006028433a820b0c4e03548a440d9800606dc8d882d70cea01ac313819b04fe03561cc88091c46031e4de8b0d11261c5a062c00301ca14ec38890eb062e4b9c8d8920b01870bf405087c90a5102ee001853b0e2243ac18b85510bf642c40508ce50af20cbc105836d0242123c26090db0c8a0aa48c840b985520a9c26040b580060014016853b0e2243ac18b8773006a2ddc3598081015602d42cf8338816f000c29d871121d60c5c050869b046e065c16d87c9070215e435184b1124d02d601a80050e2227245e992df222e040a058d05d0b0e0042055c0030a761c4487583170d6615442fd81210af642c405086452272020c197823720ba07bc17b82a50221013e13185e5009e2bba052c23f12ee1972037c53b2042413433e81b30b5100d60018005005a00d443d803909a5019617980b680b31c4482e83bd1c16078417982f900d6004427d8e2480a7000c020806f140900e6001805304ce2762011c003092603947de858101be0e1402c8234800b008c0d5806501a600e40e480050d120154729808680cb008c01c81c903560014344805500ca088418481c519be021a032c0030d860194002809f80060d5c431853b0e560b1c02490b7098a119ca159219125e47ba032c0650072008c1024065804609b40118003032a03f40324039804600e407a80030fb6034201cc0230053005413640238052000c0118039013300b4361821300ff4e2437e900c805300a4016407da46a000a01cc03900460014043802d042601f45658adb15d217946d7407d800a021c2a387e5134e3b741849368807300b400a80298046084c2694023800a0204011802910c600e437b91cd0a76377c90c807d0df22b2c56d91170742270c44c867b034a4dd4213407d8a76218c0408ac915b2445c1d089c3113219ec0d28833084d00e6011808100722b2c56d8bd50fc900e66428039000a008c040808717a601f40ac8ac280fb08fc88b8262807301f418e8003004601f401c836d134e269459d80051e06021c2a3895d05fe01fc44d93f8807301f418e8003134e0014011807d1e06021c01c854712ba0c2403fc00317a6307c0408ac9170233dc0f88399098101f60028081004600a4431853b216e486451690208053000c00280870052473403e86f915fe16842d38ae90f562a3a03ec00315fa168489e87ab15cd00a604087e5047e269c2ef8bd315ae01d45634023804600a42698027000900a600180b10047001401180292399008e001800500460204043807d0fb61ad203ec62915fd018e0018b3121620cbc1e888650c620abc29d8b5d00c6103487b9219094610cc0f1406380062cc4858832f07a2219431882ab08a614ec2bc84c50cce1e3c0b340298e1e00b2011c00300da107c0028f030102021c03191cd063a1c544d389a50bbe17a42f58c1f17a62cec635880900460ea412088dd00fa00a43ed821b170246545a5407d93160dc41b981a912b9018e001800500c61be438780352279018e00182fb06a20014432841f1e06020404387e5047e269c2f485eb183e2f4c63588090732113c1f390f70a02008c18480a48053307c6358afd04b20502011c06d1592063445840058006008c014800500c6070c10285a50d860712031c003004606440148055000a08142598227038a2c7487189ca8047000c0118029000a018c5898ad115c20e845bb8309167e2aac34484a715de12cc54a8bd104262c12031c023005200140318acb15b601fc1d0830904262ba42f28eb3094e4dac4db89190e7a3a62031c02916ee008c03e809900c60e845d489b712523acc88b8be513e64be488785eb061227241768ee680c70014014802316ee01f404c8063048a027a04ccac115a60c242a08ee680fb000c0148b77000a026403e89d50fca1bdc5d489b7222e2f943a685d906fe094c30d407d80060264002807d09664b7a04cc0030052))) (q (q (ReplayFast.packedGroup 6 0xa048c091002a1ad499c87e5134a18dc8d4409182d215447818081002a024435b416182c205a600a84d282c305840438081048a005478187e5047e269c4d28c1f17a6262c35b81238bd617a4354818d024607440e781a9132d058607d8081048a3c0c2ad87e5047e269c4d28c1f17a62e94635880902c205ac69c818d0d52048c0e8899702d219642a381e682d72c1c9ee8b0c82d300543f289a7183e31ac5e9823f1e0605fc2f7913d000f08fc40481610ab606340b786a90482001c09140fb800a0344058816d01ae03ec095832f00590576301815c812308fc3f285d9134e02442bc40fd8c6e498a04ec6030c0e0434065806a80ab035c3d185510fb10056002809d00aa1ff400a802d10c603860d387c70a7605ac7c68c57020603840de814d0cfa05a407e406d80da05ea0b7c06d053d000e1888002821f043c001416d85ea000a0b5c1cd0005046e08d800282cf166c001415f84ca000a0aec4890005056e3f8800282b3178c00141579076000a0aac7db000502f605e800282a744e400141518f96000a0a6c2350005052e3f980028293090c00141438d66000a0a0c70b000504fe0c28002827b1354001413b886a000a09cce0d000504d65e48002810b02140014133862e000a098d0b1000504be8608002825b27e4001412b9aa6000a094c6e90005049e3258002824701b4393412180da22c208fca050005047625c80028233142c0014115a722000a088cce5000504369608002821713040014109a10e000a083d2390005040e86f800281ff438400140fda0b2000a07dcec9000503ce70b800281cf039c00140e581ca000a070c0e1000503c619d800281df0cd400140ed80da080206fc341000503761a1800281b70cf400140d9867e000a06bc313000503561e3800281a70f2400140d1877e000a066c3d10005032e10b8002818f082c00140c5841e000a061c215000502d6103800281630d4400140af86ae000a052c353000502760028055005a01fc0688055104e0014016807f18b212d4043809d014747340408f03063a1c544d389ad0bca17a42f58c1f12ba260454e8ae715d2456c8818ea3061a30e422d8896813b015404f802c80ff000c0d387c910c61ff418980e519ca482c8dd84b925ce45dc4218bea80ab01fc02a8023019502661f98ad280fb000c1ab821503d601f203fc00300aa0054002836f0d86008c016853b0132027403f8a0f15562b845778b13045a15042f286fd03064d7c11f89a7135a0ed44ac89811dba30dc0c58731015d01fe001800500aa00b429d809d00461b0c03f80a2813b000c38e86c306261a4c05f86ef1f1a437c03580e1046a04e427e91cb014a027467091010f9e1fb204ec0030d263e3486f871d017e02743e29100814b000c86f83131bfa3e1404e40a38132015400a80230fca269c4d28bd3174a198c05190fb1d661a6414e83f30b46075a051d08515a5026602a8023254a000c051800500aa0264030c69300c1028e001800500aa00b43d1853b0d86005438e83130fca26944d88ba51132028c02a8023002a1a62051c3f3181220ac313876f0f2a315c3da82e1019a10941cc82ca80c3000c3d1871d1f1a502c86f806b027a038411a910080ab0184065801500c203ec02a80d3207226945d28191000a025c13482b880cf000c2fd855119c9018602a806700c2028c32e8aef0bca0942051c015014a0204051823e814b17941318a9d15ce40e41f98bf680c3015400a8067000a018418e80b1134e2c345558b13183e2f4c878800301ca0b5c2c092c108f62eba030c00301ca015400a802d0a7600141898711018a43ac03091b10c1a46ec96087b50f76082c040905d0ce21994052813f23020f9c0d140618006039418982d719ca07b486f92c10f921f3c6448060816305b418e4067800a025c0168055254a001404b80a300ce0942051c597153a1bfc57340678bb2001404b80150d320fcc29d86590fca269c4d289b1183e2e9444c8c090c4e19d40d28427100a165c033409780061e8c072855119ca15f43038603090a01ac960820b028a1c9202ac003000a0c4c01686b300aa4a94001800506261acc395853b009213141638467195e000c3958357009250ac9ea806b0a76131427d82c708ce013c00283130d66005434c8ead020e1f9433a83f30f6a26c40d282e1270d019e84e8ae7055a079a02ac003009e001418986b30b2e2ba437c8ae6809f1c4c05c80b0805f1eac00140298c82060200dc5fb0aa2000c4ec80a107f6006c2fb4005805e013c01780050052017c12a4029805e00a4027c0050ee60342014c04f005e064401481f900aa0c2411c8d80809f00bc065802f0052001412a8037815602ea014c02f0196000c0178191000a00a41338037007321ec01c4037805e03ec0699039134a2e9402a8c7b032900a601780050052276411240258006099c012403580060f8c1038dee805f0014388802d0a7600d4017877f10c600ec04b81dd0f7248641b382ab082a064c6599236805f019c26980370e9a019c01a8b77009e151c00286c70d324da488b8309005e404c4de89b7132e04b448888930d1e1a443318ed51c221f9412581c6809f00b429d803500ce02d40028711006e1d34027869318ae1e54313864501e61a649b491690f25013e34c9369009e445c4de89110b16342a027c69926d2) (ReplayFast.packedGroup 6 0x1a0420d803508620004005803f08f21bec9ad869d026e00b400b834f137a354404a402d800e00542fa8049063623d40168030807f00d401f84d28093001c00a85f30bea079201fc005001211b400e80350836002c39584570a76035c0578209058e012432180b90a5606ec04686410a46119c65787b513a243bc08082e11132069405a8429073203c201ac005000e00542ad800908da0d640c38681083600d432c8001001614ac0dd8977146a27242718bd313ca016a01ac01d012e1272016c63f0c7a214200ec005001211b4217801b800a001c20d8001001645ea004c005030e106c1ac8009003621ec00e802d08f21bec01a84310c6e002c03d800508f2034405281c108a20f9c6e58dbc806b00140038359030e002400d801d005a11e437d836f0d02106c0aa83890a8e08b4000800b1b7a2f1c4be89830616307c4c589171d721d147858a01080a0222016c00501a221ec08f851b037e0e2402880b101a204ac048401d800a00b423c8009003a10c42a0842f06b2061c340841b07fa08b467a402d800a002400e843100360d6420d8637000a15040c38681138a003200ec005085e006c0048359030e1a0420d8155003a0e2200fc56707fa41ba00dc007000a00240c3841b08e2177c3168017800a001c20d800b1af100260028007002a0d640c386810836005c00d8431005a1e8c000800b006a11e437d8dbd12fa260460f898b003e27349db8ea30e861d140fa847d04e200240a8894307ce138441840358f46034406b887b01620bec08f851b02b63e7c0df803506be00a439589d91312043c2e685fd025100b6002841b085e159c0168479000a0d6411681870df60ff40058de4805b001420d842f07fa159c00d843106b2061c34082450002002c78e853f131a272c141803f22e61d0c4b8827304f209dc31e8a1b11b624fc07690750d59006e002801710f6061c20d835902aa0e2400d87a300e6000400584790df608b46de897d1306262c48b941f140209c41f381508037001400b8155071217ec43d841b06b210bc2b38895096e272c4888ceb003611e200bc005000e106c2388017005a10c42f680e90f460344002800701ae0d64000800b069e2e444df83e7131e29541c7402d800a11c420f818708360d6401684790df636f46a889cb000a00540038187137a39bc4c683590d020004005834f04de17c4036402d802e035c05e815d0259005e0028567085e11c420d835902be11e40028007002a061c37d8231045a0ff45a48cf3121e24443bd8c1f17a6272c75c8e6f1f6642ec3664015800a11ba003c1d3000b00542698055000e005402580170dee001406b806906da00b429d81f321d6123c08180ff01b6039c2ba8085018e0cba034c121002d0156002801700aa12d4016405d9836229a02ac16900aa005c00386f7000a035c016853b21d6017403486112362020c06f8153010a08dc9e1406980ba001c37b80170a7643ac07d8015000a035c05080b70d3602d411b878100dd017607d8017002a001408180d501a6123c3c3860d0106160403c80b701de08dc3ce921e80ab03ec00b80ab0059010e7098098802f0054269805d002d00862a8809c8033039c09d8c57025d005e00380150d6e1be435a4007815a00542698017000a001c05d8019000e00140818495073200849af87d30276340a00cc005000e015400a836d00d21ff404380d702ce042c07380c500322c6c14d80b280331ff404380d7071e0e4414280b301160062010c007000a3e340814017800a01543fe840b02a204d40688007002a035c432801701d6053406f811d1bf6268c427808f05e64c34177866b0086315c98a401780aa219400287fd0816054409a8087000e005404c8163031e384c62b80170032055c0108285010a047204cc0d101ae114c98682f91ade268c06f80e71d7d0156003801501c6165c05487e5134a2e9404c80a9000e005400280bb06da01a499c835b0fca26945d28007000a2f6c313802d0c6e46c43d1855100aa3a0c34a810080d301a406580fe81332bbc04c92f88177030c38f811b036a315c073810c8153001c00280f30fca167c054409d813a15fa054c9ad1302005454a80a9151d001e00380ad802a03d2048c16d065d01ce06885510bf602ec3d180bd02b605140f4835e800f001c0438091002a001406b84b5116602043f289a7134a08fc60f8bd3131602b4039868306da0914091402b881200aa05dc7a301ae3a0401485d0800f005426980c1017602040b08015000e1f944d38bd310120e644d28ba5183e012c048800501ae07cc23d8ea7021603f40f881248177058400380910176030600280d702c2005400387e5134e0db4039850e800f02040b080910182001c3898015000a035c29d87e521d608fc4d385d917a602dc05088090f0202d411b869b073201be03784df01be4f0c3c880e7065e01ac2ba84fe818302440b080ab000f091404081610fca269c60f8bd3213a03040038b0c818302043f289a7183e42744d28ba517a60304003c23f1d3a1a0c273800682c300542698091024300e401640a381d6054464480de8123024404381610242151c0514121812202040b08015000a0c744d38bd310120e6460f8c6b010e1c542f585e91e06035c090810b03e21aa435b412181022024002801506de107c090818d0d6d000e2bb8085257e)) (q (ReplayFast.packedGroup 6 0x1504006846d0016003c25a8012801f00140038009001a0044218841b0a56020416c400d800a002c43d8009086200442a0800309a602940e090830e223e7402f800f0c4e106c2e28cb3077a07740d0876f08a203440064011802200242694011800e00140048087020a002c32c80110006013c23c8081000a001c00a85c50a5610c429f846d0836061c00b847d0ad225dc8bf91570ef21ddc31f8146802f001400385c50a5611b420d8187002e0d3c8bf89bd0b1639a200bc005000e0054295846d086217cc2fa80170d4e1ab412481fb049a01240b288d10032272c4e88911113208a41a64019800a11b420d805d0375005e00280070a5611b420d897112f22e9444c81bb1806306c7a5877900922142009c5c5085e159c83b8074802300140088389001210c429f800b010e106c00187110b8a004c025813900b200ac00f842e8027002c001805300822764066905d1966044a008c00b014a14ec7ce913508aa00a2005c4570013000c3b9800500261714001808700120e24005846d002212d42178567022d004e00a8007000a00241c4818700061b1c20d800b08da004c2958017039618dc2a380f7210a272c4e4891117da262c3889113069a164c1868223093212049ff861e802f001400a800b002611b420d80090712000c36386370a8e03dc84289cb139224445f689590142444c2c985d9061a0c2c91e40138016004401b80028017002c008c0090939002e01c80028013001400a8007001211b4005808700021714008807f08e2177c71689b7138624c444c802f08f208f401e830d0616133c2688883041a3d2c20b83b5035a127a008c00b0006017c003800500161714000808708e2177c2b3823c801700140038015001211b40c3841b001611e4008806700260dbc2959085139627244888bd31316474c4f2804d11ea00042e2834f1b0217ac2f4830d048205940a7803300ee229a009c0050022019c004841b08da061c21783ed0ace35fa008c007000a106c004846d08e200442ef862d012645fa008c097000e0014004841b08da10bc1f683a1010205f4711400b800a001c09e800b00ce050c08880010b8a0bfc2ec823c801700bc004c00501ca061c0018155022a029400487df0efe00942e28479024e004400586f70dda026c7b280d8801300140038115085e106c1fe8155001205f47118399029100260028092800700642698005002600240438547002e218c001846d06b2006c23c913f085e1ff4070401b800a001c00c843100260d64344800100fa1c7c06180af05fe056406e8f1d0732011a00cc0190027001400480170006061c009801b013e134a00dc007000a005404384310bca151c23683590d12000423c86fb045a006c4de8dc71222354445c8e9d280e2e2c36c830d061611f407c888f07e20d3200dc807000d004e0028009010e151c001846d06b21a2400d838901ee004c21780170012069c3e487fd01ae218c001853b003a0e048d881030dc648647b5867b082633e482f401d8012005c43180030a7604c4826401b800a001c00480870a8e005c001846d06b21a24000807f0506093c21789b7027a0e8440685d9022100661098017802e12740118456802f115c0038015000a0024000808706b211c42ef8003100e26fc4c78f0b138225b44db8931137a35440c3846d0d1205f401e823d0b3a132c268830b061a0e24441802f0a0e11e437d92448007001400488650006006410980170ace1ff409f80d1026a102c0a880eb029a04746fd80650509005e00283590006052c23c80190012021c10985dd004e243c00b401988ae00140048003029611e443283590032159c3fe813f026a102c02181508033021c00285471dba243c011801799d60e22008c2ef0f31000e002835900121a2404385470022000c013870f071211e407b822d002e035c3fe80d1026a102c0514017800a10bc2b38fdf14e9000e00280090022021c2a3818710ca0d6434480011662055400b847900961bec29d86310262018c1fd832f08f6121408485bd054a0abc8058133023210f407880030acd005e004870f00230014004818706b21a240af84790df6002c09f849c8017001c002808708e2177c2a380010ace22e47cc896103f607d462e80710079002600280070012006400d84310bca029c20d40098012006c00b80d700161d843b1810709a5002e003800508360064000800b1a7a11c4004887b00360b8c1be826105e6004429280c88037001c002802d0032002420d80011a7a084c2384019800a106c1ac80170f460064218853f003600040058005000e0054344846d0862035c1b7841b0a5606ec4bb8ee7139217cc2fa830b17a6262c404874507320ecc138816502f2066200dc0050032005c20d8359005a0004002868901a21e8c00e80cf08e1006600b80090e3a124c00c8020802f00142178017003611b2016c0050016106a00ec005000e035c21885ed19fa25dc4df83e7131e45f200bc0050012052c23c8359045a106c217856707fa0ffa004c005000e106c0c3802d0c6e002421885e5002d00260028007002a106c01686370a8e00741b7800908da0d640c386810ab60004005801717f22e542f585e9139627246e38bd31316279402687450e86015c46f88f503b6134449c8031008a1bec07686ac805b0014003801d06de00242368359030e) (ReplayFast.packedGroup 2 0xc006800f001600ec0038005001e002421880110836000429582d88023003400180e3000e001400680030e0e02fc3498f8d00d6002c29d841b001e11b40308795085e189c0009168801f003400480030282134a006c007000a002421880030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h44 h53 h58 h59 h61 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3155 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3926,Z866,Z866⟩,Z1550,Z2359⟩,⟨⟨(R u71 Z302 71),Z3318,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,(R Z1715 u36 36),(R u57 Z2490 57)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3563,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4144,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1958,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R (R Z2169 u108 108) u122 122),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3207 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3948,Z897,Z897⟩,Z1589,Z2379⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3353,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4040,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u36 36),Z2545⟩,⟨⟨(R Z578 u108 108),Z3596,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1274,(R u71 Z2002 71),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R u44 Z2235 44),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3252,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z3974,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1626,Z2410⟩,⟨⟨(R u65 Z412 65),Z3415,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z4077,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R u100 Z1849 100) u108 108),(R Z2591 u122 122)⟩,⟨⟨Z619,Z3668,Z619,Z619⟩,(R Z1320 u122 122),(R u57 Z2070 57),(R u53 Z2719 53)⟩,⟨⟨Z784,Z3878,Z784,Z784⟩,Z1509,(R Z2302 u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3297,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3994,Z988,Z988⟩,(R u1 Z1653 1),(R Z2459 u64 64)⟩,⟨⟨Z459,Z3498,Z459,Z459⟩,⟨Z1163,Z4101,Z1163,Z1163⟩,(R u6 Z1912 6),Z2629⟩,⟨⟨(R u6 Z653 6),Z3737,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1420,(R u44 Z2121 44),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z824 65),Z3904,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2333,(R (R Z3050 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3934,Z875,Z875⟩,Z1563,Z2363⟩,⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4023,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1724,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u44 Z531 44),Z3569,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4150,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1973 7),Z2675⟩,⟨⟨(R u7 Z703 7),Z3801,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,(R u44 (R u43 Z2175 43) 44),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z3954,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1611 u64 64),(R u43 Z2383 43)⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R Z2563 u58 58)⟩,⟨⟨Z590,Z3614,Z590,Z590⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2034 u36 36) u56 56),(R u120 Z2691 120)⟩,⟨⟨Z749,Z3860,Z749,Z749⟩,Z1490,Z2276,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3258,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z955,Z3978,Z955,Z955⟩,Z1630,Z2418⟩,⟨⟨Z431,Z3443,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4083,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1857,Z2595⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 (R u43 Z2078 43) 57),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z791,Z3882,Z791,Z791⟩,Z1513,Z2311,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3301 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4000,Z1000,Z1000⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨Z468,Z3510,Z468,Z468⟩,⟨(R Z1187 u56 56),Z4117,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u6 Z1924 6),Z2640⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1424 u91 91),(R u44 Z2128 44),Z2796⟩,⟨⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1535 27),Z2337,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3184 u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3938,Z882,Z882⟩,Z1575,Z2368⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3331,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4029,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1731 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z559,Z3575,Z559,Z559⟩,⟨(R u57 Z1235 57),Z4156,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1978 7),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1477,(R u43 Z2185 43),(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3237 u59 59) u61 61),Z88,Z88⟩,⟨(R u27 Z916 27),Z3962,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1618,(R u43 Z2388 43)⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1829 100),Z2570⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1301,(R u120 (R u100 Z2043 100) 120),(R u53 Z2703 53)⟩,⟨⟨Z761,Z3864,Z761,Z761⟩,Z1494,Z2283,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3262,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u28 28),Z3982,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1636,(R Z2430 u107 107)⟩,⟨⟨Z442,Z3470,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u53 Z1869 53),Z2607⟩,⟨⟨(R u6 Z638 6),Z3716,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R u121 Z2096 121),(R u53 Z2759 53)⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2325,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z3305 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4004,Z1004,Z1004⟩,(R u65 Z1681 65),Z2477⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R u120 Z1196 120),Z4132,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1941 70),Z2644⟩,⟨⟨(R u70 Z676 70),Z3775,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,Z2148,(R u53 Z2817 53)⟩,⟨⟨Z845,Z3914,Z845,Z845⟩,(R u27 Z1540 27),Z2345,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3944,Z892,Z892⟩,(R Z1583 u91 91),Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4034,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R u121 Z2528 121)⟩,⟨⟨Z574,Z3589,Z574,Z574⟩,⟨(R u121 Z1260 121),Z4167,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1994 71),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u44 (R u43 Z2227 43) 44),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3966,Z931,Z931⟩,Z1622,Z2396⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1841 100),Z2583⟩,⟨⟨Z612,Z3641,Z612,Z612⟩,Z1312,(R u120 Z2051 120),(R u53 Z2710 53)⟩,⟨⟨Z775,Z3874,Z775,Z775⟩,Z1500,(R Z2297 u61 61),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3293,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3988,Z979,Z979⟩,Z1640,Z2435⟩,⟨⟨Z451,Z3488,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3722,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R u121 Z2109 121),Z2770⟩,⟨⟨(R u1 Z808 1),Z3900,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1523,Z2329,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3309,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u53 Z1022 53),Z4012,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1687,Z2485⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3546,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u120 Z1204 120),Z4138,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1949 70),Z2649⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,Z1442,(R (R Z2164 u108 108) u122 122),(R u53 Z2821 53)⟩,⟨⟨Z856,Z3922,Z856,Z856⟩,(R u27 Z1545 27),Z2355,(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3158,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z3927,Z868,Z868⟩,(R u27 Z1552 27),Z2360⟩,⟨⟨(R u71 Z303 71),Z3319,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,(R u100 Z1720 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3564,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u57 Z1223 57),Z4145,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u7 Z697 7),Z3792,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R u44 (R u43 Z2171 43) 44),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3209 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3951,Z898,Z898⟩,(R Z1608 u28 28),Z2380⟩,⟨⟨Z368,Z3355,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1773 100),Z2548⟩,⟨⟨(R Z579 u108 108),Z3598,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1275,(R u71 Z2003 71),Z2688⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1486,(R u44 Z2236 44),(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z141,Z3255,Z141,Z141⟩,⟨(R Z950 u91 91),Z3975,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1627,Z2411⟩,⟨⟨Z417,Z3417,Z417,Z417⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1850 100) u108 108),(R Z2592 u122 122)⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,(R Z1321 u122 122),(R u57 Z2072 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z786,Z3879,Z786,Z786⟩,Z1510,Z2304,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3298 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z3997,Z994,Z994⟩,(R u1 Z1659 1),Z2463⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨Z1168,Z4114,Z1168,Z1168⟩,(R u6 Z1914 6),Z2632⟩,⟨⟨(R u70 Z661 70),Z3739,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,Z2122,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z826 65),Z3905,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1532,Z2334,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3935,Z876,Z876⟩,Z1564,Z2365⟩,⟨⟨(R u71 Z311 71),Z3325,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4024,Z1057,Z1057⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨(R u44 Z540 44),Z3570,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4151,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1974 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z704 7),Z3803,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u44 (R u43 Z2177 43) 44),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3957,Z905,Z905⟩,(R (R Z1612 u28 28) u64 64),Z2384⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4047,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1798 u107 107),(R Z2565 u58 58)⟩,⟨⟨Z596,Z3615,Z596,Z596⟩,(R Z1294 u58 58),(R u100 Z2038 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z751,Z3861,Z751,Z751⟩,Z1491,Z2278,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z188,Z3259,Z188,Z188⟩,⟨Z958,Z3979,Z958,Z958⟩,Z1633,Z2422⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u53 Z1860 53),Z2601⟩,⟨⟨(R Z631 u69 69),Z3707,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 (R u43 Z2080 43) 57),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1514,Z2315,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3302,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4001,Z1001,Z1001⟩,(R u65 Z1675 65),Z2470⟩,⟨⟨Z469,Z3512,Z469,Z469⟩,⟨Z1191,Z4120,Z1191,Z1191⟩,(R u6 Z1925 6),Z2641⟩,⟨⟨(R u70 Z670 70),Z3758,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1425 u91 91),(R u44 Z2130 44),Z2797⟩,⟨⟨(R u65 Z834 65),Z3911,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1537,Z2339,(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3187,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3941,Z884,Z884⟩,Z1576,Z2369⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3333,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4030,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1733 100),(R u121 Z2516 121)⟩,⟨⟨Z565,Z3577,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4157,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1988 71),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1478,(R (R u43 Z2196 43) u59 59),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3239,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3963,Z921,Z921⟩,Z1619,Z2390⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,(R u100 Z1832 100),Z2573⟩,⟨⟨Z607,Z3627,Z607,Z607⟩,Z1306,(R u120 Z2045 120),(R u53 Z2704 53)⟩,⟨⟨Z769,Z3866,Z769,Z769⟩,Z1496,Z2285,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3263,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u28 28),Z3983,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1637,(R Z2431 u107 107)⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4091,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),Z2610⟩,⟨⟨(R u6 Z641 6),Z3718,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,(R u121 Z2098 121),(R u53 Z2760 53)⟩,⟨⟨(R u1 Z802 1),Z3895,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2326,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3306,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u53 Z1013 53),Z4009,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1682 65),(R Z2482 u108 108)⟩,⟨⟨(R u27 Z477 27),Z3521,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u120 Z1198 120),Z4133,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u70 Z1944 70),Z2645⟩,⟨⟨(R u70 Z677 70),Z3776,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2150,(R u53 Z2818 53)⟩,⟨⟨Z847,Z3917,Z847,Z847⟩,(R u27 Z1541 27),Z2346,(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3945,Z894,Z894⟩,(R Z1585 u91 91),Z2376⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3341,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4035,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1758,(R u121 Z2529 121)⟩,⟨⟨(R Z575 u108 108),Z3591,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1261 121),(R u71 Z1997 71),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R u44 (R u43 Z2229 43) 44),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3246,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3967,Z937,Z937⟩,Z1623,Z2398⟩,⟨⟨(R u65 Z408 65),Z3390,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u100 Z1846 100) u108 108),Z2586⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,(R Z1317 u122 122),(R u120 (R u100 Z2054 100) 120),(R u53 Z2712 53)⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,Z1502,(R Z2299 u61 61),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3294,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z3989,Z982,Z982⟩,(R u1 Z1644 1),(R u44 Z2436 44)⟩,⟨⟨Z453,Z3489,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1901 u69 69) u117 117),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3724,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,Z2117,Z2771⟩,⟨⟨(R u1 Z809 1),Z3901,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1525,Z2330,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z3310 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4013,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R Z2486 u108 108)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3547,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u120 Z1207 120),Z4139,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R (R Z2166 u108 108) u122 122),Z2823⟩,⟨⟨Z858,Z3923,Z858,Z858⟩,(R u27 Z1546 27),Z2356,(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3928,Z872,Z872⟩,(R u27 Z1553 27),Z2361⟩,⟨⟨(R u71 Z308 71),Z3320,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4019,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1721 100),(R u57 Z2496 57)⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4146,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u7 Z700 7),Z3794,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u44 (R u43 Z2172 43) 44),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z3952,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1609 u28 28) u64 64),Z2381⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1775 100),Z2554⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2004 71),(R u100 Z2689 100)⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,Z1487,(R u44 Z2239 44),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3256,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z3976,Z951,Z951⟩,Z1628,Z2412⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4081,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1851 100) u108 108),(R Z2593 u122 122)⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,(R u27 Z1333 27),(R u57 Z2074 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z787,Z3880,Z787,Z787⟩,Z1511,Z2305,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3299 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3998,Z998,Z998⟩,Z1661,Z2464⟩,⟨⟨Z463,Z3505,Z463,Z463⟩,⟨Z1174,Z4115,Z1174,Z1174⟩,(R u6 Z1915 6),Z2637⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u91 91),Z2124,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z828 65),Z3906,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1533,Z2335,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3182 u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3936,Z878,Z878⟩,Z1569,Z2366⟩,⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,(R u57 Z2503 57)⟩,⟨⟨(R Z548 u28 28),Z3572,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4152,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1976 7),Z2677⟩,⟨⟨(R u7 Z706 7),Z3805,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1475,(R u44 (R u43 Z2179 43) 44),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z3958,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1613 u28 28) u64 64),Z2385⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1826 100),(R Z2566 u58 58)⟩,⟨⟨Z599,Z3616,Z599,Z599⟩,(R (R Z1295 u28 28) u58 58),(R u120 Z2040 120),(R u100 Z2693 100)⟩,⟨⟨Z755,Z3862,Z755,Z755⟩,Z1492,Z2280,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3260,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z3980,Z964,Z964⟩,Z1634,Z2424⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u53 Z1864 53),Z2604⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2081 57),Z2753⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2323,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3303,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4002,Z1002,Z1002⟩,(R u65 Z1676 65),Z2475⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨(R u120 Z1193 120),Z4121,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1938 70),Z2642⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u91 91),(R u44 Z2132 44),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z837 65),Z3912,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1538,Z2341,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3192,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3942,Z886,Z886⟩,(R Z1581 u91 91),Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3335,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4031,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,(R u121 Z2522 121)⟩,⟨⟨Z567,Z3578,Z567,Z567⟩,⟨(R u121 Z1251 121),Z4165,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1991 71),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1479,(R u44 (R u43 Z2224 43) 44),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3964,Z925,Z925⟩,Z1620,Z2392⟩,⟨⟨(R u65 Z402 65),Z3385,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z4055,Z1110,Z1110⟩,(R u100 Z1837 100),Z2577⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,Z1307,(R u100 Z2048 100),(R u53 Z2706 53)⟩,⟨⟨Z771,Z3868,Z771,Z771⟩,Z1497,Z2287,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3291,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u28 28),Z3984,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1638,(R Z2433 u107 107)⟩,⟨⟨Z448,Z3481,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4093,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3719,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,(R u121 Z2100 121),(R u53 Z2761 53)⟩,⟨⟨(R u1 Z804 1),Z3897,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2327,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u120 Z3307 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u53 Z1017 53),Z4010,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u65 Z1684 65),(R Z2483 u108 108)⟩,⟨⟨(R u27 Z480 27),Z3524,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1200,Z4134,Z1200,Z1200⟩,(R u70 Z1946 70),Z2646⟩,⟨⟨(R u70 Z679 70),Z3778,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1436,Z2152,(R u53 Z2819 53)⟩,⟨⟨Z849,Z3918,Z849,Z849⟩,Z1543,Z2348,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3205 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3946,Z895,Z895⟩,(R Z1586 u91 91),Z2377⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3351,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4037,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u43 Z1760 43),(R Z2537 u117 117)⟩,⟨⟨(R Z576 u108 108),Z3593,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1263 u91 91),(R u71 Z1999 71),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R u44 (R u43 Z2230 43) 44),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z3968,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1624,(R u43 Z2399 43)⟩,⟨⟨(R u65 Z409 65),Z3412,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R u100 Z1847 100) u108 108),(R Z2588 u122 122)⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,(R Z1318 u122 122),Z2064,(R u53 Z2713 53)⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,Z1505,(R Z2300 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3295 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z3990,Z985,Z985⟩,(R u1 Z1647 1),(R u44 Z2442 44)⟩,⟨⟨Z454,Z3491,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4099,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1902 u69 69) u117 117),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3733,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,(R u44 Z2118 44),(R Z2779 u56 56)⟩,⟨⟨Z814,Z3902,Z814,Z814⟩,Z1526,Z2331,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3313,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z4014,Z1031,Z1031⟩,Z1701,(R Z2487 u108 108)⟩,⟨⟨Z501,Z3548,Z501,Z501⟩,⟨Z1210,Z4140,Z1210,Z1210⟩,(R u70 Z1951 70),Z2656⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R (R Z2167 u108 108) u122 122),Z2824⟩,⟨⟨Z860,Z3924,Z860,Z860⟩,(R u27 Z1547 27),Z2357,(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3933,Z873,Z873⟩,Z1562,Z2362⟩,⟨⟨(R u71 Z309 71),Z3321,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4021,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1722 100),(R u57 Z2497 57)⟩,⟨⟨Z528,Z3568,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4147,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1971 7),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z701 7),Z3795,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u44 (R u43 Z2174 43) 44),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3211,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3953,Z902,Z902⟩,(R (R Z1610 u28 28) u64 64),Z2382⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),(R Z2562 u58 58)⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,(R (R Z1292 u28 28) u58 58),Z2005,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z745,Z3859,Z745,Z745⟩,Z1488,(R u44 Z2242 44),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3257,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,Z3977,Z952,Z952⟩,Z1629,Z2416⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4082,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2594⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 (R u43 Z2076 43) 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z789,Z3881,Z789,Z789⟩,Z1512,Z2306,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3300,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3999,Z999,Z999⟩,(R u65 Z1670 65),Z2465⟩,⟨⟨Z466,Z3509,Z466,Z466⟩,⟨(R Z1186 u56 56),Z4116,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨(R u70 Z667 70),Z3749,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u91 91),Z2126,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2336,Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3183 u58 58) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3937,Z880,Z880⟩,Z1570,Z2367⟩,⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4026,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1730 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z556,Z3574,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4155,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1977 7),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z714 71),Z3806,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1476,(R u43 Z2183 43),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z3961,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1614,Z2386⟩,⟨⟨(R u1 Z385 1),Z3380,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),Z4050,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1828 100),(R Z2567 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1298,(R u100 Z2042 100),(R u53 Z2701 53)⟩,⟨⟨Z758,Z3863,Z758,Z758⟩,Z1493,Z2281,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3261,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u28 28),Z3981,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1635,(R Z2429 u107 107)⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1866 53),Z2606⟩,⟨⟨(R u6 Z635 6),Z3710,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2083 57),(R u53 Z2758 53)⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2324,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3304 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4003,Z1003,Z1003⟩,(R u65 Z1679 65),Z2476⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨Z1194,Z4122,Z1194,Z1194⟩,(R u70 Z1940 70),Z2643⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R Z2142 u58 58),Z2806⟩,⟨⟨Z840,Z3913,Z840,Z840⟩,(R u27 Z1539 27),Z2343,(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3943,Z889,Z889⟩,(R Z1582 u91 91),Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3337,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,(R u121 Z2523 121)⟩,⟨⟨Z570,Z3579,Z570,Z570⟩,⟨(R u121 Z1252 121),Z4166,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1993 71),Z2682⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1480,(R u44 (R u43 Z2226 43) 44),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3965,Z928,Z928⟩,Z1621,(R u43 Z2394 43)⟩,⟨⟨(R u65 Z403 65),Z3386,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1838 100),Z2579⟩,⟨⟨Z610,Z3635,Z610,Z610⟩,Z1309,(R u120 (R u100 Z2049 100) 120),(R u53 Z2707 53)⟩,⟨⟨Z772,Z3873,Z772,Z772⟩,Z1499,Z2294,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3292 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3987,Z978,Z978⟩,Z1639,(R Z2434 u107 107)⟩,⟨⟨Z450,Z3486,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3721,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R u121 Z2107 121),(R u53 Z2762 53)⟩,⟨⟨(R u1 Z806 1),Z3898,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2328,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3308 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u53 Z1019 53),Z4011,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1685 65),(R Z2484 u108 108)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3545,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨(R u120 Z1202 120),Z4137,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1947 70),Z2647⟩,⟨⟨Z682,Z3780,Z682,Z682⟩,Z1439,Z2161,(R u53 Z2820 53)⟩,⟨⟨Z854,Z3921,Z854,Z854⟩,Z1544,Z2351,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3206 u122 122),Z35,Z35⟩,⟨Z896,Z3947,Z896,Z896⟩,Z1587,Z2378⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3352,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1763 43),Z2541⟩,⟨⟨(R Z577 u108 108),Z3595,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1269,(R u71 Z2000 71),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R u44 (R u43 Z2233 43) 44),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3251,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z3973,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1625,(R u43 Z2401 43)⟩,⟨⟨(R u65 Z411 65),Z3413,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4062,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1848 100),(R Z2589 u122 122)⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,(R Z1319 u122 122),(R u57 (R u43 Z2067 43) 57),(R u53 Z2716 53)⟩,⟨⟨Z781,Z3877,Z781,Z781⟩,Z1508,(R Z2301 u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3296,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3993,Z986,Z986⟩,(R u1 Z1649 1),(R u44 Z2448 44)⟩,⟨⟨Z457,Z3495,Z457,Z457⟩,⟨Z1158,Z4100,Z1158,Z1158⟩,(R (R Z1904 u69 69) u117 117),Z2627⟩,⟨⟨(R u6 Z651 6),Z3735,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,(R u44 Z2119 44),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z821 65),Z3903,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2332,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3317,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,Z1710,Z2488⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3550,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨Z1216,Z4141,Z1216,Z1216⟩,Z1952,Z2662⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),(R Z2168 u122 122),(R u120 Z2837 120)⟩,⟨⟨Z863,Z3925,Z863,Z863⟩,Z1549,Z2358,(R u121 Z3150 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
